// Lean compiler output
// Module: Lean.Meta.Constructions.CtorIdx
// Imports: public import Lean.Meta.Basic import Lean.AddDecl import Lean.Meta.CompletionName import Lean.Linter.Deprecated import Lean.Compiler.ImplementedByAttr import Lean.Compiler.LCNF.Util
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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t l_Lean_getMaxHeight(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isRuntimeBuiltinType(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_setInlineAttribute(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Meta_addToCompletionBlackList(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_setImplementedBy(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "genCtorIdx"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(121, 142, 77, 16, 50, 110, 46, 202)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "generate the `CtorIdx` functions for inductive datatypes"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Constructions"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(224, 107, 212, 234, 74, 49, 105, 87)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CtorIdx"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(149, 119, 104, 54, 230, 159, 208, 234)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 246, 214, 203, 234, 6, 143, 204)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(57, 215, 55, 153, 7, 83, 44, 161)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(35, 209, 53, 49, 90, 19, 84, 123)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_genCtorIdx;
static const lean_string_object l_Lean_mkCtorIdxName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ctorIdx"};
static const lean_object* l_Lean_mkCtorIdxName___closed__0 = (const lean_object*)&l_Lean_mkCtorIdxName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkCtorIdxName(lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_impl"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtorIdxCore_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtorIdxCore_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isCtorIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtorIdx_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isCtorIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtorIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2(lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "getObjTagNat"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 128, 56, 123, 191, 118, 73, 69)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkCtorIdx_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkCtorIdx_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_mkCtorIdx_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_mkCtorIdx_spec__11___closed__0 = (const lean_object*)&l_panic___at___00Lean_mkCtorIdx_spec__11___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_mkCtorIdx_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCtorIdx_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___lam__0(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__3;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__4_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__5 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__5_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__6 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkCtorIdx___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCtorIdx___lam__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__0(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCtorIdx___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_mkCtorIdx___lam__1___closed__0 = (const lean_object*)&l_Lean_mkCtorIdx___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_mkCtorIdx___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCtorIdx___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_mkCtorIdx___lam__1___closed__1 = (const lean_object*)&l_Lean_mkCtorIdx___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__15(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCtorIdx___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_mkCtorIdx___lam__2___closed__0 = (const lean_object*)&l_Lean_mkCtorIdx___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_mkCtorIdx___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCtorIdx___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_mkCtorIdx___lam__2___closed__1 = (const lean_object*)&l_Lean_mkCtorIdx___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCtorIdx_spec__3(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCtorIdx___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Constructions.CtorIdx"};
static const lean_object* l_Lean_mkCtorIdx___lam__3___closed__0 = (const lean_object*)&l_Lean_mkCtorIdx___lam__3___closed__0_value;
static const lean_string_object l_Lean_mkCtorIdx___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.mkCtorIdx"};
static const lean_object* l_Lean_mkCtorIdx___lam__3___closed__1 = (const lean_object*)&l_Lean_mkCtorIdx___lam__3___closed__1_value;
static lean_once_cell_t l_Lean_mkCtorIdx___lam__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCtorIdx___lam__3___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__4(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCtorIdx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "failed to construct `T.ctorIdx` for `"};
static const lean_object* l_Lean_mkCtorIdx___closed__0 = (const lean_object*)&l_Lean_mkCtorIdx___closed__0_value;
static lean_once_cell_t l_Lean_mkCtorIdx___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCtorIdx___closed__1;
static const lean_string_object l_Lean_mkCtorIdx___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`:"};
static const lean_object* l_Lean_mkCtorIdx___closed__2 = (const lean_object*)&l_Lean_mkCtorIdx___closed__2_value;
static lean_once_cell_t l_Lean_mkCtorIdx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCtorIdx___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__0;
static const lean_string_object l_Lean_Meta_mkCtorIdxApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Expected the type of the input of "};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__1 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__1_value;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__2;
static const lean_string_object l_Lean_Meta_mkCtorIdxApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mkCtorIdxApp"};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__3 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkCtorIdxApp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkCtorIdxApp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_mkCtorIdxApp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 132, 221, 47, 18, 202, 89, 124)}};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__4 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__5;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__6;
static const lean_string_object l_Lean_Meta_mkCtorIdxApp___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = " to be an inductive application but found"};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__7 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__7_value;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__8;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__9;
static const lean_string_object l_Lean_Meta_mkCtorIdxApp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Error in "};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__10 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__10_value;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__11;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__12;
static const lean_string_object l_Lean_Meta_mkCtorIdxApp___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ", could not find "};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__13 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__13_value;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__14;
static lean_once_cell_t l_Lean_Meta_mkCtorIdxApp___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorIdxApp___closed__15;
static const lean_array_object l_Lean_Meta_mkCtorIdxApp___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkCtorIdxApp___closed__16 = (const lean_object*)&l_Lean_Meta_mkCtorIdxApp___closed__16_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCtorIdxApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorIdxApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_));
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_));
v___x_62_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4__spec__0(v___x_60_, v___x_61_, v___x_62_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4____boxed(lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4_();
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdxName(lean_object* v_indName_68_){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = ((lean_object*)(l_Lean_mkCtorIdxName___closed__0));
v___x_70_ = l_Lean_Name_str___override(v_indName_68_, v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName(lean_object* v_indName_72_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_73_ = l_Lean_mkCtorIdxName(v_indName_72_);
v___x_74_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName___closed__0));
v___x_75_ = l_Lean_Name_str___override(v___x_73_, v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtorIdxCore_x3f(lean_object* v_env_76_, lean_object* v_declName_77_){
_start:
{
if (lean_obj_tag(v_declName_77_) == 1)
{
lean_object* v_pre_78_; lean_object* v_str_79_; lean_object* v___x_80_; uint8_t v___x_81_; 
v_pre_78_ = lean_ctor_get(v_declName_77_, 0);
v_str_79_ = lean_ctor_get(v_declName_77_, 1);
v___x_80_ = ((lean_object*)(l_Lean_mkCtorIdxName___closed__0));
v___x_81_ = lean_string_dec_eq(v_str_79_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; 
v___x_82_ = lean_box(0);
return v___x_82_;
}
else
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_isInductiveCore_x3f(v_env_76_, v_pre_78_);
return v___x_83_;
}
}
else
{
lean_object* v___x_84_; 
v___x_84_ = lean_box(0);
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtorIdxCore_x3f___boxed(lean_object* v_env_85_, lean_object* v_declName_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Lean_isCtorIdxCore_x3f(v_env_85_, v_declName_86_);
lean_dec(v_declName_86_);
lean_dec_ref(v_env_85_);
return v_res_87_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isCtorIdx_x3f___redArg(lean_object* v_declName_88_, lean_object* v_a_89_){
_start:
{
lean_object* v___x_91_; lean_object* v_env_92_; lean_object* v___x_93_; uint8_t v_tag_94_; 
v___x_91_ = lean_st_ref_get(v_a_89_);
v_env_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc_ref(v_env_92_);
lean_dec(v___x_91_);
v___x_93_ = l_Lean_isCtorIdxCore_x3f(v_env_92_, v_declName_88_);
lean_dec_ref(v_env_92_);
v_tag_94_ = 0;
struct lean_results_1 _res = {v___x_93_, v_tag_94_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtorIdx_x3f___redArg___boxed(lean_object* v_declName_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
{
struct lean_results_1 _res = l_Lean_isCtorIdx_x3f___redArg(v_declName_95_, v_a_96_);
v_res_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_98_, 0, _res.v0);
}
lean_dec(v_a_96_);
lean_dec(v_declName_95_);
return v_res_98_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isCtorIdx_x3f(lean_object* v_declName_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
return l_Lean_isCtorIdx_x3f___redArg(v_declName_99_, v_a_103_);
}
}
LEAN_EXPORT lean_object* l_Lean_isCtorIdx_x3f___boxed(lean_object* v_declName_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l_Lean_isCtorIdx_x3f(v_declName_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_);
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
lean_dec(v_a_111_);
lean_dec_ref(v_a_110_);
lean_dec(v_a_109_);
lean_dec_ref(v_a_108_);
lean_dec(v_declName_107_);
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0(lean_object* v_k_114_, lean_object* v_b_115_, lean_object* v_c_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v___x_122_; 
lean_inc(v___y_120_);
lean_inc_ref(v___y_119_);
lean_inc(v___y_118_);
lean_inc_ref(v___y_117_);
v___x_122_ = lean_apply_7(v_k_114_, v_b_115_, v_c_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_122_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_122_);
lean_dec_ref(v___x_122_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0___boxed(lean_object* v_k_123_, lean_object* v_b_124_, lean_object* v_c_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0(v_k_123_, v_b_124_, v_c_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg(lean_object* v_type_132_, lean_object* v_k_133_, uint8_t v_cleanupAnnotations_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v___f_140_; uint8_t v___x_141_; lean_object* v___x_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
v___f_140_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_140_, 0, v_k_133_);
v___x_141_ = 0;
v___x_142_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_141_, v___x_142_, v_type_132_, v___f_140_, v_cleanupAnnotations_134_, v___x_141_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
uint8_t v_tag_145_; 
v_tag_145_ = 0;
struct lean_results_1 _res = {v___y_143_, v_tag_145_};
return _res;
}
else
{
uint8_t v_tag_146_; 
v_tag_146_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___boxed(lean_object* v_type_147_, lean_object* v_k_148_, lean_object* v_cleanupAnnotations_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_155_; lean_object* v_res_156_; 
v_cleanupAnnotations_boxed_155_ = lean_unbox(v_cleanupAnnotations_149_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg(v_type_147_, v_k_148_, v_cleanupAnnotations_boxed_155_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0(lean_object* v_00_u03b1_157_, lean_object* v_type_158_, lean_object* v_k_159_, uint8_t v_cleanupAnnotations_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg(v_type_158_, v_k_159_, v_cleanupAnnotations_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___boxed(lean_object* v_00_u03b1_168_, lean_object* v_type_169_, lean_object* v_k_170_, lean_object* v_cleanupAnnotations_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_177_; lean_object* v_res_178_; 
v_cleanupAnnotations_boxed_177_ = lean_unbox(v_cleanupAnnotations_171_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0(v_00_u03b1_168_, v_type_169_, v_k_170_, v_cleanupAnnotations_boxed_177_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
return v_res_178_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_179_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0);
v___x_181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg(){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__1);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___boxed(lean_object* v___dummy_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg();
return v_res_185_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0(void){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg();
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2(lean_object* v_00_u03b2_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0);
return v___x_188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0(lean_object* v___x_192_, lean_object* v_args_193_, lean_object* v_x_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v_discr_203_; lean_object* v___x_204_; 
v___x_200_ = lean_array_get_size(v_args_193_);
v___x_201_ = lean_unsigned_to_nat(1u);
v___x_202_ = lean_nat_sub(v___x_200_, v___x_201_);
v_discr_203_ = lean_array_get_borrowed(v___x_192_, v_args_193_, v___x_202_);
lean_dec(v___x_202_);
lean_inc(v_discr_203_);
v___x_204_ = lean_infer_type(v_discr_203_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
if (lean_ptr_tag(v___x_204_) == 0)
{
lean_object* v_a_205_; lean_object* v___y_206_; uint8_t v___y_207_; 
v_a_205_ = lean_ctor_get(v___x_204_, 0);
lean_inc_n(v_a_205_, 2);
lean_dec_ref_known(v___x_204_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_205_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
v___y_206_ = _res.v0;
v___y_207_ = _res.v1;
}
if (v___y_207_ == 0)
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; uint8_t v___x_213_; uint8_t v___x_214_; uint8_t v___x_215_; 
v___x_208_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___closed__1));
v___x_209_ = lean_box(0);
v___x_210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_210_, 0, v___y_206_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
v___x_211_ = l_Lean_mkConst(v___x_208_, v___x_210_);
lean_inc(v_discr_203_);
v___x_212_ = l_Lean_mkAppB(v___x_211_, v_a_205_, v_discr_203_);
v___x_213_ = 0;
v___x_214_ = 1;
v___x_215_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_args_193_, v___x_212_, v___x_213_, v___x_214_, v___x_213_, v___x_214_, v___x_215_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
}
else
{
uint8_t v_tag_218_; 
lean_dec(v_a_205_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_206_, v_tag_218_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_204_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_204_);
lean_dec_ref(v___x_204_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___boxed(lean_object* v___x_219_, lean_object* v_args_220_, lean_object* v_x_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0(v___x_219_, v_args_220_, v_x_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec_ref(v_x_221_);
lean_dec_ref(v_args_220_);
lean_dec_ref(v___x_219_);
return v_res_227_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0);
v___x_229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___closed__0);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg();
return v_res_233_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__0(void){
_start:
{
lean_object* v___x_234_; lean_object* v___f_235_; 
v___x_234_ = l_Lean_instInhabitedExpr;
v___f_235_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___lam__0___boxed), 8, 1);
lean_closure_set(v___f_235_, 0, v___x_234_);
return v___f_235_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0);
v___x_237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
return v___x_237_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1);
v___x_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
return v___x_239_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3(void){
_start:
{
lean_object* v___x_240_; 
v___x_240_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1___redArg();
return v___x_240_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1);
v___x_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v___x_241_);
return v___x_242_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__5(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_243_ = lean_unsigned_to_nat(0u);
v___x_244_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1);
v___x_245_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v___x_244_);
lean_ctor_set(v___x_245_, 2, v___x_243_);
return v___x_245_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0);
v___x_247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
return v___x_247_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_248_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0);
v___x_249_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6);
v___x_250_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__5, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__5_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__5);
v___x_251_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4);
v___x_252_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1);
v___x_253_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3);
v___x_254_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
lean_ctor_set(v___x_254_, 1, v___x_252_);
lean_ctor_set(v___x_254_, 2, v___x_251_);
lean_ctor_set(v___x_254_, 3, v___x_252_);
lean_ctor_set(v___x_254_, 4, v___x_252_);
lean_ctor_set(v___x_254_, 5, v___x_252_);
lean_ctor_set(v___x_254_, 6, v___x_250_);
lean_ctor_set(v___x_254_, 7, v___x_249_);
lean_ctor_set(v___x_254_, 8, v___x_248_);
return v___x_254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl(lean_object* v_indName_255_, lean_object* v_levelParams_256_, lean_object* v_declType_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
lean_object* v___f_263_; lean_object* v_implName_264_; uint8_t v___x_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v___f_263_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__0, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__0_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__0);
lean_inc(v_indName_255_);
v_implName_264_ = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImplName(v_indName_255_);
v___x_265_ = 0;
lean_inc_ref(v_declType_257_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg(v_declType_257_, v___f_263_, v___x_265_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_289_; uint8_t v___y_290_; 
lean_inc_n(v_implName_264_, 2);
v___x_268_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_268_, 0, v_implName_264_);
lean_ctor_set(v___x_268_, 1, v_levelParams_256_);
lean_ctor_set(v___x_268_, 2, v_declType_257_);
v___x_269_ = lean_box(0);
v___x_270_ = 0;
v___x_271_ = lean_box(0);
v___x_272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_272_, 0, v_implName_264_);
lean_ctor_set(v___x_272_, 1, v___x_271_);
v___x_273_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_273_, 0, v___x_268_);
lean_ctor_set(v___x_273_, 1, v___y_266_);
lean_ctor_set(v___x_273_, 2, v___x_269_);
lean_ctor_set(v___x_273_, 3, v___x_272_);
lean_ctor_set_uint8(v___x_273_, sizeof(void*)*4, v___x_270_);
v___x_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
lean_inc_ref(v___x_274_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_274_, v___x_265_, v_a_260_, v_a_261_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v___x_291_; lean_object* v_env_292_; lean_object* v_nextMacroScope_293_; lean_object* v_ngen_294_; lean_object* v_auxDeclNGen_295_; lean_object* v_traceState_296_; lean_object* v_recordedDeps_297_; lean_object* v_messages_298_; lean_object* v_infoState_299_; lean_object* v_snapshotTasks_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_397_; 
lean_dec(v___y_289_);
v___x_291_ = lean_st_ref_take(v_a_261_);
v_env_292_ = lean_ctor_get(v___x_291_, 0);
v_nextMacroScope_293_ = lean_ctor_get(v___x_291_, 1);
v_ngen_294_ = lean_ctor_get(v___x_291_, 2);
v_auxDeclNGen_295_ = lean_ctor_get(v___x_291_, 3);
v_traceState_296_ = lean_ctor_get(v___x_291_, 4);
v_recordedDeps_297_ = lean_ctor_get(v___x_291_, 6);
v_messages_298_ = lean_ctor_get(v___x_291_, 7);
v_infoState_299_ = lean_ctor_get(v___x_291_, 8);
v_snapshotTasks_300_ = lean_ctor_get(v___x_291_, 9);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_291_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; 
v_unused_398_ = lean_ctor_get(v___x_291_, 5);
lean_dec(v_unused_398_);
v___x_302_ = v___x_291_;
v_isShared_303_ = v_isSharedCheck_397_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_snapshotTasks_300_);
lean_inc(v_infoState_299_);
lean_inc(v_messages_298_);
lean_inc(v_recordedDeps_297_);
lean_inc(v_traceState_296_);
lean_inc(v_auxDeclNGen_295_);
lean_inc(v_ngen_294_);
lean_inc(v_nextMacroScope_293_);
lean_inc(v_env_292_);
lean_dec(v___x_291_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_397_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_307_; 
lean_inc(v_implName_264_);
v___x_304_ = l_Lean_Meta_addToCompletionBlackList(v_env_292_, v_implName_264_);
v___x_305_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 5, v___x_305_);
lean_ctor_set(v___x_302_, 0, v___x_304_);
v___x_307_ = v___x_302_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_304_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_nextMacroScope_293_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_ngen_294_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v_auxDeclNGen_295_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_traceState_296_);
lean_ctor_set(v_reuseFailAlloc_396_, 5, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_396_, 6, v_recordedDeps_297_);
lean_ctor_set(v_reuseFailAlloc_396_, 7, v_messages_298_);
lean_ctor_set(v_reuseFailAlloc_396_, 8, v_infoState_299_);
lean_ctor_set(v_reuseFailAlloc_396_, 9, v_snapshotTasks_300_);
v___x_307_ = v_reuseFailAlloc_396_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v_mctx_310_; lean_object* v_zetaDeltaFVarIds_311_; lean_object* v_postponed_312_; lean_object* v_diag_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_394_; 
v___x_308_ = lean_st_ref_put(v_a_261_, v___x_307_);
v___x_309_ = lean_st_ref_take(v_a_259_);
v_mctx_310_ = lean_ctor_get(v___x_309_, 0);
v_zetaDeltaFVarIds_311_ = lean_ctor_get(v___x_309_, 2);
v_postponed_312_ = lean_ctor_get(v___x_309_, 3);
v_diag_313_ = lean_ctor_get(v___x_309_, 4);
v_isSharedCheck_394_ = !lean_is_exclusive(v___x_309_);
if (v_isSharedCheck_394_ == 0)
{
lean_object* v_unused_395_; 
v_unused_395_ = lean_ctor_get(v___x_309_, 1);
lean_dec(v_unused_395_);
v___x_315_ = v___x_309_;
v_isShared_316_ = v_isSharedCheck_394_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_diag_313_);
lean_inc(v_postponed_312_);
lean_inc(v_zetaDeltaFVarIds_311_);
lean_inc(v_mctx_310_);
lean_dec(v___x_309_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_394_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 1, v___x_317_);
v___x_319_ = v___x_315_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_mctx_310_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v_zetaDeltaFVarIds_311_);
lean_ctor_set(v_reuseFailAlloc_393_, 3, v_postponed_312_);
lean_ctor_set(v_reuseFailAlloc_393_, 4, v_diag_313_);
v___x_319_ = v_reuseFailAlloc_393_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v_env_322_; lean_object* v_nextMacroScope_323_; lean_object* v_ngen_324_; lean_object* v_auxDeclNGen_325_; lean_object* v_traceState_326_; lean_object* v_recordedDeps_327_; lean_object* v_messages_328_; lean_object* v_infoState_329_; lean_object* v_snapshotTasks_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_391_; 
v___x_320_ = lean_st_ref_put(v_a_259_, v___x_319_);
v___x_321_ = lean_st_ref_take(v_a_261_);
v_env_322_ = lean_ctor_get(v___x_321_, 0);
v_nextMacroScope_323_ = lean_ctor_get(v___x_321_, 1);
v_ngen_324_ = lean_ctor_get(v___x_321_, 2);
v_auxDeclNGen_325_ = lean_ctor_get(v___x_321_, 3);
v_traceState_326_ = lean_ctor_get(v___x_321_, 4);
v_recordedDeps_327_ = lean_ctor_get(v___x_321_, 6);
v_messages_328_ = lean_ctor_get(v___x_321_, 7);
v_infoState_329_ = lean_ctor_get(v___x_321_, 8);
v_snapshotTasks_330_ = lean_ctor_get(v___x_321_, 9);
v_isSharedCheck_391_ = !lean_is_exclusive(v___x_321_);
if (v_isSharedCheck_391_ == 0)
{
lean_object* v_unused_392_; 
v_unused_392_ = lean_ctor_get(v___x_321_, 5);
lean_dec(v_unused_392_);
v___x_332_ = v___x_321_;
v_isShared_333_ = v_isSharedCheck_391_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_snapshotTasks_330_);
lean_inc(v_infoState_329_);
lean_inc(v_messages_328_);
lean_inc(v_recordedDeps_327_);
lean_inc(v_traceState_326_);
lean_inc(v_auxDeclNGen_325_);
lean_inc(v_ngen_324_);
lean_inc(v_nextMacroScope_323_);
lean_inc(v_env_322_);
lean_dec(v___x_321_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_391_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v___x_336_; 
lean_inc(v_implName_264_);
v___x_334_ = l_Lean_addProtected(v_env_322_, v_implName_264_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 5, v___x_305_);
lean_ctor_set(v___x_332_, 0, v___x_334_);
v___x_336_ = v___x_332_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_nextMacroScope_323_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_ngen_324_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v_auxDeclNGen_325_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v_traceState_326_);
lean_ctor_set(v_reuseFailAlloc_390_, 5, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_390_, 6, v_recordedDeps_327_);
lean_ctor_set(v_reuseFailAlloc_390_, 7, v_messages_328_);
lean_ctor_set(v_reuseFailAlloc_390_, 8, v_infoState_329_);
lean_ctor_set(v_reuseFailAlloc_390_, 9, v_snapshotTasks_330_);
v___x_336_ = v_reuseFailAlloc_390_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_mctx_339_; lean_object* v_zetaDeltaFVarIds_340_; lean_object* v_postponed_341_; lean_object* v_diag_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_388_; 
v___x_337_ = lean_st_ref_put(v_a_261_, v___x_336_);
v___x_338_ = lean_st_ref_take(v_a_259_);
v_mctx_339_ = lean_ctor_get(v___x_338_, 0);
v_zetaDeltaFVarIds_340_ = lean_ctor_get(v___x_338_, 2);
v_postponed_341_ = lean_ctor_get(v___x_338_, 3);
v_diag_342_ = lean_ctor_get(v___x_338_, 4);
v_isSharedCheck_388_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_388_ == 0)
{
lean_object* v_unused_389_; 
v_unused_389_ = lean_ctor_get(v___x_338_, 1);
lean_dec(v_unused_389_);
v___x_344_ = v___x_338_;
v_isShared_345_ = v_isSharedCheck_388_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_diag_342_);
lean_inc(v_postponed_341_);
lean_inc(v_zetaDeltaFVarIds_340_);
lean_inc(v_mctx_339_);
lean_dec(v___x_338_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_388_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_317_);
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_mctx_339_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v_zetaDeltaFVarIds_340_);
lean_ctor_set(v_reuseFailAlloc_387_, 3, v_postponed_341_);
lean_ctor_set(v_reuseFailAlloc_387_, 4, v_diag_342_);
v___x_347_ = v_reuseFailAlloc_387_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v_env_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_348_ = lean_st_ref_put(v_a_259_, v___x_347_);
v___x_349_ = lean_st_ref_get(v_a_261_);
v_env_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc_ref(v_env_350_);
lean_dec(v___x_349_);
v___x_351_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_350_, v_indName_255_);
v___x_352_ = l_Lean_isMarkedMeta(v_env_350_, v_indName_255_, v___x_351_);
lean_dec(v___x_351_);
lean_dec_ref(v_env_350_);
if (v___x_352_ == 0)
{
v___y_276_ = v_a_258_;
v___y_277_ = v_a_259_;
v___y_278_ = v_a_260_;
v___y_279_ = v_a_261_;
goto v___jp_275_;
}
else
{
lean_object* v___x_353_; lean_object* v_env_354_; lean_object* v_nextMacroScope_355_; lean_object* v_ngen_356_; lean_object* v_auxDeclNGen_357_; lean_object* v_traceState_358_; lean_object* v_recordedDeps_359_; lean_object* v_messages_360_; lean_object* v_infoState_361_; lean_object* v_snapshotTasks_362_; lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_385_; 
v___x_353_ = lean_st_ref_take(v_a_261_);
v_env_354_ = lean_ctor_get(v___x_353_, 0);
v_nextMacroScope_355_ = lean_ctor_get(v___x_353_, 1);
v_ngen_356_ = lean_ctor_get(v___x_353_, 2);
v_auxDeclNGen_357_ = lean_ctor_get(v___x_353_, 3);
v_traceState_358_ = lean_ctor_get(v___x_353_, 4);
v_recordedDeps_359_ = lean_ctor_get(v___x_353_, 6);
v_messages_360_ = lean_ctor_get(v___x_353_, 7);
v_infoState_361_ = lean_ctor_get(v___x_353_, 8);
v_snapshotTasks_362_ = lean_ctor_get(v___x_353_, 9);
v_isSharedCheck_385_ = !lean_is_exclusive(v___x_353_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; 
v_unused_386_ = lean_ctor_get(v___x_353_, 5);
lean_dec(v_unused_386_);
v___x_364_ = v___x_353_;
v_isShared_365_ = v_isSharedCheck_385_;
goto v_resetjp_363_;
}
else
{
lean_inc(v_snapshotTasks_362_);
lean_inc(v_infoState_361_);
lean_inc(v_messages_360_);
lean_inc(v_recordedDeps_359_);
lean_inc(v_traceState_358_);
lean_inc(v_auxDeclNGen_357_);
lean_inc(v_ngen_356_);
lean_inc(v_nextMacroScope_355_);
lean_inc(v_env_354_);
lean_dec(v___x_353_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_385_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v___x_366_; lean_object* v___x_368_; 
lean_inc(v_implName_264_);
v___x_366_ = l_Lean_markMeta(v_env_354_, v_implName_264_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 5, v___x_305_);
lean_ctor_set(v___x_364_, 0, v___x_366_);
v___x_368_ = v___x_364_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_nextMacroScope_355_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v_ngen_356_);
lean_ctor_set(v_reuseFailAlloc_384_, 3, v_auxDeclNGen_357_);
lean_ctor_set(v_reuseFailAlloc_384_, 4, v_traceState_358_);
lean_ctor_set(v_reuseFailAlloc_384_, 5, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_384_, 6, v_recordedDeps_359_);
lean_ctor_set(v_reuseFailAlloc_384_, 7, v_messages_360_);
lean_ctor_set(v_reuseFailAlloc_384_, 8, v_infoState_361_);
lean_ctor_set(v_reuseFailAlloc_384_, 9, v_snapshotTasks_362_);
v___x_368_ = v_reuseFailAlloc_384_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v_mctx_371_; lean_object* v_zetaDeltaFVarIds_372_; lean_object* v_postponed_373_; lean_object* v_diag_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_382_; 
v___x_369_ = lean_st_ref_put(v_a_261_, v___x_368_);
v___x_370_ = lean_st_ref_take(v_a_259_);
v_mctx_371_ = lean_ctor_get(v___x_370_, 0);
v_zetaDeltaFVarIds_372_ = lean_ctor_get(v___x_370_, 2);
v_postponed_373_ = lean_ctor_get(v___x_370_, 3);
v_diag_374_ = lean_ctor_get(v___x_370_, 4);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_382_ == 0)
{
lean_object* v_unused_383_; 
v_unused_383_ = lean_ctor_get(v___x_370_, 1);
lean_dec(v_unused_383_);
v___x_376_ = v___x_370_;
v_isShared_377_ = v_isSharedCheck_382_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_diag_374_);
lean_inc(v_postponed_373_);
lean_inc(v_zetaDeltaFVarIds_372_);
lean_inc(v_mctx_371_);
lean_dec(v___x_370_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_382_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_379_; 
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 1, v___x_317_);
v___x_379_ = v___x_376_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_mctx_371_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_zetaDeltaFVarIds_372_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v_postponed_373_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v_diag_374_);
v___x_379_ = v_reuseFailAlloc_381_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_380_; 
v___x_380_ = lean_st_ref_put(v_a_259_, v___x_379_);
v___y_276_ = v_a_258_;
v___y_277_ = v_a_259_;
v___y_278_ = v_a_260_;
v___y_279_ = v_a_261_;
goto v___jp_275_;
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
}
}
else
{
uint8_t v_tag_399_; 
lean_dec_ref_known(v___x_274_, 1);
lean_dec(v_implName_264_);
lean_dec(v_indName_255_);
v_tag_399_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_399_};
return _res;
}
v___jp_275_:
{
uint8_t v___x_280_; lean_object* v___y_281_; uint8_t v___y_282_; 
v___x_280_ = 4;
lean_inc(v_implName_264_);
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v_implName_264_, v___x_280_, v___y_276_, v___y_277_, v___y_278_, v___y_279_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
uint8_t v___x_283_; lean_object* v___y_284_; uint8_t v___y_285_; 
lean_dec(v___y_281_);
v___x_283_ = 1;
{
struct lean_results_1 _res = l_Lean_compileDecl(v___x_274_, v___x_283_, v___y_278_, v___y_279_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
if (v___y_285_ == 0)
{
uint8_t v_tag_286_; 
lean_dec(v___y_284_);
v_tag_286_ = 0;
struct lean_results_1 _res = {v_implName_264_, v_tag_286_};
return _res;
}
else
{
uint8_t v_tag_287_; 
lean_dec(v_implName_264_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_284_, v_tag_287_};
return _res;
}
}
else
{
uint8_t v_tag_288_; 
lean_dec_ref_known(v___x_274_, 1);
lean_dec(v_implName_264_);
v_tag_288_ = 1;
struct lean_results_1 _res = {v___y_281_, v_tag_288_};
return _res;
}
}
}
else
{
uint8_t v_tag_400_; 
lean_dec(v_implName_264_);
lean_dec_ref(v_declType_257_);
lean_dec(v_levelParams_256_);
lean_dec(v_indName_255_);
v_tag_400_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_400_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___boxed(lean_object* v_indName_401_, lean_object* v_levelParams_402_, lean_object* v_declType_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl(v_indName_401_, v_levelParams_402_, v_declType_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1_spec__1(lean_object* v_00_u03b2_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1___redArg(){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1___redArg___boxed(lean_object* v___dummy_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1___redArg();
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__1(lean_object* v_00_u03b2_416_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3);
return v___x_417_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkCtorIdx_spec__0(lean_object* v_opts_418_, lean_object* v_opt_419_){
_start:
{
lean_object* v_name_420_; lean_object* v_defValue_421_; lean_object* v_map_422_; lean_object* v___x_423_; 
v_name_420_ = lean_ctor_get(v_opt_419_, 0);
v_defValue_421_ = lean_ctor_get(v_opt_419_, 1);
v_map_422_ = lean_ctor_get(v_opts_418_, 0);
v___x_423_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_422_, v_name_420_);
if (!lean_is_scalar(v___x_423_))
{
lean_object* v_val_425_; 
v_val_425_ = lean_ctor_get(v___x_423_, 0);
lean_inc(v_val_425_);
lean_dec_ref_known(v___x_423_, 1);
if (lean_obj_tag(v_val_425_) == 1)
{
uint8_t v_v_426_; 
v_v_426_ = lean_ctor_get_uint8(v_val_425_, 0);
lean_dec_ref_known(v_val_425_, 0);
return v_v_426_;
}
else
{
uint8_t v___x_427_; 
lean_dec(v_val_425_);
v___x_427_ = lean_unbox(v_defValue_421_);
return v___x_427_;
}
}
else
{
uint8_t v___x_424_; 
v___x_424_ = lean_unbox(v_defValue_421_);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkCtorIdx_spec__0___boxed(lean_object* v_opts_428_, lean_object* v_opt_429_){
_start:
{
uint8_t v_res_430_; lean_object* v_r_431_; 
v_res_430_ = l_Lean_Option_get___at___00Lean_mkCtorIdx_spec__0(v_opts_428_, v_opt_429_);
lean_dec_ref(v_opt_429_);
lean_dec_ref(v_opts_428_);
v_r_431_ = lean_box(v_res_430_);
return v_r_431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg(lean_object* v_constName_432_, uint8_t v_skipRealize_433_, lean_object* v___y_434_){
_start:
{
lean_object* v___x_436_; lean_object* v_env_437_; uint8_t v___x_438_; uint8_t v_tag_439_; lean_object* v___x_440_; 
v___x_436_ = lean_st_ref_get(v___y_434_);
v_env_437_ = lean_ctor_get(v___x_436_, 0);
lean_inc_ref(v_env_437_);
lean_dec(v___x_436_);
v___x_438_ = l_Lean_Environment_contains(v_env_437_, v_constName_432_, v_skipRealize_433_);
lean_dec_ref(v_env_437_);
v_tag_439_ = 0;
v___x_440_ = lean_box(v___x_438_);
struct lean_results_1 _res = {v___x_440_, v_tag_439_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg___boxed(lean_object* v_constName_441_, lean_object* v_skipRealize_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
uint8_t v_skipRealize_boxed_445_; lean_object* v_res_446_; 
v_skipRealize_boxed_445_ = lean_unbox(v_skipRealize_442_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg(v_constName_441_, v_skipRealize_boxed_445_, v___y_443_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_443_);
lean_dec(v_constName_441_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1(lean_object* v_constName_447_, uint8_t v_skipRealize_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_){
_start:
{
return l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg(v_constName_447_, v_skipRealize_448_, v___y_452_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___boxed(lean_object* v_constName_456_, lean_object* v_skipRealize_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
uint8_t v_skipRealize_boxed_463_; lean_object* v_res_464_; 
v_skipRealize_boxed_463_ = lean_unbox(v_skipRealize_457_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1(v_constName_456_, v_skipRealize_boxed_463_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v_constName_456_);
return v_res_464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg(lean_object* v_type_465_, lean_object* v_maxFVars_x3f_466_, lean_object* v_k_467_, uint8_t v_cleanupAnnotations_468_, uint8_t v_whnfType_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
lean_object* v___f_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
v___f_475_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_475_, 0, v_k_467_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_465_, v_maxFVars_x3f_466_, v___f_475_, v_cleanupAnnotations_468_, v_whnfType_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
uint8_t v_tag_478_; 
v_tag_478_ = 0;
struct lean_results_1 _res = {v___y_476_, v_tag_478_};
return _res;
}
else
{
uint8_t v_tag_479_; 
v_tag_479_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg___boxed(lean_object* v_type_480_, lean_object* v_maxFVars_x3f_481_, lean_object* v_k_482_, lean_object* v_cleanupAnnotations_483_, lean_object* v_whnfType_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_490_; uint8_t v_whnfType_boxed_491_; lean_object* v_res_492_; 
v_cleanupAnnotations_boxed_490_ = lean_unbox(v_cleanupAnnotations_483_);
v_whnfType_boxed_491_ = lean_unbox(v_whnfType_484_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg(v_type_480_, v_maxFVars_x3f_481_, v_k_482_, v_cleanupAnnotations_boxed_490_, v_whnfType_boxed_491_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5(lean_object* v_00_u03b1_493_, lean_object* v_type_494_, lean_object* v_maxFVars_x3f_495_, lean_object* v_k_496_, uint8_t v_cleanupAnnotations_497_, uint8_t v_whnfType_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg(v_type_494_, v_maxFVars_x3f_495_, v_k_496_, v_cleanupAnnotations_497_, v_whnfType_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___boxed(lean_object* v_00_u03b1_506_, lean_object* v_type_507_, lean_object* v_maxFVars_x3f_508_, lean_object* v_k_509_, lean_object* v_cleanupAnnotations_510_, lean_object* v_whnfType_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_517_; uint8_t v_whnfType_boxed_518_; lean_object* v_res_519_; 
v_cleanupAnnotations_boxed_517_ = lean_unbox(v_cleanupAnnotations_510_);
v_whnfType_boxed_518_ = lean_unbox(v_whnfType_511_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5(v_00_u03b1_506_, v_type_507_, v_maxFVars_x3f_508_, v_k_509_, v_cleanupAnnotations_boxed_517_, v_whnfType_boxed_518_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
v_res_519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_519_, 0, _res.v0);
}
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
return v_res_519_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg(lean_object* v_name_520_, lean_object* v_levelParams_521_, lean_object* v_type_522_, lean_object* v_value_523_, lean_object* v_hints_524_, lean_object* v___y_525_){
_start:
{
lean_object* v___x_527_; uint8_t v___y_529_; lean_object* v_env_537_; uint8_t v___x_538_; 
v___x_527_ = lean_st_ref_get(v___y_525_);
v_env_537_ = lean_ctor_get(v___x_527_, 0);
lean_inc_ref_n(v_env_537_, 2);
lean_dec(v___x_527_);
v___x_538_ = l_Lean_Environment_hasUnsafe(v_env_537_, v_type_522_);
if (v___x_538_ == 0)
{
uint8_t v___x_539_; 
v___x_539_ = l_Lean_Environment_hasUnsafe(v_env_537_, v_value_523_);
if (v___x_539_ == 0)
{
uint8_t v___x_540_; 
v___x_540_ = 1;
v___y_529_ = v___x_540_;
goto v___jp_528_;
}
else
{
goto v___jp_535_;
}
}
else
{
lean_dec_ref(v_env_537_);
goto v___jp_535_;
}
v___jp_528_:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v_tag_534_; 
lean_inc(v_name_520_);
v___x_530_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_530_, 0, v_name_520_);
lean_ctor_set(v___x_530_, 1, v_levelParams_521_);
lean_ctor_set(v___x_530_, 2, v_type_522_);
v___x_531_ = lean_box(0);
v___x_532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_532_, 0, v_name_520_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
v___x_533_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_533_, 0, v___x_530_);
lean_ctor_set(v___x_533_, 1, v_value_523_);
lean_ctor_set(v___x_533_, 2, v_hints_524_);
lean_ctor_set(v___x_533_, 3, v___x_532_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*4, v___y_529_);
v_tag_534_ = 0;
struct lean_results_1 _res = {v___x_533_, v_tag_534_};
return _res;
}
v___jp_535_:
{
uint8_t v___x_536_; 
v___x_536_ = 0;
v___y_529_ = v___x_536_;
goto v___jp_528_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg___boxed(lean_object* v_name_541_, lean_object* v_levelParams_542_, lean_object* v_type_543_, lean_object* v_value_544_, lean_object* v_hints_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
lean_object* v_res_548_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg(v_name_541_, v_levelParams_542_, v_type_543_, v_value_544_, v_hints_545_, v___y_546_);
v_res_548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_548_, 0, _res.v0);
}
lean_dec(v___y_546_);
return v_res_548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8(lean_object* v_name_549_, lean_object* v_levelParams_550_, lean_object* v_type_551_, lean_object* v_value_552_, lean_object* v_hints_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg(v_name_549_, v_levelParams_550_, v_type_551_, v_value_552_, v_hints_553_, v___y_557_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___boxed(lean_object* v_name_561_, lean_object* v_levelParams_562_, lean_object* v_type_563_, lean_object* v_value_564_, lean_object* v_hints_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8(v_name_561_, v_levelParams_562_, v_type_563_, v_value_564_, v_hints_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
return v_res_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_mkCtorIdx_spec__11(lean_object* v_msg_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
lean_object* v___f_579_; lean_object* v___x_12686__overap_580_; lean_object* v___x_581_; 
v___f_579_ = ((lean_object*)(l_panic___at___00Lean_mkCtorIdx_spec__11___closed__0));
v___x_12686__overap_580_ = lean_panic_fn_borrowed(v___f_579_, v_msg_573_);
lean_inc(v___y_577_);
lean_inc_ref(v___y_576_);
lean_inc(v___y_575_);
lean_inc_ref(v___y_574_);
v___x_581_ = lean_apply_5(v___x_12686__overap_580_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_581_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_581_);
lean_dec_ref(v___x_581_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCtorIdx_spec__11___boxed(lean_object* v_msg_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_mkCtorIdx_spec__11(v_msg_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___lam__0(lean_object* v_cidx_589_, uint8_t v___x_590_, uint8_t v___x_591_, uint8_t v___x_592_, lean_object* v_ys_593_, lean_object* v_x_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = l_Lean_mkRawNatLit(v_cidx_589_);
return l_Lean_Meta_mkLambdaFVars(v_ys_593_, v___x_600_, v___x_590_, v___x_591_, v___x_590_, v___x_591_, v___x_592_, v___y_595_, v___y_596_, v___y_597_, v___y_598_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___lam__0___boxed(lean_object* v_cidx_603_, lean_object* v___x_604_, lean_object* v___x_605_, lean_object* v___x_606_, lean_object* v_ys_607_, lean_object* v_x_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
uint8_t v___x_19076__boxed_614_; uint8_t v___x_19077__boxed_615_; uint8_t v___x_19078__boxed_616_; lean_object* v_res_617_; 
v___x_19076__boxed_614_ = lean_unbox(v___x_604_);
v___x_19077__boxed_615_ = lean_unbox(v___x_605_);
v___x_19078__boxed_616_ = lean_unbox(v___x_606_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___lam__0(v_cidx_603_, v___x_19076__boxed_614_, v___x_19077__boxed_615_, v___x_19078__boxed_616_, v_ys_607_, v_x_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec_ref(v_x_608_);
lean_dec_ref(v_ys_607_);
return v_res_617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5_spec__10(lean_object* v_msgData_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
lean_object* v___x_624_; lean_object* v_env_625_; uint8_t v___x_626_; lean_object* v_env_627_; lean_object* v___x_628_; lean_object* v_toCold_629_; lean_object* v_mctx_630_; lean_object* v_lctx_631_; lean_object* v_options_632_; lean_object* v___x_633_; lean_object* v___x_634_; uint8_t v_tag_635_; 
v___x_624_ = lean_st_ref_get(v___y_622_);
v_env_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc_ref(v_env_625_);
lean_dec(v___x_624_);
v___x_626_ = 0;
v_env_627_ = l_Lean_Environment_setRecordingDeps(v_env_625_, v___x_626_);
v___x_628_ = lean_st_ref_get(v___y_620_);
v_toCold_629_ = lean_ctor_get(v___y_621_, 0);
v_mctx_630_ = lean_ctor_get(v___x_628_, 0);
lean_inc_ref(v_mctx_630_);
lean_dec(v___x_628_);
v_lctx_631_ = lean_ctor_get(v___y_619_, 2);
v_options_632_ = lean_ctor_get(v_toCold_629_, 2);
lean_inc_ref(v_options_632_);
lean_inc_ref(v_lctx_631_);
v___x_633_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_633_, 0, v_env_627_);
lean_ctor_set(v___x_633_, 1, v_mctx_630_);
lean_ctor_set(v___x_633_, 2, v_lctx_631_);
lean_ctor_set(v___x_633_, 3, v_options_632_);
v___x_634_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
lean_ctor_set(v___x_634_, 1, v_msgData_618_);
v_tag_635_ = 0;
struct lean_results_1 _res = {v___x_634_, v_tag_635_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5_spec__10___boxed(lean_object* v_msgData_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5_spec__10(v_msgData_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
return v_res_642_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(lean_object* v_msg_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v_ref_649_; lean_object* v___y_650_; uint8_t v___y_651_; lean_object* v___x_652_; uint8_t v_tag_653_; 
v_ref_649_ = lean_ctor_get(v___y_646_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5_spec__10(v_msg_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
lean_inc(v_ref_649_);
v___x_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_652_, 0, v_ref_649_);
lean_ctor_set(v___x_652_, 1, v___y_650_);
v_tag_653_ = 1;
struct lean_results_1 _res = {v___x_652_, v_tag_653_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg___boxed(lean_object* v_msg_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_){
_start:
{
lean_object* v_res_660_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v_msg_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v_res_660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_660_, 0, _res.v0);
}
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
return v_res_660_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__0(void){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_instMonadEIO___redArg();
return v___x_661_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6(lean_object* v_msg_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v_toApplicative_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_735_; 
v___x_672_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__0);
v___x_673_ = l_StateRefT_x27_instMonad___redArg(v___x_672_);
v_toApplicative_674_ = lean_ctor_get(v___x_673_, 0);
v_isSharedCheck_735_ = !lean_is_exclusive(v___x_673_);
if (v_isSharedCheck_735_ == 0)
{
lean_object* v_unused_736_; 
v_unused_736_ = lean_ctor_get(v___x_673_, 1);
lean_dec(v_unused_736_);
v___x_676_ = v___x_673_;
v_isShared_677_ = v_isSharedCheck_735_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_toApplicative_674_);
lean_dec(v___x_673_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_735_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v_toFunctor_678_; lean_object* v_toSeq_679_; lean_object* v_toSeqLeft_680_; lean_object* v_toSeqRight_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_733_; 
v_toFunctor_678_ = lean_ctor_get(v_toApplicative_674_, 0);
v_toSeq_679_ = lean_ctor_get(v_toApplicative_674_, 2);
v_toSeqLeft_680_ = lean_ctor_get(v_toApplicative_674_, 3);
v_toSeqRight_681_ = lean_ctor_get(v_toApplicative_674_, 4);
v_isSharedCheck_733_ = !lean_is_exclusive(v_toApplicative_674_);
if (v_isSharedCheck_733_ == 0)
{
lean_object* v_unused_734_; 
v_unused_734_ = lean_ctor_get(v_toApplicative_674_, 1);
lean_dec(v_unused_734_);
v___x_683_ = v_toApplicative_674_;
v_isShared_684_ = v_isSharedCheck_733_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_toSeqRight_681_);
lean_inc(v_toSeqLeft_680_);
lean_inc(v_toSeq_679_);
lean_inc(v_toFunctor_678_);
lean_dec(v_toApplicative_674_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_733_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___f_685_; lean_object* v___f_686_; lean_object* v___f_687_; lean_object* v___f_688_; lean_object* v___x_689_; lean_object* v___f_690_; lean_object* v___f_691_; lean_object* v___f_692_; lean_object* v___x_694_; 
v___f_685_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__1));
v___f_686_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__2));
lean_inc_ref(v_toFunctor_678_);
v___f_687_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_687_, 0, v_toFunctor_678_);
v___f_688_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_688_, 0, v_toFunctor_678_);
v___x_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_689_, 0, v___f_687_);
lean_ctor_set(v___x_689_, 1, v___f_688_);
v___f_690_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_690_, 0, v_toSeqRight_681_);
v___f_691_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_691_, 0, v_toSeqLeft_680_);
v___f_692_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_692_, 0, v_toSeq_679_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 4, v___f_690_);
lean_ctor_set(v___x_683_, 3, v___f_691_);
lean_ctor_set(v___x_683_, 2, v___f_692_);
lean_ctor_set(v___x_683_, 1, v___f_685_);
lean_ctor_set(v___x_683_, 0, v___x_689_);
v___x_694_ = v___x_683_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v___f_685_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v___f_692_);
lean_ctor_set(v_reuseFailAlloc_732_, 3, v___f_691_);
lean_ctor_set(v_reuseFailAlloc_732_, 4, v___f_690_);
v___x_694_ = v_reuseFailAlloc_732_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_696_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 1, v___f_686_);
lean_ctor_set(v___x_676_, 0, v___x_694_);
v___x_696_ = v___x_676_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v___f_686_);
v___x_696_ = v_reuseFailAlloc_731_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_697_; lean_object* v_toApplicative_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_729_; 
v___x_697_ = l_StateRefT_x27_instMonad___redArg(v___x_696_);
v_toApplicative_698_ = lean_ctor_get(v___x_697_, 0);
v_isSharedCheck_729_ = !lean_is_exclusive(v___x_697_);
if (v_isSharedCheck_729_ == 0)
{
lean_object* v_unused_730_; 
v_unused_730_ = lean_ctor_get(v___x_697_, 1);
lean_dec(v_unused_730_);
v___x_700_ = v___x_697_;
v_isShared_701_ = v_isSharedCheck_729_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_toApplicative_698_);
lean_dec(v___x_697_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_729_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v_toFunctor_702_; lean_object* v_toSeq_703_; lean_object* v_toSeqLeft_704_; lean_object* v_toSeqRight_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_727_; 
v_toFunctor_702_ = lean_ctor_get(v_toApplicative_698_, 0);
v_toSeq_703_ = lean_ctor_get(v_toApplicative_698_, 2);
v_toSeqLeft_704_ = lean_ctor_get(v_toApplicative_698_, 3);
v_toSeqRight_705_ = lean_ctor_get(v_toApplicative_698_, 4);
v_isSharedCheck_727_ = !lean_is_exclusive(v_toApplicative_698_);
if (v_isSharedCheck_727_ == 0)
{
lean_object* v_unused_728_; 
v_unused_728_ = lean_ctor_get(v_toApplicative_698_, 1);
lean_dec(v_unused_728_);
v___x_707_ = v_toApplicative_698_;
v_isShared_708_ = v_isSharedCheck_727_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_toSeqRight_705_);
lean_inc(v_toSeqLeft_704_);
lean_inc(v_toSeq_703_);
lean_inc(v_toFunctor_702_);
lean_dec(v_toApplicative_698_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_727_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___f_709_; lean_object* v___f_710_; lean_object* v___f_711_; lean_object* v___f_712_; lean_object* v___x_713_; lean_object* v___f_714_; lean_object* v___f_715_; lean_object* v___f_716_; lean_object* v___x_718_; 
v___f_709_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__3));
v___f_710_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___closed__4));
lean_inc_ref(v_toFunctor_702_);
v___f_711_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_711_, 0, v_toFunctor_702_);
v___f_712_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_712_, 0, v_toFunctor_702_);
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___f_711_);
lean_ctor_set(v___x_713_, 1, v___f_712_);
v___f_714_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_714_, 0, v_toSeqRight_705_);
v___f_715_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_715_, 0, v_toSeqLeft_704_);
v___f_716_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_716_, 0, v_toSeq_703_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 4, v___f_714_);
lean_ctor_set(v___x_707_, 3, v___f_715_);
lean_ctor_set(v___x_707_, 2, v___f_716_);
lean_ctor_set(v___x_707_, 1, v___f_709_);
lean_ctor_set(v___x_707_, 0, v___x_713_);
v___x_718_ = v___x_707_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_726_, 1, v___f_709_);
lean_ctor_set(v_reuseFailAlloc_726_, 2, v___f_716_);
lean_ctor_set(v_reuseFailAlloc_726_, 3, v___f_715_);
lean_ctor_set(v_reuseFailAlloc_726_, 4, v___f_714_);
v___x_718_ = v_reuseFailAlloc_726_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
lean_object* v___x_720_; 
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 1, v___f_710_);
lean_ctor_set(v___x_700_, 0, v___x_718_);
v___x_720_ = v___x_700_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v___f_710_);
v___x_720_ = v_reuseFailAlloc_725_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_16055__overap_723_; lean_object* v___x_724_; 
v___x_721_ = lean_box(0);
v___x_722_ = l_instInhabitedOfMonad___redArg(v___x_720_, v___x_721_);
v___x_16055__overap_723_ = lean_panic_fn_borrowed(v___x_722_, v_msg_666_);
lean_dec(v___x_722_);
lean_inc(v___y_670_);
lean_inc_ref(v___y_669_);
lean_inc(v___y_668_);
lean_inc_ref(v___y_667_);
v___x_724_ = lean_apply_5(v___x_16055__overap_723_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_724_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_724_);
lean_dec_ref(v___x_724_);
return _res;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6___boxed(lean_object* v_msg_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v_res_743_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6(v_msg_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v_res_743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_743_, 0, _res.v0);
}
lean_dec(v___y_741_);
lean_dec_ref(v___y_740_);
lean_dec(v___y_739_);
lean_dec_ref(v___y_738_);
return v_res_743_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1(void){
_start:
{
lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_745_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__0));
v___x_746_ = l_Lean_stringToMessageData(v___x_745_);
return v___x_746_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__3(void){
_start:
{
lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_748_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__2));
v___x_749_ = l_Lean_stringToMessageData(v___x_748_);
return v___x_749_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__7(void){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_753_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__6));
v___x_754_ = lean_unsigned_to_nat(11u);
v___x_755_ = lean_unsigned_to_nat(122u);
v___x_756_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__5));
v___x_757_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__4));
v___x_758_ = l_mkPanicMessageWithDecl(v___x_757_, v___x_756_, v___x_755_, v___x_754_, v___x_753_);
return v___x_758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4(lean_object* v_constName_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v___x_774_; lean_object* v_env_775_; uint8_t v___x_776_; lean_object* v___x_777_; 
v___x_774_ = lean_st_ref_get(v___y_763_);
v_env_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc_ref(v_env_775_);
lean_dec(v___x_774_);
v___x_776_ = 0;
v___x_777_ = l_Lean_Environment_findAsync_x3f(v_env_775_, v_constName_759_, v___x_776_);
lean_dec_ref(v_env_775_);
if (lean_obj_tag(v___x_777_) == 1)
{
lean_object* v_val_778_; uint8_t v_kind_779_; 
v_val_778_ = lean_ctor_get(v___x_777_, 0);
lean_inc(v_val_778_);
lean_dec_ref_known(v___x_777_, 1);
v_kind_779_ = lean_ctor_get_uint8(v_val_778_, sizeof(void*)*3);
if (v_kind_779_ == 6)
{
lean_object* v___x_780_; 
v___x_780_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_778_);
if (lean_ptr_tag(v___x_780_) == 6)
{
lean_object* v_val_781_; uint8_t v_tag_782_; 
lean_dec(v_constName_759_);
v_val_781_ = lean_ctor_get(v___x_780_, 0);
lean_inc_ref(v_val_781_);
lean_dec_ref_known(v___x_780_, 1);
v_tag_782_ = 0;
struct lean_results_1 _res = {v_val_781_, v_tag_782_};
return _res;
}
else
{
lean_object* v___x_783_; lean_object* v___y_784_; uint8_t v___y_785_; 
lean_dec_ref(v___x_780_);
v___x_783_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__6(v___x_783_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
if (v___y_785_ == 0)
{
if (!lean_is_scalar(v___y_784_))
{
lean_object* v_val_786_; uint8_t v_tag_787_; 
lean_dec(v_constName_759_);
v_val_786_ = lean_ctor_get(v___y_784_, 0);
lean_inc(v_val_786_);
lean_dec_ref_known(v___y_784_, 1);
v_tag_787_ = 0;
struct lean_results_1 _res = {v_val_786_, v_tag_787_};
return _res;
}
else
{
goto v___jp_765_;
}
}
else
{
uint8_t v_tag_788_; 
lean_dec(v_constName_759_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_784_, v_tag_788_};
return _res;
}
}
}
else
{
lean_dec(v_val_778_);
goto v___jp_765_;
}
}
else
{
lean_dec(v___x_777_);
goto v___jp_765_;
}
v___jp_765_:
{
lean_object* v___x_766_; uint8_t v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_766_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1);
v___x_767_ = 0;
v___x_768_ = l_Lean_MessageData_ofConstName(v_constName_759_, v___x_767_);
v___x_769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_766_);
lean_ctor_set(v___x_769_, 1, v___x_768_);
v___x_770_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__3);
v___x_771_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_771_, 0, v___x_769_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v___x_771_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___boxed(lean_object* v_constName_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4(v_constName_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg(uint8_t v___x_796_, lean_object* v___x_797_, lean_object* v_as_x27_798_, lean_object* v_b_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
if (!lean_is_scalar(v_as_x27_798_))
{
lean_object* v_head_806_; lean_object* v_tail_807_; uint8_t v___x_808_; uint8_t v___x_809_; lean_object* v___y_810_; uint8_t v___y_811_; 
v_head_806_ = lean_ctor_get(v_as_x27_798_, 0);
v_tail_807_ = lean_ctor_get(v_as_x27_798_, 1);
v___x_808_ = 0;
v___x_809_ = 1;
lean_inc(v_head_806_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4(v_head_806_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
lean_object* v_toConstantVal_812_; lean_object* v_cidx_813_; lean_object* v_numFields_814_; lean_object* v_type_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___f_819_; lean_object* v___y_820_; uint8_t v___y_821_; 
v_toConstantVal_812_ = lean_ctor_get(v___y_810_, 0);
lean_inc_ref(v_toConstantVal_812_);
v_cidx_813_ = lean_ctor_get(v___y_810_, 2);
lean_inc(v_cidx_813_);
v_numFields_814_ = lean_ctor_get(v___y_810_, 4);
lean_inc(v_numFields_814_);
lean_dec(v___y_810_);
v_type_815_ = lean_ctor_get(v_toConstantVal_812_, 2);
lean_inc_ref(v_type_815_);
lean_dec_ref(v_toConstantVal_812_);
v___x_816_ = lean_box(v___x_808_);
v___x_817_ = lean_box(v___x_796_);
v___x_818_ = lean_box(v___x_809_);
v___f_819_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_819_, 0, v_cidx_813_);
lean_closure_set(v___f_819_, 1, v___x_816_);
lean_closure_set(v___f_819_, 2, v___x_817_);
lean_closure_set(v___f_819_, 3, v___x_818_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_815_, v___x_797_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
if (v___y_821_ == 0)
{
lean_object* v___x_822_; lean_object* v___y_823_; uint8_t v___y_824_; 
v___x_822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_822_, 0, v_numFields_814_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg(v___y_820_, v___x_822_, v___f_819_, v___x_808_, v___x_808_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v___y_823_ = _res.v0;
v___y_824_ = _res.v1;
}
if (v___y_824_ == 0)
{
lean_object* v___x_825_; 
v___x_825_ = l_Lean_Expr_app___override(v_b_799_, v___y_823_);
v_as_x27_798_ = v_tail_807_;
v_b_799_ = v___x_825_;
goto _start;
}
else
{
lean_dec_ref(v_b_799_);
struct lean_results_1 _res = {v___y_823_, v___y_824_};
return _res;
}
}
else
{
lean_dec_ref(v___f_819_);
lean_dec(v_numFields_814_);
lean_dec_ref(v_b_799_);
struct lean_results_1 _res = {v___y_820_, v___y_821_};
return _res;
}
}
else
{
uint8_t v_tag_828_; 
lean_dec_ref(v_b_799_);
v_tag_828_ = 1;
struct lean_results_1 _res = {v___y_810_, v_tag_828_};
return _res;
}
}
else
{
uint8_t v_tag_805_; 
v_tag_805_ = 0;
struct lean_results_1 _res = {v_b_799_, v_tag_805_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg___boxed(lean_object* v___x_829_, lean_object* v___x_830_, lean_object* v_as_x27_831_, lean_object* v_b_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
uint8_t v___x_19424__boxed_838_; lean_object* v_res_839_; 
v___x_19424__boxed_838_ = lean_unbox(v___x_829_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg(v___x_19424__boxed_838_, v___x_830_, v_as_x27_831_, v_b_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v_as_x27_831_);
lean_dec_ref(v___x_830_);
return v_res_839_;
}
}
static lean_object* _init_l_Lean_mkCtorIdx___lam__0___closed__0(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = lean_box(0);
v___x_841_ = l_Lean_Level_succ___override(v___x_840_);
return v___x_841_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__0(lean_object* v_xs_842_, uint8_t v___x_843_, uint8_t v___x_844_, uint8_t v___x_845_, lean_object* v_val_846_, lean_object* v___x_847_, lean_object* v___x_848_, lean_object* v___x_849_, lean_object* v___x_850_, lean_object* v___x_851_, lean_object* v_ctors_852_, lean_object* v___x_853_, lean_object* v_x_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v_value_861_; lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; 
v___x_865_ = l_Lean_InductiveVal_numCtors(v_val_846_);
v___x_866_ = lean_unsigned_to_nat(1u);
v___x_867_ = lean_nat_dec_eq(v___x_865_, v___x_866_);
lean_dec(v___x_865_);
if (v___x_867_ == 0)
{
lean_object* v___x_868_; lean_object* v___y_869_; uint8_t v___y_870_; 
lean_dec(v___x_853_);
lean_inc_ref(v_x_854_);
lean_inc_ref(v___x_847_);
v___x_868_ = lean_array_push(v___x_847_, v_x_854_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_868_, v___x_848_, v___x_843_, v___x_844_, v___x_843_, v___x_844_, v___x_845_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
lean_dec_ref(v___x_868_);
if (v___y_870_ == 0)
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___y_878_; uint8_t v___y_879_; 
v___x_871_ = lean_obj_once(&l_Lean_mkCtorIdx___lam__0___closed__0, &l_Lean_mkCtorIdx___lam__0___closed__0_once, _init_l_Lean_mkCtorIdx___lam__0___closed__0);
v___x_872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_872_, 0, v___x_871_);
lean_ctor_set(v___x_872_, 1, v___x_849_);
v___x_873_ = l_Lean_mkConst(v___x_850_, v___x_872_);
v___x_874_ = l_Lean_mkAppN(v___x_873_, v___x_851_);
v___x_875_ = l_Lean_Expr_app___override(v___x_874_, v___y_869_);
v___x_876_ = l_Lean_mkAppN(v___x_875_, v___x_847_);
lean_dec_ref(v___x_847_);
lean_inc_ref(v_x_854_);
v___x_877_ = l_Lean_Expr_app___override(v___x_876_, v_x_854_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg(v___x_844_, v___x_851_, v_ctors_852_, v___x_877_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
v_value_861_ = v___y_878_;
goto v___jp_860_;
}
else
{
lean_dec_ref(v_x_854_);
lean_dec_ref(v_xs_842_);
struct lean_results_1 _res = {v___y_878_, v___y_879_};
return _res;
}
}
else
{
lean_dec_ref(v_x_854_);
lean_dec(v___x_850_);
lean_dec(v___x_849_);
lean_dec_ref(v___x_847_);
lean_dec_ref(v_xs_842_);
struct lean_results_1 _res = {v___y_869_, v___y_870_};
return _res;
}
}
else
{
lean_object* v___x_880_; 
lean_dec(v___x_850_);
lean_dec(v___x_849_);
lean_dec_ref(v___x_848_);
lean_dec_ref(v___x_847_);
v___x_880_ = l_Lean_mkRawNatLit(v___x_853_);
v_value_861_ = v___x_880_;
goto v___jp_860_;
}
v___jp_860_:
{
lean_object* v___x_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v___x_862_ = lean_array_push(v_xs_842_, v_x_854_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_862_, v_value_861_, v___x_843_, v___x_844_, v___x_843_, v___x_844_, v___x_845_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
lean_dec_ref(v___x_862_);
struct lean_results_1 _res = {v___y_863_, v___y_864_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__0___boxed(lean_object** _args){
lean_object* v_xs_881_ = _args[0];
lean_object* v___x_882_ = _args[1];
lean_object* v___x_883_ = _args[2];
lean_object* v___x_884_ = _args[3];
lean_object* v_val_885_ = _args[4];
lean_object* v___x_886_ = _args[5];
lean_object* v___x_887_ = _args[6];
lean_object* v___x_888_ = _args[7];
lean_object* v___x_889_ = _args[8];
lean_object* v___x_890_ = _args[9];
lean_object* v_ctors_891_ = _args[10];
lean_object* v___x_892_ = _args[11];
lean_object* v_x_893_ = _args[12];
lean_object* v___y_894_ = _args[13];
lean_object* v___y_895_ = _args[14];
lean_object* v___y_896_ = _args[15];
lean_object* v___y_897_ = _args[16];
lean_object* v___y_898_ = _args[17];
_start:
{
uint8_t v___x_19495__boxed_899_; uint8_t v___x_19496__boxed_900_; uint8_t v___x_19497__boxed_901_; lean_object* v_res_902_; 
v___x_19495__boxed_899_ = lean_unbox(v___x_882_);
v___x_19496__boxed_900_ = lean_unbox(v___x_883_);
v___x_19497__boxed_901_ = lean_unbox(v___x_884_);
{
struct lean_results_1 _res = l_Lean_mkCtorIdx___lam__0(v_xs_881_, v___x_19495__boxed_899_, v___x_19496__boxed_900_, v___x_19497__boxed_901_, v_val_885_, v___x_886_, v___x_887_, v___x_888_, v___x_889_, v___x_890_, v_ctors_891_, v___x_892_, v_x_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_);
v_res_902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_902_, 0, _res.v0);
}
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v_ctors_891_);
lean_dec_ref(v___x_890_);
lean_dec_ref(v_val_885_);
return v_res_902_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___lam__0(lean_object* v_k_903_, lean_object* v_b_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v___x_910_; 
lean_inc(v___y_908_);
lean_inc_ref(v___y_907_);
lean_inc(v___y_906_);
lean_inc_ref(v___y_905_);
v___x_910_ = lean_apply_6(v_k_903_, v_b_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_910_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_910_);
lean_dec_ref(v___x_910_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___lam__0___boxed(lean_object* v_k_911_, lean_object* v_b_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v_res_918_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___lam__0(v_k_911_, v_b_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
return v_res_918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg(lean_object* v_name_919_, uint8_t v_bi_920_, lean_object* v_type_921_, lean_object* v_k_922_, uint8_t v_kind_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
lean_object* v___f_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
v___f_929_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_929_, 0, v_k_922_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_919_, v_bi_920_, v_type_921_, v___f_929_, v_kind_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
if (v___y_931_ == 0)
{
uint8_t v_tag_932_; 
v_tag_932_ = 0;
struct lean_results_1 _res = {v___y_930_, v_tag_932_};
return _res;
}
else
{
uint8_t v_tag_933_; 
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_930_, v_tag_933_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg___boxed(lean_object* v_name_934_, lean_object* v_bi_935_, lean_object* v_type_936_, lean_object* v_k_937_, lean_object* v_kind_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
uint8_t v_bi_boxed_944_; uint8_t v_kind_boxed_945_; lean_object* v_res_946_; 
v_bi_boxed_944_ = lean_unbox(v_bi_935_);
v_kind_boxed_945_ = lean_unbox(v_kind_938_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg(v_name_934_, v_bi_boxed_944_, v_type_936_, v_k_937_, v_kind_boxed_945_, v___y_939_, v___y_940_, v___y_941_, v___y_942_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_940_);
lean_dec_ref(v___y_939_);
return v_res_946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg(lean_object* v_name_947_, lean_object* v_type_948_, lean_object* v_k_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
uint8_t v___x_955_; uint8_t v___x_956_; 
v___x_955_ = 0;
v___x_956_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg(v_name_947_, v___x_955_, v_type_948_, v_k_949_, v___x_956_, v___y_950_, v___y_951_, v___y_952_, v___y_953_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg___boxed(lean_object* v_name_959_, lean_object* v_type_960_, lean_object* v_k_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v_res_967_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg(v_name_959_, v_type_960_, v_k_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
v_res_967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_967_, 0, _res.v0);
}
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
return v_res_967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg(lean_object* v_env_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
lean_object* v___x_972_; lean_object* v_nextMacroScope_973_; lean_object* v_ngen_974_; lean_object* v_auxDeclNGen_975_; lean_object* v_traceState_976_; lean_object* v_recordedDeps_977_; lean_object* v_messages_978_; lean_object* v_infoState_979_; lean_object* v_snapshotTasks_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_1006_; 
v___x_972_ = lean_st_ref_take(v___y_970_);
v_nextMacroScope_973_ = lean_ctor_get(v___x_972_, 1);
v_ngen_974_ = lean_ctor_get(v___x_972_, 2);
v_auxDeclNGen_975_ = lean_ctor_get(v___x_972_, 3);
v_traceState_976_ = lean_ctor_get(v___x_972_, 4);
v_recordedDeps_977_ = lean_ctor_get(v___x_972_, 6);
v_messages_978_ = lean_ctor_get(v___x_972_, 7);
v_infoState_979_ = lean_ctor_get(v___x_972_, 8);
v_snapshotTasks_980_ = lean_ctor_get(v___x_972_, 9);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_972_);
if (v_isSharedCheck_1006_ == 0)
{
lean_object* v_unused_1007_; lean_object* v_unused_1008_; 
v_unused_1007_ = lean_ctor_get(v___x_972_, 5);
lean_dec(v_unused_1007_);
v_unused_1008_ = lean_ctor_get(v___x_972_, 0);
lean_dec(v_unused_1008_);
v___x_982_ = v___x_972_;
v_isShared_983_ = v_isSharedCheck_1006_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_snapshotTasks_980_);
lean_inc(v_infoState_979_);
lean_inc(v_messages_978_);
lean_inc(v_recordedDeps_977_);
lean_inc(v_traceState_976_);
lean_inc(v_auxDeclNGen_975_);
lean_inc(v_ngen_974_);
lean_inc(v_nextMacroScope_973_);
lean_dec(v___x_972_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_1006_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_984_; lean_object* v___x_986_; 
v___x_984_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2);
if (v_isShared_983_ == 0)
{
lean_ctor_set(v___x_982_, 5, v___x_984_);
lean_ctor_set(v___x_982_, 0, v_env_968_);
v___x_986_ = v___x_982_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_env_968_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v_nextMacroScope_973_);
lean_ctor_set(v_reuseFailAlloc_1005_, 2, v_ngen_974_);
lean_ctor_set(v_reuseFailAlloc_1005_, 3, v_auxDeclNGen_975_);
lean_ctor_set(v_reuseFailAlloc_1005_, 4, v_traceState_976_);
lean_ctor_set(v_reuseFailAlloc_1005_, 5, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_1005_, 6, v_recordedDeps_977_);
lean_ctor_set(v_reuseFailAlloc_1005_, 7, v_messages_978_);
lean_ctor_set(v_reuseFailAlloc_1005_, 8, v_infoState_979_);
lean_ctor_set(v_reuseFailAlloc_1005_, 9, v_snapshotTasks_980_);
v___x_986_ = v_reuseFailAlloc_1005_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v_mctx_989_; lean_object* v_zetaDeltaFVarIds_990_; lean_object* v_postponed_991_; lean_object* v_diag_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1003_; 
v___x_987_ = lean_st_ref_put(v___y_970_, v___x_986_);
v___x_988_ = lean_st_ref_take(v___y_969_);
v_mctx_989_ = lean_ctor_get(v___x_988_, 0);
v_zetaDeltaFVarIds_990_ = lean_ctor_get(v___x_988_, 2);
v_postponed_991_ = lean_ctor_get(v___x_988_, 3);
v_diag_992_ = lean_ctor_get(v___x_988_, 4);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_988_);
if (v_isSharedCheck_1003_ == 0)
{
lean_object* v_unused_1004_; 
v_unused_1004_ = lean_ctor_get(v___x_988_, 1);
lean_dec(v_unused_1004_);
v___x_994_ = v___x_988_;
v_isShared_995_ = v_isSharedCheck_1003_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_diag_992_);
lean_inc(v_postponed_991_);
lean_inc(v_zetaDeltaFVarIds_990_);
lean_inc(v_mctx_989_);
lean_dec(v___x_988_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1003_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_999_; 
v___x_996_ = lean_box(0);
v___x_997_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_997_);
v___x_999_ = v___x_994_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_mctx_989_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v___x_997_);
lean_ctor_set(v_reuseFailAlloc_1002_, 2, v_zetaDeltaFVarIds_990_);
lean_ctor_set(v_reuseFailAlloc_1002_, 3, v_postponed_991_);
lean_ctor_set(v_reuseFailAlloc_1002_, 4, v_diag_992_);
v___x_999_ = v_reuseFailAlloc_1002_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
lean_object* v___x_1000_; uint8_t v_tag_1001_; 
v___x_1000_ = lean_st_ref_put(v___y_969_, v___x_999_);
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___x_996_, v_tag_1001_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg___boxed(lean_object* v_env_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v_res_1013_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg(v_env_1009_, v___y_1010_, v___y_1011_);
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
lean_dec(v___y_1011_);
lean_dec(v___y_1010_);
return v_res_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9(lean_object* v_declName_1014_, lean_object* v_impName_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v___x_1021_; lean_object* v_env_1022_; lean_object* v___y_1023_; uint8_t v___y_1024_; 
v___x_1021_ = lean_st_ref_get(v___y_1019_);
v_env_1022_ = lean_ctor_get(v___x_1021_, 0);
lean_inc_ref(v_env_1022_);
lean_dec(v___x_1021_);
{
struct lean_results_1 _res = l_Lean_Compiler_setImplementedBy(v_env_1022_, v_declName_1014_, v_impName_1015_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
if (v___y_1024_ == 0)
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1025_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___y_1023_);
v___x_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v___x_1026_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
}
else
{
return l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg(v___y_1023_, v___y_1017_, v___y_1019_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9___boxed(lean_object* v_declName_1031_, lean_object* v_impName_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9(v_declName_1031_, v_impName_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__1(lean_object* v___x_1042_, lean_object* v___x_1043_, lean_object* v_xs_1044_, uint8_t v___x_1045_, uint8_t v___x_1046_, lean_object* v_val_1047_, lean_object* v___x_1048_, lean_object* v___x_1049_, lean_object* v___x_1050_, lean_object* v___x_1051_, lean_object* v_ctors_1052_, lean_object* v___x_1053_, lean_object* v___x_1054_, lean_object* v_levelParams_1055_, lean_object* v_indName_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v___y_1062_; uint8_t v___y_1063_; 
lean_inc_ref(v___x_1043_);
lean_inc_ref(v___x_1042_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_1042_, v___x_1043_, v___y_1059_, v___y_1060_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
uint8_t v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___f_1068_; lean_object* v___y_1069_; uint8_t v___y_1070_; 
v___x_1064_ = 1;
v___x_1065_ = lean_box(v___x_1045_);
v___x_1066_ = lean_box(v___x_1046_);
v___x_1067_ = lean_box(v___x_1064_);
lean_inc(v___x_1053_);
lean_inc_ref(v_val_1047_);
lean_inc_ref(v_xs_1044_);
v___f_1068_ = lean_alloc_closure((void*)(l_Lean_mkCtorIdx___lam__0___boxed), 18, 12);
lean_closure_set(v___f_1068_, 0, v_xs_1044_);
lean_closure_set(v___f_1068_, 1, v___x_1065_);
lean_closure_set(v___f_1068_, 2, v___x_1066_);
lean_closure_set(v___f_1068_, 3, v___x_1067_);
lean_closure_set(v___f_1068_, 4, v_val_1047_);
lean_closure_set(v___f_1068_, 5, v___x_1048_);
lean_closure_set(v___f_1068_, 6, v___x_1043_);
lean_closure_set(v___f_1068_, 7, v___x_1049_);
lean_closure_set(v___f_1068_, 8, v___x_1050_);
lean_closure_set(v___f_1068_, 9, v___x_1051_);
lean_closure_set(v___f_1068_, 10, v_ctors_1052_);
lean_closure_set(v___f_1068_, 11, v___x_1053_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_1044_, v___y_1062_, v___x_1045_, v___x_1046_, v___x_1046_, v___x_1064_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v___y_1069_ = _res.v0;
v___y_1070_ = _res.v1;
}
lean_dec_ref(v_xs_1044_);
if (v___y_1070_ == 0)
{
lean_object* v___x_1071_; lean_object* v___y_1072_; uint8_t v___y_1073_; 
v___x_1071_ = ((lean_object*)(l_Lean_mkCtorIdx___lam__1___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg(v___x_1071_, v___x_1042_, v___f_1068_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
if (v___y_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v_env_1075_; uint32_t v___x_1076_; lean_object* v___x_1077_; uint32_t v___x_1078_; uint32_t v___x_1079_; lean_object* v___x_1080_; lean_object* v___y_1081_; uint8_t v___y_1082_; lean_object* v___x_1083_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v___x_1074_ = lean_st_ref_get(v___y_1060_);
v_env_1075_ = lean_ctor_get(v___x_1074_, 0);
lean_inc_ref(v_env_1075_);
lean_dec(v___x_1074_);
lean_inc(v___y_1072_);
v___x_1076_ = l_Lean_getMaxHeight(v_env_1075_, v___y_1072_);
v___x_1077_ = lean_unsigned_to_nat(1u);
v___x_1078_ = 1;
v___x_1079_ = lean_uint32_add(v___x_1076_, v___x_1078_);
v___x_1080_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_1080_, 0, v___x_1079_);
lean_inc(v___y_1069_);
lean_inc(v_levelParams_1055_);
lean_inc(v___x_1054_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCtorIdx_spec__8___redArg(v___x_1054_, v_levelParams_1055_, v___y_1069_, v___y_1072_, v___x_1080_, v___y_1060_);
v___y_1081_ = _res.v0;
v___y_1082_ = _res.v1;
}
v___x_1083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1083_, 0, v___y_1081_);
lean_inc_ref(v___x_1083_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_1083_, v___x_1045_, v___y_1059_, v___y_1060_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v_env_1110_; lean_object* v_nextMacroScope_1111_; lean_object* v_ngen_1112_; lean_object* v_auxDeclNGen_1113_; lean_object* v_traceState_1114_; lean_object* v_recordedDeps_1115_; lean_object* v_messages_1116_; lean_object* v_infoState_1117_; lean_object* v_snapshotTasks_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1221_; 
lean_dec(v___y_1107_);
v___x_1109_ = lean_st_ref_take(v___y_1060_);
v_env_1110_ = lean_ctor_get(v___x_1109_, 0);
v_nextMacroScope_1111_ = lean_ctor_get(v___x_1109_, 1);
v_ngen_1112_ = lean_ctor_get(v___x_1109_, 2);
v_auxDeclNGen_1113_ = lean_ctor_get(v___x_1109_, 3);
v_traceState_1114_ = lean_ctor_get(v___x_1109_, 4);
v_recordedDeps_1115_ = lean_ctor_get(v___x_1109_, 6);
v_messages_1116_ = lean_ctor_get(v___x_1109_, 7);
v_infoState_1117_ = lean_ctor_get(v___x_1109_, 8);
v_snapshotTasks_1118_ = lean_ctor_get(v___x_1109_, 9);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1221_ == 0)
{
lean_object* v_unused_1222_; 
v_unused_1222_ = lean_ctor_get(v___x_1109_, 5);
lean_dec(v_unused_1222_);
v___x_1120_ = v___x_1109_;
v_isShared_1121_ = v_isSharedCheck_1221_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_snapshotTasks_1118_);
lean_inc(v_infoState_1117_);
lean_inc(v_messages_1116_);
lean_inc(v_recordedDeps_1115_);
lean_inc(v_traceState_1114_);
lean_inc(v_auxDeclNGen_1113_);
lean_inc(v_ngen_1112_);
lean_inc(v_nextMacroScope_1111_);
lean_inc(v_env_1110_);
lean_dec(v___x_1109_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1221_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
lean_inc(v___x_1054_);
v___x_1122_ = l_Lean_Meta_addToCompletionBlackList(v_env_1110_, v___x_1054_);
v___x_1123_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__1);
v___x_1124_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 5, v___x_1124_);
lean_ctor_set(v___x_1120_, 0, v___x_1122_);
v___x_1126_ = v___x_1120_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1122_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_nextMacroScope_1111_);
lean_ctor_set(v_reuseFailAlloc_1220_, 2, v_ngen_1112_);
lean_ctor_set(v_reuseFailAlloc_1220_, 3, v_auxDeclNGen_1113_);
lean_ctor_set(v_reuseFailAlloc_1220_, 4, v_traceState_1114_);
lean_ctor_set(v_reuseFailAlloc_1220_, 5, v___x_1124_);
lean_ctor_set(v_reuseFailAlloc_1220_, 6, v_recordedDeps_1115_);
lean_ctor_set(v_reuseFailAlloc_1220_, 7, v_messages_1116_);
lean_ctor_set(v_reuseFailAlloc_1220_, 8, v_infoState_1117_);
lean_ctor_set(v_reuseFailAlloc_1220_, 9, v_snapshotTasks_1118_);
v___x_1126_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v_mctx_1129_; lean_object* v_zetaDeltaFVarIds_1130_; lean_object* v_postponed_1131_; lean_object* v_diag_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1218_; 
v___x_1127_ = lean_st_ref_put(v___y_1060_, v___x_1126_);
v___x_1128_ = lean_st_ref_take(v___y_1058_);
v_mctx_1129_ = lean_ctor_get(v___x_1128_, 0);
v_zetaDeltaFVarIds_1130_ = lean_ctor_get(v___x_1128_, 2);
v_postponed_1131_ = lean_ctor_get(v___x_1128_, 3);
v_diag_1132_ = lean_ctor_get(v___x_1128_, 4);
v_isSharedCheck_1218_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1218_ == 0)
{
lean_object* v_unused_1219_; 
v_unused_1219_ = lean_ctor_get(v___x_1128_, 1);
lean_dec(v_unused_1219_);
v___x_1134_ = v___x_1128_;
v_isShared_1135_ = v_isSharedCheck_1218_;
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
v_isShared_1135_ = v_isSharedCheck_1218_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1143_; 
v___x_1136_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__3);
v___x_1137_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__4);
v___x_1138_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1123_);
lean_ctor_set(v___x_1138_, 1, v___x_1123_);
lean_ctor_set(v___x_1138_, 2, v___x_1053_);
v___x_1139_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___closed__0);
v___x_1140_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__6);
v___x_1141_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1136_);
lean_ctor_set(v___x_1141_, 1, v___x_1123_);
lean_ctor_set(v___x_1141_, 2, v___x_1137_);
lean_ctor_set(v___x_1141_, 3, v___x_1123_);
lean_ctor_set(v___x_1141_, 4, v___x_1123_);
lean_ctor_set(v___x_1141_, 5, v___x_1123_);
lean_ctor_set(v___x_1141_, 6, v___x_1138_);
lean_ctor_set(v___x_1141_, 7, v___x_1140_);
lean_ctor_set(v___x_1141_, 8, v___x_1139_);
lean_inc_ref(v___x_1141_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v___x_1141_);
v___x_1143_ = v___x_1134_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v_mctx_1129_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1217_, 2, v_zetaDeltaFVarIds_1130_);
lean_ctor_set(v_reuseFailAlloc_1217_, 3, v_postponed_1131_);
lean_ctor_set(v_reuseFailAlloc_1217_, 4, v_diag_1132_);
v___x_1143_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v_env_1146_; lean_object* v_nextMacroScope_1147_; lean_object* v_ngen_1148_; lean_object* v_auxDeclNGen_1149_; lean_object* v_traceState_1150_; lean_object* v_recordedDeps_1151_; lean_object* v_messages_1152_; lean_object* v_infoState_1153_; lean_object* v_snapshotTasks_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1215_; 
v___x_1144_ = lean_st_ref_put(v___y_1058_, v___x_1143_);
v___x_1145_ = lean_st_ref_take(v___y_1060_);
v_env_1146_ = lean_ctor_get(v___x_1145_, 0);
v_nextMacroScope_1147_ = lean_ctor_get(v___x_1145_, 1);
v_ngen_1148_ = lean_ctor_get(v___x_1145_, 2);
v_auxDeclNGen_1149_ = lean_ctor_get(v___x_1145_, 3);
v_traceState_1150_ = lean_ctor_get(v___x_1145_, 4);
v_recordedDeps_1151_ = lean_ctor_get(v___x_1145_, 6);
v_messages_1152_ = lean_ctor_get(v___x_1145_, 7);
v_infoState_1153_ = lean_ctor_get(v___x_1145_, 8);
v_snapshotTasks_1154_ = lean_ctor_get(v___x_1145_, 9);
v_isSharedCheck_1215_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1215_ == 0)
{
lean_object* v_unused_1216_; 
v_unused_1216_ = lean_ctor_get(v___x_1145_, 5);
lean_dec(v_unused_1216_);
v___x_1156_ = v___x_1145_;
v_isShared_1157_ = v_isSharedCheck_1215_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_snapshotTasks_1154_);
lean_inc(v_infoState_1153_);
lean_inc(v_messages_1152_);
lean_inc(v_recordedDeps_1151_);
lean_inc(v_traceState_1150_);
lean_inc(v_auxDeclNGen_1149_);
lean_inc(v_ngen_1148_);
lean_inc(v_nextMacroScope_1147_);
lean_inc(v_env_1146_);
lean_dec(v___x_1145_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1215_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; lean_object* v___x_1160_; 
lean_inc(v___x_1054_);
v___x_1158_ = l_Lean_addProtected(v_env_1146_, v___x_1054_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 5, v___x_1124_);
lean_ctor_set(v___x_1156_, 0, v___x_1158_);
v___x_1160_ = v___x_1156_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v___x_1158_);
lean_ctor_set(v_reuseFailAlloc_1214_, 1, v_nextMacroScope_1147_);
lean_ctor_set(v_reuseFailAlloc_1214_, 2, v_ngen_1148_);
lean_ctor_set(v_reuseFailAlloc_1214_, 3, v_auxDeclNGen_1149_);
lean_ctor_set(v_reuseFailAlloc_1214_, 4, v_traceState_1150_);
lean_ctor_set(v_reuseFailAlloc_1214_, 5, v___x_1124_);
lean_ctor_set(v_reuseFailAlloc_1214_, 6, v_recordedDeps_1151_);
lean_ctor_set(v_reuseFailAlloc_1214_, 7, v_messages_1152_);
lean_ctor_set(v_reuseFailAlloc_1214_, 8, v_infoState_1153_);
lean_ctor_set(v_reuseFailAlloc_1214_, 9, v_snapshotTasks_1154_);
v___x_1160_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v_mctx_1163_; lean_object* v_zetaDeltaFVarIds_1164_; lean_object* v_postponed_1165_; lean_object* v_diag_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1212_; 
v___x_1161_ = lean_st_ref_put(v___y_1060_, v___x_1160_);
v___x_1162_ = lean_st_ref_take(v___y_1058_);
v_mctx_1163_ = lean_ctor_get(v___x_1162_, 0);
v_zetaDeltaFVarIds_1164_ = lean_ctor_get(v___x_1162_, 2);
v_postponed_1165_ = lean_ctor_get(v___x_1162_, 3);
v_diag_1166_ = lean_ctor_get(v___x_1162_, 4);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1162_);
if (v_isSharedCheck_1212_ == 0)
{
lean_object* v_unused_1213_; 
v_unused_1213_ = lean_ctor_get(v___x_1162_, 1);
lean_dec(v_unused_1213_);
v___x_1168_ = v___x_1162_;
v_isShared_1169_ = v_isSharedCheck_1212_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_diag_1166_);
lean_inc(v_postponed_1165_);
lean_inc(v_zetaDeltaFVarIds_1164_);
lean_inc(v_mctx_1163_);
lean_dec(v___x_1162_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1212_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v___x_1171_; 
lean_inc_ref(v___x_1141_);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 1, v___x_1141_);
v___x_1171_ = v___x_1168_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_mctx_1163_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_zetaDeltaFVarIds_1164_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v_postponed_1165_);
lean_ctor_set(v_reuseFailAlloc_1211_, 4, v_diag_1166_);
v___x_1171_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_env_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1172_ = lean_st_ref_put(v___y_1058_, v___x_1171_);
v___x_1173_ = lean_st_ref_get(v___y_1060_);
v_env_1174_ = lean_ctor_get(v___x_1173_, 0);
lean_inc_ref(v_env_1174_);
lean_dec(v___x_1173_);
v___x_1175_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1174_, v_indName_1056_);
lean_inc(v_indName_1056_);
v___x_1176_ = l_Lean_isMarkedMeta(v_env_1174_, v_indName_1056_, v___x_1175_);
lean_dec(v___x_1175_);
lean_dec_ref(v_env_1174_);
if (v___x_1176_ == 0)
{
lean_dec_ref_known(v___x_1141_, 9);
v___y_1092_ = v___y_1057_;
v___y_1093_ = v___y_1058_;
v___y_1094_ = v___y_1059_;
v___y_1095_ = v___y_1060_;
goto v___jp_1091_;
}
else
{
lean_object* v___x_1177_; lean_object* v_env_1178_; lean_object* v_nextMacroScope_1179_; lean_object* v_ngen_1180_; lean_object* v_auxDeclNGen_1181_; lean_object* v_traceState_1182_; lean_object* v_recordedDeps_1183_; lean_object* v_messages_1184_; lean_object* v_infoState_1185_; lean_object* v_snapshotTasks_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1209_; 
v___x_1177_ = lean_st_ref_take(v___y_1060_);
v_env_1178_ = lean_ctor_get(v___x_1177_, 0);
v_nextMacroScope_1179_ = lean_ctor_get(v___x_1177_, 1);
v_ngen_1180_ = lean_ctor_get(v___x_1177_, 2);
v_auxDeclNGen_1181_ = lean_ctor_get(v___x_1177_, 3);
v_traceState_1182_ = lean_ctor_get(v___x_1177_, 4);
v_recordedDeps_1183_ = lean_ctor_get(v___x_1177_, 6);
v_messages_1184_ = lean_ctor_get(v___x_1177_, 7);
v_infoState_1185_ = lean_ctor_get(v___x_1177_, 8);
v_snapshotTasks_1186_ = lean_ctor_get(v___x_1177_, 9);
v_isSharedCheck_1209_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1209_ == 0)
{
lean_object* v_unused_1210_; 
v_unused_1210_ = lean_ctor_get(v___x_1177_, 5);
lean_dec(v_unused_1210_);
v___x_1188_ = v___x_1177_;
v_isShared_1189_ = v_isSharedCheck_1209_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_snapshotTasks_1186_);
lean_inc(v_infoState_1185_);
lean_inc(v_messages_1184_);
lean_inc(v_recordedDeps_1183_);
lean_inc(v_traceState_1182_);
lean_inc(v_auxDeclNGen_1181_);
lean_inc(v_ngen_1180_);
lean_inc(v_nextMacroScope_1179_);
lean_inc(v_env_1178_);
lean_dec(v___x_1177_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1209_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1190_; lean_object* v___x_1192_; 
lean_inc(v___x_1054_);
v___x_1190_ = l_Lean_markMeta(v_env_1178_, v___x_1054_);
if (v_isShared_1189_ == 0)
{
lean_ctor_set(v___x_1188_, 5, v___x_1124_);
lean_ctor_set(v___x_1188_, 0, v___x_1190_);
v___x_1192_ = v___x_1188_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_nextMacroScope_1179_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_ngen_1180_);
lean_ctor_set(v_reuseFailAlloc_1208_, 3, v_auxDeclNGen_1181_);
lean_ctor_set(v_reuseFailAlloc_1208_, 4, v_traceState_1182_);
lean_ctor_set(v_reuseFailAlloc_1208_, 5, v___x_1124_);
lean_ctor_set(v_reuseFailAlloc_1208_, 6, v_recordedDeps_1183_);
lean_ctor_set(v_reuseFailAlloc_1208_, 7, v_messages_1184_);
lean_ctor_set(v_reuseFailAlloc_1208_, 8, v_infoState_1185_);
lean_ctor_set(v_reuseFailAlloc_1208_, 9, v_snapshotTasks_1186_);
v___x_1192_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v_mctx_1195_; lean_object* v_zetaDeltaFVarIds_1196_; lean_object* v_postponed_1197_; lean_object* v_diag_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1206_; 
v___x_1193_ = lean_st_ref_put(v___y_1060_, v___x_1192_);
v___x_1194_ = lean_st_ref_take(v___y_1058_);
v_mctx_1195_ = lean_ctor_get(v___x_1194_, 0);
v_zetaDeltaFVarIds_1196_ = lean_ctor_get(v___x_1194_, 2);
v_postponed_1197_ = lean_ctor_get(v___x_1194_, 3);
v_diag_1198_ = lean_ctor_get(v___x_1194_, 4);
v_isSharedCheck_1206_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1206_ == 0)
{
lean_object* v_unused_1207_; 
v_unused_1207_ = lean_ctor_get(v___x_1194_, 1);
lean_dec(v_unused_1207_);
v___x_1200_ = v___x_1194_;
v_isShared_1201_ = v_isSharedCheck_1206_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_diag_1198_);
lean_inc(v_postponed_1197_);
lean_inc(v_zetaDeltaFVarIds_1196_);
lean_inc(v_mctx_1195_);
lean_dec(v___x_1194_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1206_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1203_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v___x_1141_);
v___x_1203_ = v___x_1200_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_mctx_1195_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1205_, 2, v_zetaDeltaFVarIds_1196_);
lean_ctor_set(v_reuseFailAlloc_1205_, 3, v_postponed_1197_);
lean_ctor_set(v_reuseFailAlloc_1205_, 4, v_diag_1198_);
v___x_1203_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_object* v___x_1204_; 
v___x_1204_ = lean_st_ref_put(v___y_1058_, v___x_1203_);
v___y_1092_ = v___y_1057_;
v___y_1093_ = v___y_1058_;
v___y_1094_ = v___y_1059_;
v___y_1095_ = v___y_1060_;
goto v___jp_1091_;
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
}
}
else
{
lean_dec_ref_known(v___x_1083_, 1);
lean_dec(v___y_1069_);
lean_dec(v_indName_1056_);
lean_dec(v_levelParams_1055_);
lean_dec(v___x_1054_);
lean_dec(v___x_1053_);
lean_dec_ref(v_val_1047_);
struct lean_results_1 _res = {v___y_1107_, v___y_1108_};
return _res;
}
v___jp_1084_:
{
lean_object* v___y_1087_; uint8_t v___y_1088_; 
{
struct lean_results_1 _res = l_Lean_compileDecl(v___x_1083_, v___x_1046_, v___y_1085_, v___y_1086_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
lean_dec(v___y_1087_);
return l_Lean_enableRealizationsForConst(v___x_1054_, v___y_1085_, v___y_1086_);
}
else
{
lean_dec(v___x_1054_);
struct lean_results_1 _res = {v___y_1087_, v___y_1088_};
return _res;
}
}
v___jp_1091_:
{
lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1096_ = l_Lean_InductiveVal_numCtors(v_val_1047_);
lean_dec_ref(v_val_1047_);
v___x_1097_ = lean_nat_dec_eq(v___x_1096_, v___x_1077_);
lean_dec(v___x_1096_);
if (v___x_1097_ == 0)
{
uint8_t v___x_1098_; 
v___x_1098_ = l_Lean_Compiler_LCNF_isRuntimeBuiltinType(v_indName_1056_);
if (v___x_1098_ == 0)
{
lean_object* v___y_1099_; uint8_t v___y_1100_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl(v_indName_1056_, v_levelParams_1055_, v___y_1069_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v___y_1099_ = _res.v0;
v___y_1100_ = _res.v1;
}
if (v___y_1100_ == 0)
{
lean_object* v___y_1101_; uint8_t v___y_1102_; 
lean_inc(v___x_1054_);
{
struct lean_results_1 _res = l_Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9(v___x_1054_, v___y_1099_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
if (v___y_1102_ == 0)
{
lean_dec(v___y_1101_);
v___y_1085_ = v___y_1094_;
v___y_1086_ = v___y_1095_;
goto v___jp_1084_;
}
else
{
lean_dec_ref_known(v___x_1083_, 1);
lean_dec(v___x_1054_);
struct lean_results_1 _res = {v___y_1101_, v___y_1102_};
return _res;
}
}
else
{
uint8_t v_tag_1103_; 
lean_dec_ref_known(v___x_1083_, 1);
lean_dec(v___x_1054_);
v_tag_1103_ = 1;
struct lean_results_1 _res = {v___y_1099_, v_tag_1103_};
return _res;
}
}
else
{
lean_dec(v___y_1069_);
lean_dec(v_indName_1056_);
lean_dec(v_levelParams_1055_);
v___y_1085_ = v___y_1094_;
v___y_1086_ = v___y_1095_;
goto v___jp_1084_;
}
}
else
{
uint8_t v___x_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; 
lean_dec(v___y_1069_);
lean_dec(v_indName_1056_);
lean_dec(v_levelParams_1055_);
v___x_1104_ = 2;
lean_inc(v___x_1054_);
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v___x_1054_, v___x_1104_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_dec(v___y_1105_);
v___y_1085_ = v___y_1094_;
v___y_1086_ = v___y_1095_;
goto v___jp_1084_;
}
else
{
lean_dec_ref_known(v___x_1083_, 1);
lean_dec(v___x_1054_);
struct lean_results_1 _res = {v___y_1105_, v___y_1106_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1223_; 
lean_dec(v___y_1069_);
lean_dec(v_indName_1056_);
lean_dec(v_levelParams_1055_);
lean_dec(v___x_1054_);
lean_dec(v___x_1053_);
lean_dec_ref(v_val_1047_);
v_tag_1223_ = 1;
struct lean_results_1 _res = {v___y_1072_, v_tag_1223_};
return _res;
}
}
else
{
uint8_t v_tag_1224_; 
lean_dec_ref(v___f_1068_);
lean_dec(v_indName_1056_);
lean_dec(v_levelParams_1055_);
lean_dec(v___x_1054_);
lean_dec(v___x_1053_);
lean_dec_ref(v_val_1047_);
lean_dec_ref(v___x_1042_);
v_tag_1224_ = 1;
struct lean_results_1 _res = {v___y_1069_, v_tag_1224_};
return _res;
}
}
else
{
uint8_t v_tag_1225_; 
lean_dec(v_indName_1056_);
lean_dec(v_levelParams_1055_);
lean_dec(v___x_1054_);
lean_dec(v___x_1053_);
lean_dec(v_ctors_1052_);
lean_dec_ref(v___x_1051_);
lean_dec(v___x_1050_);
lean_dec(v___x_1049_);
lean_dec_ref(v___x_1048_);
lean_dec_ref(v_val_1047_);
lean_dec_ref(v_xs_1044_);
lean_dec_ref(v___x_1043_);
lean_dec_ref(v___x_1042_);
v_tag_1225_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1225_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__1___boxed(lean_object** _args){
lean_object* v___x_1226_ = _args[0];
lean_object* v___x_1227_ = _args[1];
lean_object* v_xs_1228_ = _args[2];
lean_object* v___x_1229_ = _args[3];
lean_object* v___x_1230_ = _args[4];
lean_object* v_val_1231_ = _args[5];
lean_object* v___x_1232_ = _args[6];
lean_object* v___x_1233_ = _args[7];
lean_object* v___x_1234_ = _args[8];
lean_object* v___x_1235_ = _args[9];
lean_object* v_ctors_1236_ = _args[10];
lean_object* v___x_1237_ = _args[11];
lean_object* v___x_1238_ = _args[12];
lean_object* v_levelParams_1239_ = _args[13];
lean_object* v_indName_1240_ = _args[14];
lean_object* v___y_1241_ = _args[15];
lean_object* v___y_1242_ = _args[16];
lean_object* v___y_1243_ = _args[17];
lean_object* v___y_1244_ = _args[18];
lean_object* v___y_1245_ = _args[19];
_start:
{
uint8_t v___x_19834__boxed_1246_; uint8_t v___x_19835__boxed_1247_; lean_object* v_res_1248_; 
v___x_19834__boxed_1246_ = lean_unbox(v___x_1229_);
v___x_19835__boxed_1247_ = lean_unbox(v___x_1230_);
{
struct lean_results_1 _res = l_Lean_mkCtorIdx___lam__1(v___x_1226_, v___x_1227_, v_xs_1228_, v___x_19834__boxed_1246_, v___x_19835__boxed_1247_, v_val_1231_, v___x_1232_, v___x_1233_, v___x_1234_, v___x_1235_, v_ctors_1236_, v___x_1237_, v___x_1238_, v_levelParams_1239_, v_indName_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__15(size_t v_sz_1249_, size_t v_i_1250_, lean_object* v_bs_1251_){
_start:
{
uint8_t v___x_1252_; 
v___x_1252_ = lean_usize_dec_lt(v_i_1250_, v_sz_1249_);
if (v___x_1252_ == 0)
{
return v_bs_1251_;
}
else
{
lean_object* v_v_1253_; lean_object* v___x_1254_; lean_object* v_bs_x27_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; size_t v___x_1260_; size_t v___x_1261_; lean_object* v___x_1262_; 
v_v_1253_ = lean_array_uget(v_bs_1251_, v_i_1250_);
v___x_1254_ = lean_unsigned_to_nat(0u);
v_bs_x27_1255_ = lean_array_uset(v_bs_1251_, v_i_1250_, v___x_1254_);
v___x_1256_ = l_Lean_Expr_fvarId_x21(v_v_1253_);
lean_dec(v_v_1253_);
v___x_1257_ = 1;
v___x_1258_ = lean_box(v___x_1257_);
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1256_);
lean_ctor_set(v___x_1259_, 1, v___x_1258_);
v___x_1260_ = ((size_t)1ULL);
v___x_1261_ = lean_usize_add(v_i_1250_, v___x_1260_);
v___x_1262_ = lean_array_uset(v_bs_x27_1255_, v_i_1250_, v___x_1259_);
v_i_1250_ = v___x_1261_;
v_bs_1251_ = v___x_1262_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__15___boxed(lean_object* v_sz_1264_, lean_object* v_i_1265_, lean_object* v_bs_1266_){
_start:
{
size_t v_sz_boxed_1267_; size_t v_i_boxed_1268_; lean_object* v_res_1269_; 
v_sz_boxed_1267_ = lean_unbox_usize(v_sz_1264_);
lean_dec(v_sz_1264_);
v_i_boxed_1268_ = lean_unbox_usize(v_i_1265_);
lean_dec(v_i_1265_);
v_res_1269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__15(v_sz_boxed_1267_, v_i_boxed_1268_, v_bs_1266_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg(lean_object* v_bs_1270_, lean_object* v_k_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v___y_1277_; uint8_t v___y_1278_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_1270_, v_k_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
uint8_t v_tag_1279_; 
v_tag_1279_ = 0;
struct lean_results_1 _res = {v___y_1277_, v_tag_1279_};
return _res;
}
else
{
uint8_t v_tag_1280_; 
v_tag_1280_ = 1;
struct lean_results_1 _res = {v___y_1277_, v_tag_1280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg___boxed(lean_object* v_bs_1281_, lean_object* v_k_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v_res_1288_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg(v_bs_1281_, v_k_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
v_res_1288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1288_, 0, _res.v0);
}
lean_dec(v___y_1286_);
lean_dec_ref(v___y_1285_);
lean_dec(v___y_1284_);
lean_dec_ref(v___y_1283_);
lean_dec_ref(v_bs_1281_);
return v_res_1288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg(lean_object* v_bs_1289_, lean_object* v_k_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
size_t v_sz_1296_; size_t v___x_1297_; lean_object* v___x_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v_sz_1296_ = lean_array_size(v_bs_1289_);
v___x_1297_ = ((size_t)0ULL);
v___x_1298_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__15(v_sz_1296_, v___x_1297_, v_bs_1289_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg(v___x_1298_, v_k_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
lean_dec_ref(v___x_1298_);
struct lean_results_1 _res = {v___y_1299_, v___y_1300_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg___boxed(lean_object* v_bs_1301_, lean_object* v_k_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v_res_1308_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg(v_bs_1301_, v_k_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
v_res_1308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1308_, 0, _res.v0);
}
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
return v_res_1308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__2(lean_object* v_numParams_1312_, lean_object* v_indName_1313_, lean_object* v___x_1314_, lean_object* v___x_1315_, uint8_t v___x_1316_, uint8_t v___x_1317_, lean_object* v_val_1318_, lean_object* v___x_1319_, lean_object* v_ctors_1320_, lean_object* v___x_1321_, lean_object* v_levelParams_1322_, lean_object* v_xs_1323_, lean_object* v_x_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___f_1342_; 
v___x_1330_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1312_);
lean_inc_ref_n(v_xs_1323_, 3);
v___x_1331_ = l_Array_toSubarray___redArg(v_xs_1323_, v___x_1330_, v_numParams_1312_);
v___x_1332_ = l_Subarray_copy___redArg(v___x_1331_);
v___x_1333_ = lean_array_get_size(v_xs_1323_);
v___x_1334_ = l_Array_toSubarray___redArg(v_xs_1323_, v_numParams_1312_, v___x_1333_);
v___x_1335_ = l_Subarray_copy___redArg(v___x_1334_);
lean_inc(v___x_1314_);
lean_inc(v_indName_1313_);
v___x_1336_ = l_Lean_mkConst(v_indName_1313_, v___x_1314_);
v___x_1337_ = l_Lean_mkAppN(v___x_1336_, v_xs_1323_);
v___x_1338_ = ((lean_object*)(l_Lean_mkCtorIdx___lam__2___closed__1));
v___x_1339_ = l_Lean_mkConst(v___x_1338_, v___x_1315_);
v___x_1340_ = lean_box(v___x_1316_);
v___x_1341_ = lean_box(v___x_1317_);
v___f_1342_ = lean_alloc_closure((void*)(l_Lean_mkCtorIdx___lam__1___boxed), 20, 15);
lean_closure_set(v___f_1342_, 0, v___x_1337_);
lean_closure_set(v___f_1342_, 1, v___x_1339_);
lean_closure_set(v___f_1342_, 2, v_xs_1323_);
lean_closure_set(v___f_1342_, 3, v___x_1340_);
lean_closure_set(v___f_1342_, 4, v___x_1341_);
lean_closure_set(v___f_1342_, 5, v_val_1318_);
lean_closure_set(v___f_1342_, 6, v___x_1335_);
lean_closure_set(v___f_1342_, 7, v___x_1314_);
lean_closure_set(v___f_1342_, 8, v___x_1319_);
lean_closure_set(v___f_1342_, 9, v___x_1332_);
lean_closure_set(v___f_1342_, 10, v_ctors_1320_);
lean_closure_set(v___f_1342_, 11, v___x_1330_);
lean_closure_set(v___f_1342_, 12, v___x_1321_);
lean_closure_set(v___f_1342_, 13, v_levelParams_1322_);
lean_closure_set(v___f_1342_, 14, v_indName_1313_);
return l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg(v_xs_1323_, v___f_1342_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__2___boxed(lean_object** _args){
lean_object* v_numParams_1345_ = _args[0];
lean_object* v_indName_1346_ = _args[1];
lean_object* v___x_1347_ = _args[2];
lean_object* v___x_1348_ = _args[3];
lean_object* v___x_1349_ = _args[4];
lean_object* v___x_1350_ = _args[5];
lean_object* v_val_1351_ = _args[6];
lean_object* v___x_1352_ = _args[7];
lean_object* v_ctors_1353_ = _args[8];
lean_object* v___x_1354_ = _args[9];
lean_object* v_levelParams_1355_ = _args[10];
lean_object* v_xs_1356_ = _args[11];
lean_object* v_x_1357_ = _args[12];
lean_object* v___y_1358_ = _args[13];
lean_object* v___y_1359_ = _args[14];
lean_object* v___y_1360_ = _args[15];
lean_object* v___y_1361_ = _args[16];
lean_object* v___y_1362_ = _args[17];
_start:
{
uint8_t v___x_20211__boxed_1363_; uint8_t v___x_20212__boxed_1364_; lean_object* v_res_1365_; 
v___x_20211__boxed_1363_ = lean_unbox(v___x_1349_);
v___x_20212__boxed_1364_ = lean_unbox(v___x_1350_);
{
struct lean_results_1 _res = l_Lean_mkCtorIdx___lam__2(v_numParams_1345_, v_indName_1346_, v___x_1347_, v___x_1348_, v___x_20211__boxed_1363_, v___x_20212__boxed_1364_, v_val_1351_, v___x_1352_, v_ctors_1353_, v___x_1354_, v_levelParams_1355_, v_xs_1356_, v_x_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec_ref(v_x_1357_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCtorIdx_spec__3(lean_object* v_a_1366_, lean_object* v_a_1367_){
_start:
{
if (!lean_is_scalar(v_a_1366_))
{
lean_object* v_head_1369_; lean_object* v_tail_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1379_; 
v_head_1369_ = lean_ctor_get(v_a_1366_, 0);
v_tail_1370_ = lean_ctor_get(v_a_1366_, 1);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_a_1366_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1372_ = v_a_1366_;
v_isShared_1373_ = v_isSharedCheck_1379_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_tail_1370_);
lean_inc(v_head_1369_);
lean_dec(v_a_1366_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1379_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v___x_1376_; 
v___x_1374_ = l_Lean_mkLevelParam(v_head_1369_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v_a_1367_);
lean_ctor_set(v___x_1372_, 0, v___x_1374_);
v___x_1376_ = v___x_1372_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1374_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v_a_1367_);
v___x_1376_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
v_a_1366_ = v_tail_1370_;
v_a_1367_ = v___x_1376_;
goto _start;
}
}
}
else
{
lean_object* v___x_1368_; 
v___x_1368_ = l_List_reverse___redArg(v_a_1367_);
return v___x_1368_;
}
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0(void){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl_spec__2___redArg___closed__0);
v___x_1381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1380_);
return v___x_1381_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__1(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1382_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0);
v___x_1383_ = lean_unsigned_to_nat(0u);
v___x_1384_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
lean_ctor_set(v___x_1384_, 1, v___x_1383_);
lean_ctor_set(v___x_1384_, 2, v___x_1383_);
lean_ctor_set(v___x_1384_, 3, v___x_1383_);
lean_ctor_set(v___x_1384_, 4, v___x_1382_);
lean_ctor_set(v___x_1384_, 5, v___x_1382_);
lean_ctor_set(v___x_1384_, 6, v___x_1382_);
lean_ctor_set(v___x_1384_, 7, v___x_1382_);
lean_ctor_set(v___x_1384_, 8, v___x_1382_);
lean_ctor_set(v___x_1384_, 9, v___x_1382_);
lean_ctor_set(v___x_1384_, 10, v___x_1382_);
return v___x_1384_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__2(void){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1385_ = lean_unsigned_to_nat(32u);
v___x_1386_ = lean_mk_empty_array_with_capacity(v___x_1385_);
v___x_1387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1386_);
return v___x_1387_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__3(void){
_start:
{
size_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1388_ = ((size_t)5ULL);
v___x_1389_ = lean_unsigned_to_nat(0u);
v___x_1390_ = lean_unsigned_to_nat(32u);
v___x_1391_ = lean_mk_empty_array_with_capacity(v___x_1390_);
v___x_1392_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__2);
v___x_1393_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v___x_1391_);
lean_ctor_set(v___x_1393_, 2, v___x_1389_);
lean_ctor_set(v___x_1393_, 3, v___x_1389_);
lean_ctor_set_usize(v___x_1393_, 4, v___x_1388_);
return v___x_1393_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__4(void){
_start:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1394_ = lean_box(1);
v___x_1395_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__3);
v___x_1396_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__0);
v___x_1397_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1396_);
lean_ctor_set(v___x_1397_, 1, v___x_1395_);
lean_ctor_set(v___x_1397_, 2, v___x_1394_);
return v___x_1397_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__5));
v___x_1400_ = l_Lean_stringToMessageData(v___x_1399_);
return v___x_1400_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__8(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__7));
v___x_1403_ = l_Lean_stringToMessageData(v___x_1402_);
return v___x_1403_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__10(void){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1405_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__9));
v___x_1406_ = l_Lean_stringToMessageData(v___x_1405_);
return v___x_1406_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__12(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1408_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__11));
v___x_1409_ = l_Lean_stringToMessageData(v___x_1408_);
return v___x_1409_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__14(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__13));
v___x_1412_ = l_Lean_stringToMessageData(v___x_1411_);
return v___x_1412_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__16(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__15));
v___x_1415_ = l_Lean_stringToMessageData(v___x_1414_);
return v___x_1415_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__18(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1417_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__17));
v___x_1418_ = l_Lean_stringToMessageData(v___x_1417_);
return v___x_1418_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__20(void){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__19));
v___x_1421_ = l_Lean_stringToMessageData(v___x_1420_);
return v___x_1421_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__22(void){
_start:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1423_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__21));
v___x_1424_ = l_Lean_stringToMessageData(v___x_1423_);
return v___x_1424_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__24(void){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__23));
v___x_1427_ = l_Lean_stringToMessageData(v___x_1426_);
return v___x_1427_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__26(void){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1429_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__25));
v___x_1430_ = l_Lean_stringToMessageData(v___x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg(lean_object* v_msg_1431_, lean_object* v_declHint_1432_, lean_object* v___y_1433_){
_start:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v_env_1437_; uint8_t v___x_1438_; 
v___x_1435_ = lean_box(0);
v___x_1436_ = lean_st_ref_get(v___y_1433_);
v_env_1437_ = lean_ctor_get(v___x_1436_, 0);
lean_inc_ref(v_env_1437_);
lean_dec(v___x_1436_);
v___x_1438_ = l_Lean_Name_isAnonymous(v_declHint_1432_);
if (v___x_1438_ == 0)
{
uint8_t v_isExporting_1439_; 
v_isExporting_1439_ = lean_ctor_get_uint8(v_env_1437_, sizeof(void*)*13);
if (v_isExporting_1439_ == 0)
{
uint8_t v_tag_1440_; 
lean_dec_ref(v_env_1437_);
lean_dec(v_declHint_1432_);
v_tag_1440_ = 0;
struct lean_results_1 _res = {v_msg_1431_, v_tag_1440_};
return _res;
}
else
{
lean_object* v___x_1441_; uint8_t v___x_1442_; 
lean_inc_ref(v_env_1437_);
v___x_1441_ = l_Lean_Environment_setExporting(v_env_1437_, v___x_1438_);
v___x_1442_ = l_Lean_Environment_contains(v___x_1441_, v_declHint_1432_, v_isExporting_1439_);
if (v___x_1442_ == 0)
{
uint8_t v_tag_1443_; 
lean_dec_ref(v___x_1441_);
lean_dec_ref(v_env_1437_);
lean_dec(v_declHint_1432_);
v_tag_1443_ = 0;
struct lean_results_1 _res = {v_msg_1431_, v_tag_1443_};
return _res;
}
else
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v_c_1449_; lean_object* v___x_1450_; 
v___x_1444_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__1);
v___x_1445_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__4);
v___x_1446_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1441_);
v___x_1447_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1441_);
lean_ctor_set(v___x_1447_, 1, v___x_1444_);
lean_ctor_set(v___x_1447_, 2, v___x_1445_);
lean_ctor_set(v___x_1447_, 3, v___x_1446_);
lean_inc(v_declHint_1432_);
v___x_1448_ = l_Lean_MessageData_ofConstName(v_declHint_1432_, v___x_1438_);
v_c_1449_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1449_, 0, v___x_1447_);
lean_ctor_set(v_c_1449_, 1, v___x_1448_);
v___x_1450_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1441_, v_declHint_1432_);
lean_dec_ref(v___x_1441_);
if (!lean_is_scalar(v___x_1450_))
{
lean_object* v_val_1458_; lean_object* v___x_1459_; lean_object* v_modules_1460_; lean_object* v_moduleNames_1461_; lean_object* v_mod_1462_; uint8_t v___x_1475_; 
v_val_1458_ = lean_ctor_get(v___x_1450_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___x_1450_, 1);
v___x_1459_ = l_Lean_Environment_header(v_env_1437_);
lean_dec_ref(v_env_1437_);
v_modules_1460_ = lean_ctor_get(v___x_1459_, 3);
lean_inc_ref(v_modules_1460_);
v_moduleNames_1461_ = lean_ctor_get(v___x_1459_, 4);
lean_inc_ref(v_moduleNames_1461_);
lean_dec_ref(v___x_1459_);
v_mod_1462_ = lean_array_get(v___x_1435_, v_moduleNames_1461_, v_val_1458_);
lean_dec_ref(v_moduleNames_1461_);
v___x_1475_ = l_Lean_isPrivateName(v_declHint_1432_);
lean_dec(v_declHint_1432_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1476_; uint8_t v___x_1477_; 
v___x_1476_ = lean_array_get_size(v_modules_1460_);
v___x_1477_ = lean_nat_dec_lt(v_val_1458_, v___x_1476_);
if (v___x_1477_ == 0)
{
lean_dec_ref(v_modules_1460_);
lean_dec(v_val_1458_);
goto v___jp_1463_;
}
else
{
lean_object* v___x_1478_; lean_object* v_toImport_1479_; uint8_t v_isExported_1480_; 
v___x_1478_ = lean_array_fget(v_modules_1460_, v_val_1458_);
lean_dec(v_val_1458_);
lean_dec_ref(v_modules_1460_);
v_toImport_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc_ref(v_toImport_1479_);
lean_dec(v___x_1478_);
v_isExported_1480_ = lean_ctor_get_uint8(v_toImport_1479_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1479_);
if (v_isExported_1480_ == 0)
{
goto v___jp_1463_;
}
else
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; uint8_t v_tag_1494_; 
v___x_1481_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__16);
v___x_1482_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set(v___x_1482_, 1, v_c_1449_);
v___x_1483_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__18);
v___x_1484_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1482_);
lean_ctor_set(v___x_1484_, 1, v___x_1483_);
v___x_1485_ = l_Lean_MessageData_ofName(v_mod_1462_);
lean_inc_ref(v___x_1485_);
v___x_1486_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1486_, 0, v___x_1484_);
lean_ctor_set(v___x_1486_, 1, v___x_1485_);
v___x_1487_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__20);
v___x_1488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1488_, 0, v___x_1486_);
lean_ctor_set(v___x_1488_, 1, v___x_1487_);
v___x_1489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set(v___x_1489_, 1, v___x_1485_);
v___x_1490_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__22);
v___x_1491_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1489_);
lean_ctor_set(v___x_1491_, 1, v___x_1490_);
v___x_1492_ = l_Lean_MessageData_note(v___x_1491_);
v___x_1493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1493_, 0, v_msg_1431_);
lean_ctor_set(v___x_1493_, 1, v___x_1492_);
v_tag_1494_ = 0;
struct lean_results_1 _res = {v___x_1493_, v_tag_1494_};
return _res;
}
}
}
else
{
lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; uint8_t v_tag_1505_; 
lean_dec_ref(v_modules_1460_);
lean_dec(v_val_1458_);
v___x_1495_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6);
v___x_1496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
lean_ctor_set(v___x_1496_, 1, v_c_1449_);
v___x_1497_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__24);
v___x_1498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1498_, 0, v___x_1496_);
lean_ctor_set(v___x_1498_, 1, v___x_1497_);
v___x_1499_ = l_Lean_MessageData_ofName(v_mod_1462_);
v___x_1500_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1498_);
lean_ctor_set(v___x_1500_, 1, v___x_1499_);
v___x_1501_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__26);
v___x_1502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1500_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = l_Lean_MessageData_note(v___x_1502_);
v___x_1504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1504_, 0, v_msg_1431_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v_tag_1505_ = 0;
struct lean_results_1 _res = {v___x_1504_, v_tag_1505_};
return _res;
}
v___jp_1463_:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v_tag_1474_; 
v___x_1464_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__10);
v___x_1465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
lean_ctor_set(v___x_1465_, 1, v_c_1449_);
v___x_1466_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__12);
v___x_1467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = l_Lean_MessageData_ofName(v_mod_1462_);
v___x_1469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1467_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__14);
v___x_1471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
v___x_1472_ = l_Lean_MessageData_note(v___x_1471_);
v___x_1473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1473_, 0, v_msg_1431_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v_tag_1474_ = 0;
struct lean_results_1 _res = {v___x_1473_, v_tag_1474_};
return _res;
}
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v_tag_1457_; 
lean_dec_ref(v_env_1437_);
lean_dec(v_declHint_1432_);
v___x_1451_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__6);
v___x_1452_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
lean_ctor_set(v___x_1452_, 1, v_c_1449_);
v___x_1453_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___closed__8);
v___x_1454_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1452_);
lean_ctor_set(v___x_1454_, 1, v___x_1453_);
v___x_1455_ = l_Lean_MessageData_note(v___x_1454_);
v___x_1456_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1456_, 0, v_msg_1431_);
lean_ctor_set(v___x_1456_, 1, v___x_1455_);
v_tag_1457_ = 0;
struct lean_results_1 _res = {v___x_1456_, v_tag_1457_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1506_; 
lean_dec_ref(v_env_1437_);
lean_dec(v_declHint_1432_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v_msg_1431_, v_tag_1506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg___boxed(lean_object* v_msg_1507_, lean_object* v_declHint_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg(v_msg_1507_, v_declHint_1508_, v___y_1509_);
v_res_1511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1511_, 0, _res.v0);
}
lean_dec(v___y_1509_);
return v_res_1511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22(lean_object* v_msg_1512_, lean_object* v_declHint_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_){
_start:
{
lean_object* v___y_1519_; uint8_t v___y_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v_tag_1523_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg(v_msg_1512_, v_declHint_1513_, v___y_1517_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
v___x_1521_ = l_Lean_unknownIdentifierMessageTag;
v___x_1522_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v___y_1519_);
v_tag_1523_ = 0;
struct lean_results_1 _res = {v___x_1522_, v_tag_1523_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22___boxed(lean_object* v_msg_1524_, lean_object* v_declHint_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_){
_start:
{
lean_object* v_res_1531_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22(v_msg_1524_, v_declHint_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_);
v_res_1531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1531_, 0, _res.v0);
}
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
return v_res_1531_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg(lean_object* v_ref_1532_, lean_object* v_msg_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v_toCold_1539_; lean_object* v_currRecDepth_1540_; lean_object* v_ref_1541_; uint16_t v_optionFlags_1542_; uint8_t v_suppressElabErrors_1543_; uint8_t v_checkDeprecated_1544_; uint8_t v_isRecordingDeps_1545_; lean_object* v_ref_1546_; lean_object* v___x_1547_; lean_object* v___y_1548_; uint8_t v___y_1549_; 
v_toCold_1539_ = lean_ctor_get(v___y_1536_, 0);
v_currRecDepth_1540_ = lean_ctor_get(v___y_1536_, 1);
v_ref_1541_ = lean_ctor_get(v___y_1536_, 2);
v_optionFlags_1542_ = lean_ctor_get_uint16(v___y_1536_, sizeof(void*)*3);
v_suppressElabErrors_1543_ = lean_ctor_get_uint8(v___y_1536_, sizeof(void*)*3 + 2);
v_checkDeprecated_1544_ = lean_ctor_get_uint8(v___y_1536_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1545_ = lean_ctor_get_uint8(v___y_1536_, sizeof(void*)*3 + 4);
v_ref_1546_ = l_Lean_replaceRef(v_ref_1532_, v_ref_1541_);
lean_inc(v_currRecDepth_1540_);
lean_inc_ref(v_toCold_1539_);
v___x_1547_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1547_, 0, v_toCold_1539_);
lean_ctor_set(v___x_1547_, 1, v_currRecDepth_1540_);
lean_ctor_set(v___x_1547_, 2, v_ref_1546_);
lean_ctor_set_uint16(v___x_1547_, sizeof(void*)*3, v_optionFlags_1542_);
lean_ctor_set_uint8(v___x_1547_, sizeof(void*)*3 + 2, v_suppressElabErrors_1543_);
lean_ctor_set_uint8(v___x_1547_, sizeof(void*)*3 + 3, v_checkDeprecated_1544_);
lean_ctor_set_uint8(v___x_1547_, sizeof(void*)*3 + 4, v_isRecordingDeps_1545_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v_msg_1533_, v___y_1534_, v___y_1535_, v___x_1547_, v___y_1537_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
lean_dec_ref_known(v___x_1547_, 3);
struct lean_results_1 _res = {v___y_1548_, v___y_1549_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg___boxed(lean_object* v_ref_1550_, lean_object* v_msg_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
lean_object* v_res_1557_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg(v_ref_1550_, v_msg_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v_ref_1550_);
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg(lean_object* v_ref_1558_, lean_object* v_msg_1559_, lean_object* v_declHint_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v___y_1566_; uint8_t v___y_1567_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22(v_msg_1559_, v_declHint_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
v___y_1566_ = _res.v0;
v___y_1567_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg(v_ref_1558_, v___y_1566_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg___boxed(lean_object* v_ref_1570_, lean_object* v_msg_1571_, lean_object* v_declHint_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg(v_ref_1570_, v_msg_1571_, v_declHint_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
lean_dec(v_ref_1570_);
return v_res_1578_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__0));
v___x_1581_ = l_Lean_stringToMessageData(v___x_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg(lean_object* v_ref_1582_, lean_object* v_constName_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v___x_1589_; uint8_t v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1589_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___closed__1);
v___x_1590_ = 0;
lean_inc(v_constName_1583_);
v___x_1591_ = l_Lean_MessageData_ofConstName(v_constName_1583_, v___x_1590_);
v___x_1592_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1589_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v___x_1593_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__1);
v___x_1594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1592_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg(v_ref_1582_, v___x_1594_, v_constName_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg___boxed(lean_object* v_ref_1597_, lean_object* v_constName_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_){
_start:
{
lean_object* v_res_1604_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg(v_ref_1597_, v_constName_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
v_res_1604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1604_, 0, _res.v0);
}
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v_ref_1597_);
return v_res_1604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg(lean_object* v_constName_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_){
_start:
{
lean_object* v_ref_1611_; 
v_ref_1611_ = lean_ctor_get(v___y_1608_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg(v_ref_1611_, v_constName_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg___boxed(lean_object* v_constName_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v_res_1620_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg(v_constName_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
v_res_1620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1620_, 0, _res.v0);
}
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
return v_res_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2(lean_object* v_constName_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v___x_1627_; lean_object* v_env_1628_; uint8_t v___x_1629_; lean_object* v___x_1630_; 
v___x_1627_ = lean_st_ref_get(v___y_1625_);
v_env_1628_ = lean_ctor_get(v___x_1627_, 0);
lean_inc_ref(v_env_1628_);
lean_dec(v___x_1627_);
v___x_1629_ = 0;
v___x_1630_ = l_Lean_Environment_find_x3f(v_env_1628_, v_constName_1621_, v___x_1629_);
lean_dec_ref(v_env_1628_);
if (!lean_is_scalar(v___x_1630_))
{
lean_object* v_val_1633_; uint8_t v_tag_1634_; 
lean_dec(v_constName_1621_);
v_val_1633_ = lean_ctor_get(v___x_1630_, 0);
lean_inc(v_val_1633_);
lean_dec_ref_known(v___x_1630_, 1);
v_tag_1634_ = 0;
struct lean_results_1 _res = {v_val_1633_, v_tag_1634_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg(v_constName_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2___boxed(lean_object* v_constName_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v_res_1641_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2(v_constName_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
v_res_1641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1641_, 0, _res.v0);
}
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec_ref(v___y_1636_);
return v_res_1641_;
}
}
static lean_object* _init_l_Lean_mkCtorIdx___lam__3___closed__2(void){
_start:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1644_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4___closed__6));
v___x_1645_ = lean_unsigned_to_nat(62u);
v___x_1646_ = lean_unsigned_to_nat(83u);
v___x_1647_ = ((lean_object*)(l_Lean_mkCtorIdx___lam__3___closed__1));
v___x_1648_ = ((lean_object*)(l_Lean_mkCtorIdx___lam__3___closed__0));
v___x_1649_ = l_mkPanicMessageWithDecl(v___x_1648_, v___x_1647_, v___x_1646_, v___x_1645_, v___x_1644_);
return v___x_1649_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__3(lean_object* v_indName_1650_, uint8_t v___x_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
v___x_1657_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1654_);
v___x_1658_ = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_genCtorIdx;
v___x_1659_ = l_Lean_Option_get___at___00Lean_mkCtorIdx_spec__0(v___x_1657_, v___x_1658_);
lean_dec_ref(v___x_1657_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; uint8_t v_tag_1661_; 
lean_dec(v_indName_1650_);
v___x_1660_ = lean_box(0);
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
else
{
lean_object* v___x_1662_; lean_object* v___y_1663_; uint8_t v___y_1664_; uint8_t v___x_1665_; 
lean_inc(v_indName_1650_);
v___x_1662_ = l_Lean_mkCtorIdxName(v_indName_1650_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_mkCtorIdx_spec__1___redArg(v___x_1662_, v___x_1659_, v___y_1655_);
v___y_1663_ = _res.v0;
v___y_1664_ = _res.v1;
}
v___x_1665_ = lean_unbox(v___y_1663_);
lean_dec(v___y_1663_);
if (v___x_1665_ == 0)
{
lean_object* v___y_1666_; uint8_t v___y_1667_; 
lean_inc(v_indName_1650_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2(v_indName_1650_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
if (lean_obj_tag(v___y_1666_) == 5)
{
lean_object* v_val_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1705_; 
v_val_1668_ = lean_ctor_get(v___y_1666_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___y_1666_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1670_ = v___y_1666_;
v_isShared_1671_ = v_isSharedCheck_1705_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_val_1668_);
lean_dec(v___y_1666_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1705_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v_toConstantVal_1672_; lean_object* v_numParams_1673_; lean_object* v_numIndices_1674_; lean_object* v_ctors_1675_; lean_object* v_levelParams_1676_; lean_object* v_type_1677_; lean_object* v___y_1678_; uint8_t v___y_1679_; 
v_toConstantVal_1672_ = lean_ctor_get(v_val_1668_, 0);
v_numParams_1673_ = lean_ctor_get(v_val_1668_, 1);
lean_inc(v_numParams_1673_);
v_numIndices_1674_ = lean_ctor_get(v_val_1668_, 2);
lean_inc(v_numIndices_1674_);
v_ctors_1675_ = lean_ctor_get(v_val_1668_, 4);
lean_inc(v_ctors_1675_);
v_levelParams_1676_ = lean_ctor_get(v_toConstantVal_1672_, 1);
lean_inc(v_levelParams_1676_);
v_type_1677_ = lean_ctor_get(v_toConstantVal_1672_, 2);
lean_inc_ref_n(v_type_1677_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1677_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_unbox(v___y_1678_);
lean_dec(v___y_1678_);
if (v___x_1680_ == 0)
{
lean_object* v___x_1681_; lean_object* v___y_1682_; uint8_t v___y_1683_; 
lean_inc(v_indName_1650_);
v___x_1681_ = l_Lean_mkCasesOnName(v_indName_1650_);
lean_inc(v___x_1681_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2(v___x_1681_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v___y_1682_ = _res.v0;
v___y_1683_ = _res.v1;
}
if (v___y_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1684_ = l_List_lengthTR___redArg(v_levelParams_1676_);
v___x_1685_ = l_Lean_ConstantInfo_levelParams(v___y_1682_);
lean_dec(v___y_1682_);
v___x_1686_ = l_List_lengthTR___redArg(v___x_1685_);
lean_dec(v___x_1685_);
v___x_1687_ = lean_nat_dec_lt(v___x_1684_, v___x_1686_);
lean_dec(v___x_1686_);
lean_dec(v___x_1684_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; uint8_t v_tag_1689_; 
lean_dec(v___x_1681_);
lean_dec_ref(v_type_1677_);
lean_dec(v_levelParams_1676_);
lean_dec(v_ctors_1675_);
lean_dec(v_numIndices_1674_);
lean_dec(v_numParams_1673_);
lean_del_object(v___x_1670_);
lean_dec_ref(v_val_1668_);
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v___x_1688_ = lean_box(0);
v_tag_1689_ = 0;
struct lean_results_1 _res = {v___x_1688_, v_tag_1689_};
return _res;
}
else
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___f_1694_; lean_object* v___x_1695_; lean_object* v___x_1697_; 
v___x_1690_ = lean_box(0);
lean_inc(v_levelParams_1676_);
v___x_1691_ = l_List_mapTR_loop___at___00Lean_mkCtorIdx_spec__3(v_levelParams_1676_, v___x_1690_);
v___x_1692_ = lean_box(v___x_1651_);
v___x_1693_ = lean_box(v___x_1659_);
lean_inc(v_numParams_1673_);
v___f_1694_ = lean_alloc_closure((void*)(l_Lean_mkCtorIdx___lam__2___boxed), 18, 11);
lean_closure_set(v___f_1694_, 0, v_numParams_1673_);
lean_closure_set(v___f_1694_, 1, v_indName_1650_);
lean_closure_set(v___f_1694_, 2, v___x_1691_);
lean_closure_set(v___f_1694_, 3, v___x_1690_);
lean_closure_set(v___f_1694_, 4, v___x_1692_);
lean_closure_set(v___f_1694_, 5, v___x_1693_);
lean_closure_set(v___f_1694_, 6, v_val_1668_);
lean_closure_set(v___f_1694_, 7, v___x_1681_);
lean_closure_set(v___f_1694_, 8, v_ctors_1675_);
lean_closure_set(v___f_1694_, 9, v___x_1662_);
lean_closure_set(v___f_1694_, 10, v_levelParams_1676_);
v___x_1695_ = lean_nat_add(v_numParams_1673_, v_numIndices_1674_);
lean_dec(v_numIndices_1674_);
lean_dec(v_numParams_1673_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set_tag(v___x_1670_, 1);
lean_ctor_set(v___x_1670_, 0, v___x_1695_);
v___x_1697_ = v___x_1670_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1695_);
v___x_1697_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCtorIdx_spec__5___redArg(v_type_1677_, v___x_1697_, v___f_1694_, v___x_1651_, v___x_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
}
}
}
else
{
uint8_t v_tag_1701_; 
lean_dec(v___x_1681_);
lean_dec_ref(v_type_1677_);
lean_dec(v_levelParams_1676_);
lean_dec(v_ctors_1675_);
lean_dec(v_numIndices_1674_);
lean_dec(v_numParams_1673_);
lean_del_object(v___x_1670_);
lean_dec_ref(v_val_1668_);
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v_tag_1701_ = 1;
struct lean_results_1 _res = {v___y_1682_, v_tag_1701_};
return _res;
}
}
else
{
lean_object* v___x_1702_; uint8_t v_tag_1703_; 
lean_dec_ref(v_type_1677_);
lean_dec(v_levelParams_1676_);
lean_dec(v_ctors_1675_);
lean_dec(v_numIndices_1674_);
lean_dec(v_numParams_1673_);
lean_del_object(v___x_1670_);
lean_dec_ref(v_val_1668_);
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v___x_1702_ = lean_box(0);
v_tag_1703_ = 0;
struct lean_results_1 _res = {v___x_1702_, v_tag_1703_};
return _res;
}
}
else
{
uint8_t v_tag_1704_; 
lean_dec_ref(v_type_1677_);
lean_dec(v_levelParams_1676_);
lean_dec(v_ctors_1675_);
lean_dec(v_numIndices_1674_);
lean_dec(v_numParams_1673_);
lean_del_object(v___x_1670_);
lean_dec_ref(v_val_1668_);
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v_tag_1704_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1704_};
return _res;
}
}
}
else
{
lean_object* v___x_1706_; 
lean_dec(v___y_1666_);
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v___x_1706_ = lean_obj_once(&l_Lean_mkCtorIdx___lam__3___closed__2, &l_Lean_mkCtorIdx___lam__3___closed__2_once, _init_l_Lean_mkCtorIdx___lam__3___closed__2);
return l_panic___at___00Lean_mkCtorIdx_spec__11(v___x_1706_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
}
}
else
{
uint8_t v_tag_1709_; 
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v_tag_1709_ = 1;
struct lean_results_1 _res = {v___y_1666_, v_tag_1709_};
return _res;
}
}
else
{
lean_object* v___x_1710_; uint8_t v_tag_1711_; 
lean_dec(v___x_1662_);
lean_dec(v_indName_1650_);
v___x_1710_ = lean_box(0);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v___x_1710_, v_tag_1711_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__3___boxed(lean_object* v_indName_1712_, lean_object* v___x_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
uint8_t v___x_20839__boxed_1719_; lean_object* v_res_1720_; 
v___x_20839__boxed_1719_ = lean_unbox(v___x_1713_);
{
struct lean_results_1 _res = l_Lean_mkCtorIdx___lam__3(v_indName_1712_, v___x_20839__boxed_1719_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
v_res_1720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1720_, 0, _res.v0);
}
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__4(lean_object* v___x_1721_, lean_object* v_e_1722_){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1723_ = l_Lean_indentD(v_e_1722_);
v___x_1724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1721_);
lean_ctor_set(v___x_1724_, 1, v___x_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx___lam__5(lean_object* v___f_1725_, lean_object* v___f_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_){
_start:
{
lean_object* v___y_1732_; uint8_t v___y_1733_; 
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_1725_, v___f_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
if (v___y_1733_ == 0)
{
uint8_t v_tag_1734_; 
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___y_1732_, v_tag_1734_};
return _res;
}
else
{
uint8_t v_tag_1735_; 
v_tag_1735_ = 1;
struct lean_results_1 _res = {v___y_1732_, v_tag_1735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___lam__5___boxed(lean_object* v___f_1736_, lean_object* v___f_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
lean_object* v_res_1743_; 
{
struct lean_results_1 _res = l_Lean_mkCtorIdx___lam__5(v___f_1736_, v___f_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_);
v_res_1743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1743_, 0, _res.v0);
}
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1738_);
return v_res_1743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0(lean_object* v___y_1744_, uint8_t v_isExporting_1745_, lean_object* v___x_1746_, lean_object* v___y_1747_, lean_object* v___x_1748_, lean_object* v_a_x3f_1749_){
_start:
{
lean_object* v___x_1751_; lean_object* v_env_1752_; lean_object* v_nextMacroScope_1753_; lean_object* v_ngen_1754_; lean_object* v_auxDeclNGen_1755_; lean_object* v_traceState_1756_; lean_object* v_recordedDeps_1757_; lean_object* v_messages_1758_; lean_object* v_infoState_1759_; lean_object* v_snapshotTasks_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1785_; 
v___x_1751_ = lean_st_ref_take(v___y_1744_);
v_env_1752_ = lean_ctor_get(v___x_1751_, 0);
v_nextMacroScope_1753_ = lean_ctor_get(v___x_1751_, 1);
v_ngen_1754_ = lean_ctor_get(v___x_1751_, 2);
v_auxDeclNGen_1755_ = lean_ctor_get(v___x_1751_, 3);
v_traceState_1756_ = lean_ctor_get(v___x_1751_, 4);
v_recordedDeps_1757_ = lean_ctor_get(v___x_1751_, 6);
v_messages_1758_ = lean_ctor_get(v___x_1751_, 7);
v_infoState_1759_ = lean_ctor_get(v___x_1751_, 8);
v_snapshotTasks_1760_ = lean_ctor_get(v___x_1751_, 9);
v_isSharedCheck_1785_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1785_ == 0)
{
lean_object* v_unused_1786_; 
v_unused_1786_ = lean_ctor_get(v___x_1751_, 5);
lean_dec(v_unused_1786_);
v___x_1762_ = v___x_1751_;
v_isShared_1763_ = v_isSharedCheck_1785_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_snapshotTasks_1760_);
lean_inc(v_infoState_1759_);
lean_inc(v_messages_1758_);
lean_inc(v_recordedDeps_1757_);
lean_inc(v_traceState_1756_);
lean_inc(v_auxDeclNGen_1755_);
lean_inc(v_ngen_1754_);
lean_inc(v_nextMacroScope_1753_);
lean_inc(v_env_1752_);
lean_dec(v___x_1751_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1785_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v___x_1764_; lean_object* v___x_1766_; 
v___x_1764_ = l_Lean_Environment_setExporting(v_env_1752_, v_isExporting_1745_);
if (v_isShared_1763_ == 0)
{
lean_ctor_set(v___x_1762_, 5, v___x_1746_);
lean_ctor_set(v___x_1762_, 0, v___x_1764_);
v___x_1766_ = v___x_1762_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1764_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_nextMacroScope_1753_);
lean_ctor_set(v_reuseFailAlloc_1784_, 2, v_ngen_1754_);
lean_ctor_set(v_reuseFailAlloc_1784_, 3, v_auxDeclNGen_1755_);
lean_ctor_set(v_reuseFailAlloc_1784_, 4, v_traceState_1756_);
lean_ctor_set(v_reuseFailAlloc_1784_, 5, v___x_1746_);
lean_ctor_set(v_reuseFailAlloc_1784_, 6, v_recordedDeps_1757_);
lean_ctor_set(v_reuseFailAlloc_1784_, 7, v_messages_1758_);
lean_ctor_set(v_reuseFailAlloc_1784_, 8, v_infoState_1759_);
lean_ctor_set(v_reuseFailAlloc_1784_, 9, v_snapshotTasks_1760_);
v___x_1766_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v_mctx_1769_; lean_object* v_zetaDeltaFVarIds_1770_; lean_object* v_postponed_1771_; lean_object* v_diag_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1782_; 
v___x_1767_ = lean_st_ref_put(v___y_1744_, v___x_1766_);
v___x_1768_ = lean_st_ref_take(v___y_1747_);
v_mctx_1769_ = lean_ctor_get(v___x_1768_, 0);
v_zetaDeltaFVarIds_1770_ = lean_ctor_get(v___x_1768_, 2);
v_postponed_1771_ = lean_ctor_get(v___x_1768_, 3);
v_diag_1772_ = lean_ctor_get(v___x_1768_, 4);
v_isSharedCheck_1782_ = !lean_is_exclusive(v___x_1768_);
if (v_isSharedCheck_1782_ == 0)
{
lean_object* v_unused_1783_; 
v_unused_1783_ = lean_ctor_get(v___x_1768_, 1);
lean_dec(v_unused_1783_);
v___x_1774_ = v___x_1768_;
v_isShared_1775_ = v_isSharedCheck_1782_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_diag_1772_);
lean_inc(v_postponed_1771_);
lean_inc(v_zetaDeltaFVarIds_1770_);
lean_inc(v_mctx_1769_);
lean_dec(v___x_1768_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1782_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v___x_1776_; lean_object* v___x_1778_; 
v___x_1776_ = lean_box(0);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 1, v___x_1748_);
v___x_1778_ = v___x_1774_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v_mctx_1769_);
lean_ctor_set(v_reuseFailAlloc_1781_, 1, v___x_1748_);
lean_ctor_set(v_reuseFailAlloc_1781_, 2, v_zetaDeltaFVarIds_1770_);
lean_ctor_set(v_reuseFailAlloc_1781_, 3, v_postponed_1771_);
lean_ctor_set(v_reuseFailAlloc_1781_, 4, v_diag_1772_);
v___x_1778_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1779_; uint8_t v_tag_1780_; 
v___x_1779_ = lean_st_ref_put(v___y_1747_, v___x_1778_);
v_tag_1780_ = 0;
struct lean_results_1 _res = {v___x_1776_, v_tag_1780_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0___boxed(lean_object* v___y_1787_, lean_object* v_isExporting_1788_, lean_object* v___x_1789_, lean_object* v___y_1790_, lean_object* v___x_1791_, lean_object* v_a_x3f_1792_, lean_object* v___y_1793_){
_start:
{
uint8_t v_isExporting_boxed_1794_; lean_object* v_res_1795_; 
v_isExporting_boxed_1794_ = lean_unbox(v_isExporting_1788_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0(v___y_1787_, v_isExporting_boxed_1794_, v___x_1789_, v___y_1790_, v___x_1791_, v_a_x3f_1792_);
v_res_1795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1795_, 0, _res.v0);
}
lean_dec(v_a_x3f_1792_);
lean_dec(v___y_1790_);
lean_dec(v___y_1787_);
return v_res_1795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg(lean_object* v_x_1796_, uint8_t v_isExporting_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v___x_1803_; lean_object* v_env_1804_; lean_object* v___x_1805_; uint8_t v_isModule_1806_; 
v___x_1803_ = lean_st_ref_get(v___y_1801_);
v_env_1804_ = lean_ctor_get(v___x_1803_, 0);
lean_inc_ref(v_env_1804_);
lean_dec(v___x_1803_);
v___x_1805_ = l_Lean_Environment_header(v_env_1804_);
v_isModule_1806_ = lean_ctor_get_uint8(v___x_1805_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1805_);
if (v_isModule_1806_ == 0)
{
lean_object* v___x_1807_; 
lean_dec_ref(v_env_1804_);
lean_inc(v___y_1801_);
lean_inc_ref(v___y_1800_);
lean_inc(v___y_1799_);
lean_inc_ref(v___y_1798_);
v___x_1807_ = lean_apply_5(v_x_1796_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1807_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1807_);
lean_dec_ref(v___x_1807_);
return _res;
}
else
{
uint8_t v_isExporting_1808_; 
v_isExporting_1808_ = lean_ctor_get_uint8(v_env_1804_, sizeof(void*)*13);
lean_dec_ref(v_env_1804_);
if (v_isExporting_1797_ == 0)
{
if (v_isExporting_1808_ == 0)
{
lean_object* v___x_1863_; 
lean_inc(v___y_1801_);
lean_inc_ref(v___y_1800_);
lean_inc(v___y_1799_);
lean_inc_ref(v___y_1798_);
v___x_1863_ = lean_apply_5(v_x_1796_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1863_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1863_);
lean_dec_ref(v___x_1863_);
return _res;
}
else
{
goto v___jp_1809_;
}
}
else
{
if (v_isExporting_1808_ == 0)
{
goto v___jp_1809_;
}
else
{
lean_object* v___x_1864_; 
lean_inc(v___y_1801_);
lean_inc_ref(v___y_1800_);
lean_inc(v___y_1799_);
lean_inc_ref(v___y_1798_);
v___x_1864_ = lean_apply_5(v_x_1796_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1864_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1864_);
lean_dec_ref(v___x_1864_);
return _res;
}
}
v___jp_1809_:
{
lean_object* v___x_1810_; lean_object* v_env_1811_; lean_object* v_nextMacroScope_1812_; lean_object* v_ngen_1813_; lean_object* v_auxDeclNGen_1814_; lean_object* v_traceState_1815_; lean_object* v_recordedDeps_1816_; lean_object* v_messages_1817_; lean_object* v_infoState_1818_; lean_object* v_snapshotTasks_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1861_; 
v___x_1810_ = lean_st_ref_take(v___y_1801_);
v_env_1811_ = lean_ctor_get(v___x_1810_, 0);
v_nextMacroScope_1812_ = lean_ctor_get(v___x_1810_, 1);
v_ngen_1813_ = lean_ctor_get(v___x_1810_, 2);
v_auxDeclNGen_1814_ = lean_ctor_get(v___x_1810_, 3);
v_traceState_1815_ = lean_ctor_get(v___x_1810_, 4);
v_recordedDeps_1816_ = lean_ctor_get(v___x_1810_, 6);
v_messages_1817_ = lean_ctor_get(v___x_1810_, 7);
v_infoState_1818_ = lean_ctor_get(v___x_1810_, 8);
v_snapshotTasks_1819_ = lean_ctor_get(v___x_1810_, 9);
v_isSharedCheck_1861_ = !lean_is_exclusive(v___x_1810_);
if (v_isSharedCheck_1861_ == 0)
{
lean_object* v_unused_1862_; 
v_unused_1862_ = lean_ctor_get(v___x_1810_, 5);
lean_dec(v_unused_1862_);
v___x_1821_ = v___x_1810_;
v_isShared_1822_ = v_isSharedCheck_1861_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_snapshotTasks_1819_);
lean_inc(v_infoState_1818_);
lean_inc(v_messages_1817_);
lean_inc(v_recordedDeps_1816_);
lean_inc(v_traceState_1815_);
lean_inc(v_auxDeclNGen_1814_);
lean_inc(v_ngen_1813_);
lean_inc(v_nextMacroScope_1812_);
lean_inc(v_env_1811_);
lean_dec(v___x_1810_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1861_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1826_; 
v___x_1823_ = l_Lean_Environment_setExporting(v_env_1811_, v_isExporting_1797_);
v___x_1824_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__2);
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 5, v___x_1824_);
lean_ctor_set(v___x_1821_, 0, v___x_1823_);
v___x_1826_ = v___x_1821_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v___x_1823_);
lean_ctor_set(v_reuseFailAlloc_1860_, 1, v_nextMacroScope_1812_);
lean_ctor_set(v_reuseFailAlloc_1860_, 2, v_ngen_1813_);
lean_ctor_set(v_reuseFailAlloc_1860_, 3, v_auxDeclNGen_1814_);
lean_ctor_set(v_reuseFailAlloc_1860_, 4, v_traceState_1815_);
lean_ctor_set(v_reuseFailAlloc_1860_, 5, v___x_1824_);
lean_ctor_set(v_reuseFailAlloc_1860_, 6, v_recordedDeps_1816_);
lean_ctor_set(v_reuseFailAlloc_1860_, 7, v_messages_1817_);
lean_ctor_set(v_reuseFailAlloc_1860_, 8, v_infoState_1818_);
lean_ctor_set(v_reuseFailAlloc_1860_, 9, v_snapshotTasks_1819_);
v___x_1826_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v_mctx_1829_; lean_object* v_zetaDeltaFVarIds_1830_; lean_object* v_postponed_1831_; lean_object* v_diag_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1858_; 
v___x_1827_ = lean_st_ref_put(v___y_1801_, v___x_1826_);
v___x_1828_ = lean_st_ref_take(v___y_1799_);
v_mctx_1829_ = lean_ctor_get(v___x_1828_, 0);
v_zetaDeltaFVarIds_1830_ = lean_ctor_get(v___x_1828_, 2);
v_postponed_1831_ = lean_ctor_get(v___x_1828_, 3);
v_diag_1832_ = lean_ctor_get(v___x_1828_, 4);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1858_ == 0)
{
lean_object* v_unused_1859_; 
v_unused_1859_ = lean_ctor_get(v___x_1828_, 1);
lean_dec(v_unused_1859_);
v___x_1834_ = v___x_1828_;
v_isShared_1835_ = v_isSharedCheck_1858_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_diag_1832_);
lean_inc(v_postponed_1831_);
lean_inc(v_zetaDeltaFVarIds_1830_);
lean_inc(v_mctx_1829_);
lean_dec(v___x_1828_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1858_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___x_1836_; lean_object* v___x_1838_; 
v___x_1836_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7, &l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7_once, _init_l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_mkCtorIdxImpl___closed__7);
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 1, v___x_1836_);
v___x_1838_ = v___x_1834_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_mctx_1829_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v___x_1836_);
lean_ctor_set(v_reuseFailAlloc_1857_, 2, v_zetaDeltaFVarIds_1830_);
lean_ctor_set(v_reuseFailAlloc_1857_, 3, v_postponed_1831_);
lean_ctor_set(v_reuseFailAlloc_1857_, 4, v_diag_1832_);
v___x_1838_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
lean_object* v___x_1839_; lean_object* v_r_1840_; 
v___x_1839_ = lean_st_ref_put(v___y_1799_, v___x_1838_);
lean_inc(v___y_1801_);
lean_inc_ref(v___y_1800_);
lean_inc(v___y_1799_);
lean_inc_ref(v___y_1798_);
v_r_1840_ = lean_apply_5(v_x_1796_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, lean_box(0));
if (lean_ptr_tag(v_r_1840_) == 0)
{
lean_object* v_a_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1851_; 
v_a_1841_ = lean_ctor_get(v_r_1840_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v_r_1840_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1843_ = v_r_1840_;
v_isShared_1844_ = v_isSharedCheck_1851_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_a_1841_);
lean_dec(v_r_1840_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1851_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v___x_1846_; 
lean_inc(v_a_1841_);
if (v_isShared_1844_ == 0)
{
lean_ctor_set_tag(v___x_1843_, 1);
v___x_1846_ = v___x_1843_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_a_1841_);
v___x_1846_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
lean_object* v___y_1847_; uint8_t v___y_1848_; uint8_t v_tag_1849_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0(v___y_1801_, v_isExporting_1808_, v___x_1824_, v___y_1799_, v___x_1836_, v___x_1846_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
lean_dec_ref(v___x_1846_);
lean_dec(v___y_1847_);
v_tag_1849_ = 0;
struct lean_results_1 _res = {v_a_1841_, v_tag_1849_};
return _res;
}
}
}
else
{
lean_object* v_a_1852_; lean_object* v___x_1853_; lean_object* v___y_1854_; uint8_t v___y_1855_; uint8_t v_tag_1856_; 
v_a_1852_ = lean_ctor_get(v_r_1840_, 0);
lean_inc(v_a_1852_);
lean_dec_ref_known(v_r_1840_, 1);
v___x_1853_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___lam__0(v___y_1801_, v_isExporting_1808_, v___x_1824_, v___y_1799_, v___x_1836_, v___x_1853_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
lean_dec(v___y_1854_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v_a_1852_, v_tag_1856_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg___boxed(lean_object* v_x_1865_, lean_object* v_isExporting_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
uint8_t v_isExporting_boxed_1872_; lean_object* v_res_1873_; 
v_isExporting_boxed_1872_ = lean_unbox(v_isExporting_1866_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg(v_x_1865_, v_isExporting_boxed_1872_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
v_res_1873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1873_, 0, _res.v0);
}
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
return v_res_1873_;
}
}
static lean_object* _init_l_Lean_mkCtorIdx___closed__1(void){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = ((lean_object*)(l_Lean_mkCtorIdx___closed__0));
v___x_1876_ = l_Lean_stringToMessageData(v___x_1875_);
return v___x_1876_;
}
}
static lean_object* _init_l_Lean_mkCtorIdx___closed__3(void){
_start:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1878_ = ((lean_object*)(l_Lean_mkCtorIdx___closed__2));
v___x_1879_ = l_Lean_stringToMessageData(v___x_1878_);
return v___x_1879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorIdx(lean_object* v_indName_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v___x_1886_; uint8_t v___x_1887_; lean_object* v___x_1888_; lean_object* v___f_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___f_1894_; lean_object* v___f_1895_; uint8_t v___x_1896_; 
v___x_1886_ = lean_obj_once(&l_Lean_mkCtorIdx___closed__1, &l_Lean_mkCtorIdx___closed__1_once, _init_l_Lean_mkCtorIdx___closed__1);
v___x_1887_ = 0;
v___x_1888_ = lean_box(v___x_1887_);
lean_inc_n(v_indName_1880_, 2);
v___f_1889_ = lean_alloc_closure((void*)(l_Lean_mkCtorIdx___lam__3___boxed), 7, 2);
lean_closure_set(v___f_1889_, 0, v_indName_1880_);
lean_closure_set(v___f_1889_, 1, v___x_1888_);
v___x_1890_ = l_Lean_MessageData_ofConstName(v_indName_1880_, v___x_1887_);
v___x_1891_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1891_, 0, v___x_1886_);
lean_ctor_set(v___x_1891_, 1, v___x_1890_);
v___x_1892_ = lean_obj_once(&l_Lean_mkCtorIdx___closed__3, &l_Lean_mkCtorIdx___closed__3_once, _init_l_Lean_mkCtorIdx___closed__3);
v___x_1893_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1891_);
lean_ctor_set(v___x_1893_, 1, v___x_1892_);
v___f_1894_ = lean_alloc_closure((void*)(l_Lean_mkCtorIdx___lam__4), 2, 1);
lean_closure_set(v___f_1894_, 0, v___x_1893_);
v___f_1895_ = lean_alloc_closure((void*)(l_Lean_mkCtorIdx___lam__5___boxed), 7, 2);
lean_closure_set(v___f_1895_, 0, v___f_1889_);
lean_closure_set(v___f_1895_, 1, v___f_1894_);
v___x_1896_ = l_Lean_isPrivateName(v_indName_1880_);
lean_dec(v_indName_1880_);
if (v___x_1896_ == 0)
{
uint8_t v___x_1897_; 
v___x_1897_ = 1;
return l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg(v___f_1895_, v___x_1897_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_);
}
else
{
return l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg(v___f_1895_, v___x_1887_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorIdx___boxed(lean_object* v_indName_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_){
_start:
{
lean_object* v_res_1908_; 
{
struct lean_results_1 _res = l_Lean_mkCtorIdx(v_indName_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_);
v_res_1908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1908_, 0, _res.v0);
}
lean_dec(v_a_1906_);
lean_dec_ref(v_a_1905_);
lean_dec(v_a_1904_);
lean_dec_ref(v_a_1903_);
return v_res_1908_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6(uint8_t v___x_1909_, lean_object* v___x_1910_, lean_object* v_as_1911_, lean_object* v_as_x27_1912_, lean_object* v_b_1913_, lean_object* v_a_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___redArg(v___x_1909_, v___x_1910_, v_as_x27_1912_, v_b_1913_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6___boxed(lean_object* v___x_1922_, lean_object* v___x_1923_, lean_object* v_as_1924_, lean_object* v_as_x27_1925_, lean_object* v_b_1926_, lean_object* v_a_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
uint8_t v___x_21270__boxed_1933_; lean_object* v_res_1934_; 
v___x_21270__boxed_1933_ = lean_unbox(v___x_1922_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_mkCtorIdx_spec__6(v___x_21270__boxed_1933_, v___x_1923_, v_as_1924_, v_as_x27_1925_, v_b_1926_, v_a_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_);
v_res_1934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1934_, 0, _res.v0);
}
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
lean_dec(v_as_x27_1925_);
lean_dec(v_as_1924_);
lean_dec_ref(v___x_1923_);
return v_res_1934_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10(lean_object* v_00_u03b1_1935_, lean_object* v_name_1936_, uint8_t v_bi_1937_, lean_object* v_type_1938_, lean_object* v_k_1939_, uint8_t v_kind_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___redArg(v_name_1936_, v_bi_1937_, v_type_1938_, v_k_1939_, v_kind_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1948_, lean_object* v_name_1949_, lean_object* v_bi_1950_, lean_object* v_type_1951_, lean_object* v_k_1952_, lean_object* v_kind_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
uint8_t v_bi_boxed_1959_; uint8_t v_kind_boxed_1960_; lean_object* v_res_1961_; 
v_bi_boxed_1959_ = lean_unbox(v_bi_1950_);
v_kind_boxed_1960_ = lean_unbox(v_kind_1953_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7_spec__10(v_00_u03b1_1948_, v_name_1949_, v_bi_boxed_1959_, v_type_1951_, v_k_1952_, v_kind_boxed_1960_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_);
v_res_1961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1961_, 0, _res.v0);
}
lean_dec(v___y_1957_);
lean_dec_ref(v___y_1956_);
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
return v_res_1961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7(lean_object* v_00_u03b1_1962_, lean_object* v_name_1963_, lean_object* v_type_1964_, lean_object* v_k_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___redArg(v_name_1963_, v_type_1964_, v_k_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7___boxed(lean_object* v_00_u03b1_1973_, lean_object* v_name_1974_, lean_object* v_type_1975_, lean_object* v_k_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
lean_object* v_res_1982_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCtorIdx_spec__7(v_00_u03b1_1973_, v_name_1974_, v_type_1975_, v_k_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_);
v_res_1982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1982_, 0, _res.v0);
}
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec_ref(v___y_1977_);
return v_res_1982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16(lean_object* v_00_u03b1_1983_, lean_object* v_bs_1984_, lean_object* v_k_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
return l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___redArg(v_bs_1984_, v_k_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16___boxed(lean_object* v_00_u03b1_1993_, lean_object* v_bs_1994_, lean_object* v_k_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_){
_start:
{
lean_object* v_res_2001_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10_spec__16(v_00_u03b1_1993_, v_bs_1994_, v_k_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
v_res_2001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2001_, 0, _res.v0);
}
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v___y_1997_);
lean_dec_ref(v___y_1996_);
lean_dec_ref(v_bs_1994_);
return v_res_2001_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10(lean_object* v_00_u03b1_2002_, lean_object* v_bs_2003_, lean_object* v_k_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
return l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___redArg(v_bs_2003_, v_k_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10___boxed(lean_object* v_00_u03b1_2012_, lean_object* v_bs_2013_, lean_object* v_k_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
lean_object* v_res_2020_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00Lean_mkCtorIdx_spec__10(v_00_u03b1_2012_, v_bs_2013_, v_k_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v_res_2020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2020_, 0, _res.v0);
}
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
return v_res_2020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12(lean_object* v_00_u03b1_2021_, lean_object* v_x_2022_, uint8_t v_isExporting_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_){
_start:
{
return l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___redArg(v_x_2022_, v_isExporting_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12___boxed(lean_object* v_00_u03b1_2031_, lean_object* v_x_2032_, lean_object* v_isExporting_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
uint8_t v_isExporting_boxed_2039_; lean_object* v_res_2040_; 
v_isExporting_boxed_2039_ = lean_unbox(v_isExporting_2033_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorIdx_spec__12(v_00_u03b1_2031_, v_x_2032_, v_isExporting_boxed_2039_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
v_res_2040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2040_, 0, _res.v0);
}
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
return v_res_2040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2(lean_object* v_00_u03b1_2041_, lean_object* v_constName_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___redArg(v_constName_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2___boxed(lean_object* v_00_u03b1_2050_, lean_object* v_constName_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
lean_object* v_res_2057_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2(v_00_u03b1_2050_, v_constName_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
v_res_2057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2057_, 0, _res.v0);
}
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
return v_res_2057_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5(lean_object* v_00_u03b1_2058_, lean_object* v_msg_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v_msg_2059_, v___y_2060_, v___y_2061_, v___y_2062_, v___y_2063_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2067_, lean_object* v_msg_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v_res_2074_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5(v_00_u03b1_2067_, v_msg_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_);
v_res_2074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2074_, 0, _res.v0);
}
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
return v_res_2074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13(lean_object* v_env_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_){
_start:
{
return l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___redArg(v_env_2075_, v___y_2077_, v___y_2079_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13___boxed(lean_object* v_env_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_){
_start:
{
lean_object* v_res_2089_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_mkCtorIdx_spec__9_spec__13(v_env_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
v_res_2089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2089_, 0, _res.v0);
}
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
return v_res_2089_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6(lean_object* v_00_u03b1_2090_, lean_object* v_ref_2091_, lean_object* v_constName_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___redArg(v_ref_2091_, v_constName_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6___boxed(lean_object* v_00_u03b1_2100_, lean_object* v_ref_2101_, lean_object* v_constName_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
lean_object* v_res_2108_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6(v_00_u03b1_2100_, v_ref_2101_, v_constName_2102_, v___y_2103_, v___y_2104_, v___y_2105_, v___y_2106_);
v_res_2108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2108_, 0, _res.v0);
}
lean_dec(v___y_2106_);
lean_dec_ref(v___y_2105_);
lean_dec(v___y_2104_);
lean_dec_ref(v___y_2103_);
lean_dec(v_ref_2101_);
return v_res_2108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17(lean_object* v_00_u03b1_2109_, lean_object* v_ref_2110_, lean_object* v_msg_2111_, lean_object* v_declHint_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___redArg(v_ref_2110_, v_msg_2111_, v_declHint_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17___boxed(lean_object* v_00_u03b1_2120_, lean_object* v_ref_2121_, lean_object* v_msg_2122_, lean_object* v_declHint_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
lean_object* v_res_2129_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17(v_00_u03b1_2120_, v_ref_2121_, v_msg_2122_, v_declHint_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v_res_2129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2129_, 0, _res.v0);
}
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
lean_dec(v_ref_2121_);
return v_res_2129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23(lean_object* v_msg_2130_, lean_object* v_declHint_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___redArg(v_msg_2130_, v_declHint_2131_, v___y_2135_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23___boxed(lean_object* v_msg_2139_, lean_object* v_declHint_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_){
_start:
{
lean_object* v_res_2146_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__22_spec__23(v_msg_2139_, v_declHint_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_);
v_res_2146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2146_, 0, _res.v0);
}
lean_dec(v___y_2144_);
lean_dec_ref(v___y_2143_);
lean_dec(v___y_2142_);
lean_dec_ref(v___y_2141_);
return v_res_2146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23(lean_object* v_00_u03b1_2147_, lean_object* v_ref_2148_, lean_object* v_msg_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___redArg(v_ref_2148_, v_msg_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23___boxed(lean_object* v_00_u03b1_2157_, lean_object* v_ref_2158_, lean_object* v_msg_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
lean_object* v_res_2165_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCtorIdx_spec__2_spec__2_spec__6_spec__17_spec__23(v_00_u03b1_2157_, v_ref_2158_, v_msg_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_);
v_res_2165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2165_, 0, _res.v0);
}
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v_ref_2158_);
return v_res_2165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg(lean_object* v_declName_2166_, lean_object* v___y_2167_){
_start:
{
lean_object* v___x_2169_; lean_object* v_env_2170_; lean_object* v___x_2171_; uint8_t v_tag_2172_; 
v___x_2169_ = lean_st_ref_get(v___y_2167_);
v_env_2170_ = lean_ctor_get(v___x_2169_, 0);
lean_inc_ref(v_env_2170_);
lean_dec(v___x_2169_);
v___x_2171_ = l_Lean_isInductiveCore_x3f(v_env_2170_, v_declName_2166_);
lean_dec_ref(v_env_2170_);
v_tag_2172_ = 0;
struct lean_results_1 _res = {v___x_2171_, v_tag_2172_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg___boxed(lean_object* v_declName_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
lean_object* v_res_2176_; 
{
struct lean_results_1 _res = l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg(v_declName_2173_, v___y_2174_);
v_res_2176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2176_, 0, _res.v0);
}
lean_dec(v___y_2174_);
lean_dec(v_declName_2173_);
return v_res_2176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0(lean_object* v_declName_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
return l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg(v_declName_2177_, v___y_2181_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___boxed(lean_object* v_declName_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_){
_start:
{
lean_object* v_res_2191_; 
{
struct lean_results_1 _res = l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0(v_declName_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_);
v_res_2191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2191_, 0, _res.v0);
}
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v_declName_2185_);
return v_res_2191_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__0(void){
_start:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2192_ = lean_unsigned_to_nat(0u);
v___x_2193_ = l_Lean_mkRawNatLit(v___x_2192_);
return v___x_2193_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__2(void){
_start:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = ((lean_object*)(l_Lean_Meta_mkCtorIdxApp___closed__1));
v___x_2196_ = l_Lean_stringToMessageData(v___x_2195_);
return v___x_2196_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__5(void){
_start:
{
uint8_t v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2202_ = 0;
v___x_2203_ = ((lean_object*)(l_Lean_Meta_mkCtorIdxApp___closed__4));
v___x_2204_ = l_Lean_MessageData_ofConstName(v___x_2203_, v___x_2202_);
return v___x_2204_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__6(void){
_start:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; 
v___x_2205_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__5, &l_Lean_Meta_mkCtorIdxApp___closed__5_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__5);
v___x_2206_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__2, &l_Lean_Meta_mkCtorIdxApp___closed__2_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__2);
v___x_2207_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
lean_ctor_set(v___x_2207_, 1, v___x_2205_);
return v___x_2207_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__8(void){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2209_ = ((lean_object*)(l_Lean_Meta_mkCtorIdxApp___closed__7));
v___x_2210_ = l_Lean_stringToMessageData(v___x_2209_);
return v___x_2210_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__9(void){
_start:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2211_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__8, &l_Lean_Meta_mkCtorIdxApp___closed__8_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__8);
v___x_2212_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__6, &l_Lean_Meta_mkCtorIdxApp___closed__6_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__6);
v___x_2213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v___x_2211_);
return v___x_2213_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__11(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = ((lean_object*)(l_Lean_Meta_mkCtorIdxApp___closed__10));
v___x_2216_ = l_Lean_stringToMessageData(v___x_2215_);
return v___x_2216_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__12(void){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2217_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__5, &l_Lean_Meta_mkCtorIdxApp___closed__5_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__5);
v___x_2218_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__11, &l_Lean_Meta_mkCtorIdxApp___closed__11_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__11);
v___x_2219_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
lean_ctor_set(v___x_2219_, 1, v___x_2217_);
return v___x_2219_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__14(void){
_start:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2221_ = ((lean_object*)(l_Lean_Meta_mkCtorIdxApp___closed__13));
v___x_2222_ = l_Lean_stringToMessageData(v___x_2221_);
return v___x_2222_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorIdxApp___closed__15(void){
_start:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2223_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__14, &l_Lean_Meta_mkCtorIdxApp___closed__14_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__14);
v___x_2224_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__12, &l_Lean_Meta_mkCtorIdxApp___closed__12_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__12);
v___x_2225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2225_, 0, v___x_2224_);
lean_ctor_set(v___x_2225_, 1, v___x_2223_);
return v___x_2225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCtorIdxApp(lean_object* v_e_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_){
_start:
{
lean_object* v___y_2235_; lean_object* v___y_2236_; lean_object* v___y_2237_; lean_object* v___x_2246_; 
lean_inc_ref(v_e_2228_);
v___x_2246_ = lean_infer_type(v_e_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_);
if (lean_ptr_tag(v___x_2246_) == 0)
{
lean_object* v_a_2247_; lean_object* v___y_2248_; uint8_t v___y_2249_; 
v_a_2247_ = lean_ctor_get(v___x_2246_, 0);
lean_inc(v_a_2247_);
lean_dec_ref_known(v___x_2246_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_2247_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_);
v___y_2248_ = _res.v0;
v___y_2249_ = _res.v1;
}
if (v___y_2249_ == 0)
{
lean_object* v_fn_2251_; lean_object* v_args_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2289_ = l_Lean_Expr_getAppFn(v___y_2248_);
v___x_2290_ = l_Lean_Expr_isApp(v___y_2248_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; 
v___x_2291_ = ((lean_object*)(l_Lean_Meta_mkCtorIdxApp___closed__16));
v_fn_2251_ = v___x_2289_;
v_args_2252_ = v___x_2291_;
v___y_2253_ = v_a_2229_;
v___y_2254_ = v_a_2230_;
v___y_2255_ = v_a_2231_;
v___y_2256_ = v_a_2232_;
goto v___jp_2250_;
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2293_; 
v___x_2292_ = l_Lean_Expr_getAppNumArgs(v___y_2248_);
v___x_2293_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2292_, v___y_2248_);
lean_dec(v___x_2292_);
v_fn_2251_ = v___x_2289_;
v_args_2252_ = v___x_2293_;
v___y_2253_ = v_a_2229_;
v___y_2254_ = v_a_2230_;
v___y_2255_ = v_a_2231_;
v___y_2256_ = v_a_2232_;
goto v___jp_2250_;
}
v___jp_2250_:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2257_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__9, &l_Lean_Meta_mkCtorIdxApp___closed__9_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__9);
v___x_2258_ = l_Lean_indentExpr(v___y_2248_);
v___x_2259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2257_);
lean_ctor_set(v___x_2259_, 1, v___x_2258_);
if (lean_ptr_tag(v_fn_2251_) == 4)
{
lean_object* v_declName_2260_; lean_object* v_us_2261_; lean_object* v___y_2262_; uint8_t v___y_2263_; 
v_declName_2260_ = lean_ctor_get(v_fn_2251_, 0);
lean_inc(v_declName_2260_);
v_us_2261_ = lean_ctor_get(v_fn_2251_, 1);
lean_inc(v_us_2261_);
lean_dec_ref_known(v_fn_2251_, 2);
{
struct lean_results_1 _res = l_Lean_isInductive_x3f___at___00Lean_Meta_mkCtorIdxApp_spec__0___redArg(v_declName_2260_, v___y_2256_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (lean_obj_tag(v___y_2262_) == 1)
{
lean_object* v_val_2264_; lean_object* v_ctors_2265_; 
lean_dec_ref_known(v___x_2259_, 2);
v_val_2264_ = lean_ctor_get(v___y_2262_, 0);
lean_inc(v_val_2264_);
lean_dec_ref_known(v___y_2262_, 1);
v_ctors_2265_ = lean_ctor_get(v_val_2264_, 4);
lean_inc(v_ctors_2265_);
lean_dec(v_val_2264_);
if (!lean_is_scalar(v_ctors_2265_))
{
lean_object* v_tail_2266_; lean_object* v___x_2268_; uint8_t v_isShared_2269_; uint8_t v_isSharedCheck_2283_; 
v_tail_2266_ = lean_ctor_get(v_ctors_2265_, 1);
v_isSharedCheck_2283_ = !lean_is_exclusive(v_ctors_2265_);
if (v_isSharedCheck_2283_ == 0)
{
lean_object* v_unused_2284_; 
v_unused_2284_ = lean_ctor_get(v_ctors_2265_, 0);
lean_dec(v_unused_2284_);
v___x_2268_ = v_ctors_2265_;
v_isShared_2269_ = v_isSharedCheck_2283_;
goto v_resetjp_2267_;
}
else
{
lean_inc(v_tail_2266_);
lean_dec(v_ctors_2265_);
v___x_2268_ = lean_box(0);
v_isShared_2269_ = v_isSharedCheck_2283_;
goto v_resetjp_2267_;
}
v_resetjp_2267_:
{
if (lean_obj_tag(v_tail_2266_) == 0)
{
lean_del_object(v___x_2268_);
lean_dec(v_us_2261_);
lean_dec(v_declName_2260_);
lean_dec_ref(v_args_2252_);
lean_dec_ref(v_e_2228_);
goto v___jp_2243_;
}
else
{
uint8_t v___x_2270_; lean_object* v___x_2271_; lean_object* v_env_2272_; lean_object* v___x_2273_; uint8_t v___x_2274_; 
lean_dec(v_tail_2266_);
v___x_2270_ = 1;
v___x_2271_ = lean_st_ref_get(v___y_2256_);
v_env_2272_ = lean_ctor_get(v___x_2271_, 0);
lean_inc_ref(v_env_2272_);
lean_dec(v___x_2271_);
lean_inc(v_declName_2260_);
v___x_2273_ = l_Lean_mkCtorIdxName(v_declName_2260_);
v___x_2274_ = l_Lean_Environment_contains(v_env_2272_, v___x_2273_, v___x_2270_);
lean_dec_ref(v_env_2272_);
if (v___x_2274_ == 0)
{
lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2278_; 
lean_dec(v_us_2261_);
lean_dec(v_declName_2260_);
lean_dec_ref(v_args_2252_);
lean_dec_ref(v_e_2228_);
v___x_2275_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__15, &l_Lean_Meta_mkCtorIdxApp___closed__15_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__15);
v___x_2276_ = l_Lean_MessageData_ofName(v___x_2273_);
if (v_isShared_2269_ == 0)
{
lean_ctor_set_tag(v___x_2268_, 8);
lean_ctor_set(v___x_2268_, 1, v___x_2276_);
lean_ctor_set(v___x_2268_, 0, v___x_2275_);
v___x_2278_ = v___x_2268_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v___x_2275_);
lean_ctor_set(v_reuseFailAlloc_2282_, 1, v___x_2276_);
v___x_2278_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
lean_object* v___y_2279_; uint8_t v___y_2280_; uint8_t v_tag_2281_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v___x_2278_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
v___y_2279_ = _res.v0;
v___y_2280_ = _res.v1;
}
v_tag_2281_ = 1;
struct lean_results_1 _res = {v___y_2279_, v_tag_2281_};
return _res;
}
}
else
{
lean_dec(v___x_2273_);
lean_del_object(v___x_2268_);
v___y_2235_ = v_args_2252_;
v___y_2236_ = v_declName_2260_;
v___y_2237_ = v_us_2261_;
goto v___jp_2234_;
}
}
}
}
else
{
lean_dec(v_us_2261_);
lean_dec(v_declName_2260_);
lean_dec_ref(v_args_2252_);
lean_dec_ref(v_e_2228_);
goto v___jp_2243_;
}
}
else
{
lean_dec(v___y_2262_);
lean_dec(v_us_2261_);
lean_dec(v_declName_2260_);
lean_dec_ref(v_args_2252_);
lean_dec_ref(v_e_2228_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v___x_2259_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
}
}
else
{
lean_dec_ref(v_args_2252_);
lean_dec_ref(v_fn_2251_);
lean_dec_ref(v_e_2228_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_mkCtorIdx_spec__4_spec__5___redArg(v___x_2259_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
}
}
}
else
{
lean_dec_ref(v_e_2228_);
struct lean_results_1 _res = {v___y_2248_, v___y_2249_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2228_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2246_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2246_);
lean_dec_ref(v___x_2246_);
return _res;
}
v___jp_2234_:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; uint8_t v_tag_2242_; 
v___x_2238_ = l_Lean_mkCtorIdxName(v___y_2236_);
v___x_2239_ = l_Lean_Expr_const___override(v___x_2238_, v___y_2237_);
v___x_2240_ = l_Lean_mkAppN(v___x_2239_, v___y_2235_);
lean_dec_ref(v___y_2235_);
v___x_2241_ = l_Lean_Expr_app___override(v___x_2240_, v_e_2228_);
v_tag_2242_ = 0;
struct lean_results_1 _res = {v___x_2241_, v_tag_2242_};
return _res;
}
v___jp_2243_:
{
lean_object* v___x_2244_; uint8_t v_tag_2245_; 
v___x_2244_ = lean_obj_once(&l_Lean_Meta_mkCtorIdxApp___closed__0, &l_Lean_Meta_mkCtorIdxApp___closed__0_once, _init_l_Lean_Meta_mkCtorIdxApp___closed__0);
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorIdxApp___boxed(lean_object* v_e_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_){
_start:
{
lean_object* v_res_2300_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCtorIdxApp(v_e_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_);
v_res_2300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2300_, 0, _res.v0);
}
lean_dec(v_a_2298_);
lean_dec_ref(v_a_2297_);
lean_dec(v_a_2296_);
lean_dec_ref(v_a_2295_);
return v_res_2300_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Deprecated(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorIdx_2118508740____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_genCtorIdx = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_genCtorIdx);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* initialize_Lean_Linter_Deprecated(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Constructions_CtorIdx(builtin);
}
#ifdef __cplusplus
}
#endif
