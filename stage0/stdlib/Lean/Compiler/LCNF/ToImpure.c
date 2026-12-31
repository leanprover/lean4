// Lean compiler output
// Module: Lean.Compiler.LCNF.ToImpure
// Imports: import Lean.Compiler.LCNF.ToImpureType public import Lean.Compiler.LCNF.PassManager import Lean.Compiler.LCNF.PhaseExt import Lean.Compiler.IR.UnboxResult import Lean.Compiler.ExportAttr import Lean.Compiler.ImplementedByAttr import Init.Data.Format.Macro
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_toImpureType(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addParam(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isVoid(lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_liftIOCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Compiler_LCNF_Nat_isPossibleRef(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getCtorLayout(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_spillLinkIdx;
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedLetDecl_default___redArg();
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t, lean_object*, lean_object*, uint8_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_nameToImpureType(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(lean_object*);
lean_object* l_Lean_Compiler_LCNF_numSpillObjs(lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_spillCtorInfo(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CtorInfo_type(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LitValue_impureTypeScalarNumLit(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
lean_object* l_Lean_Expr_constName_x21(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_getImplementedBy_x3f(lean_object*, lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
uint8_t l_Lean_TagAttribute_hasTag(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
uint8_t l_Lean_isExport(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
uint8_t l_Lean_IR_UnboxResult_hasUnboxAttr(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_resultLayoutExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tagged_return"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(42, 116, 83, 63, 133, 144, 27, 22)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "mark extern definition to always return tagged values"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ToImpure"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(104, 151, 203, 144, 27, 18, 236, 68)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(65, 46, 141, 239, 133, 91, 141, 199)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(228, 234, 69, 211, 145, 232, 229, 254)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(78, 187, 249, 147, 190, 91, 90, 40)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(183, 4, 28, 224, 230, 52, 114, 252)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "taggedReturnAttr"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(243, 95, 219, 231, 93, 109, 209, 250)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 149, .m_capacity = 149, .m_length = 148, .m_data = "Marks an extern definition to be guaranteed to always return tagged values.\nThis information is used to optimize reference counting in the compiler."};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(21) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(27) << 1) | 1)),((lean_object*)(((size_t)(93) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__1_value),((lean_object*)(((size_t)(93) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(26) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(26) << 1) | 1)),((lean_object*)(((size_t)(35) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__4_value),((lean_object*)(((size_t)(35) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__2_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__3_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__4_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__5_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__6_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__7_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__8_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_liftIOCore___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__9_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__10_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__11_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__12_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__12_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__11_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__13_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__13_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__10_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__14 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__14_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__14_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__9_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__15 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__15_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__15_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__8_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__16 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__16_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__16_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__7_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__17 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__17_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_get___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__17_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__18 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__18_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_spill"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 149, 131, 37, 1, 72, 252, 34)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "obj"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(240, 235, 44, 74, 242, 121, 239, 90)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__3_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lcErased"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 218, 234, 194, 194, 57, 75, 5)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__2;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__3;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__4_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__5_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lcVoid"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__7_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__7_value),LEAN_SCALAR_PTR_LITERAL(68, 180, 59, 167, 252, 217, 37, 174)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__8_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__9;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__10;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__11;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tagged"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__3_value),LEAN_SCALAR_PTR_LITERAL(167, 57, 252, 162, 142, 133, 51, 193)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Compiler.LCNF.ToImpure"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 77, .m_capacity = 77, .m_length = 76, .m_data = "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.resultTypeForArity"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid arity"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_lowerResultType(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_lowerResultType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0;
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1;
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "projection of non-structure type"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.lowerLet"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "overap"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "reference to unbound name"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "ToImpure: unexpected use of noncomputable declaration `"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__5_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "`; please report this issue"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__7_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__7_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9;
static const lean_array_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "code generator does not support recursor `"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__10_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__10_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__11_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "` yet, consider using 'match ... with' and/or structural recursion"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__12_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__12_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__13_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 38, .m_data = "all local functions should be λ-lifted"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.Code.toImpure"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2;
static const lean_array_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "assertion violation: c.alts.size == 1\n      "};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__6_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "assertion violation: ctorName == info.ctorName\n      "};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__8_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "assertion violation: info.fieldIdx < ps.size\n      "};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__10_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__12_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "mismatched fields and params"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.Alt.toImpure.loop"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Error while compiling function '"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "': @[tagged_return] is only valid for extern declarations"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "@[tagged_return] on function '"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__6_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "' with scalar return type "};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__8_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpure___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toImpure___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_toImpure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_toImpure___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_toImpure___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_toImpure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toImpure"};
static const lean_object* l_Lean_Compiler_LCNF_toImpure___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_toImpure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(136, 181, 13, 187, 73, 36, 105, 247)}};
static const lean_object* l_Lean_Compiler_LCNF_toImpure___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_toImpure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 2, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_toImpure___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_toImpure = (const lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_toImpure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(198, 36, 7, 136, 133, 159, 176, 55)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(134, 198, 164, 214, 24, 238, 231, 213)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(55, 168, 178, 247, 202, 119, 73, 243)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(202, 77, 105, 21, 218, 121, 239, 197)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 184, 169, 248, 178, 143, 79, 195)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(209, 14, 162, 97, 10, 113, 167, 163)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(88, 160, 236, 105, 16, 144, 54, 23)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)(((size_t)(6355896) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(233, 87, 80, 162, 250, 65, 116, 159)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(186, 254, 170, 235, 80, 165, 179, 171)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(134, 19, 111, 73, 147, 106, 206, 64)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(135, 181, 11, 188, 89, 247, 207, 91)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_box(0);
v_tag_6_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed(lean_object* v_x_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_(v_x_7_, v___y_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
lean_dec(v_x_7_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; uint8_t v___x_58_; lean_object* v___x_59_; uint8_t v___x_60_; 
v___f_54_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_));
v___x_55_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_));
v___x_56_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_));
v___x_57_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_));
v___x_58_ = 0;
v___x_59_ = lean_box(2);
v___x_60_ = 0;
return l_Lean_registerTagAttribute(v___x_55_, v___x_56_, v___f_54_, v___x_57_, v___x_58_, v___x_59_, v___x_60_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed(lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_();
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1(){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_));
v___x_68_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_67_, v___x_68_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___boxed(lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1();
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
return v_res_72_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3(){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2_));
v___x_100_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_99_, v___x_100_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___boxed(lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3();
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0(lean_object* v_____do__lift_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v_subst_112_; uint8_t v_tag_113_; 
v_subst_112_ = lean_ctor_get(v_____do__lift_105_, 0);
v_tag_113_ = 0;
lean_inc_ref(v_subst_112_);
struct lean_results_1 _res = {v_subst_112_, v_tag_113_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0___boxed(lean_object* v_____do__lift_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v_res_121_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0(v_____do__lift_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
v_res_121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_121_, 0, _res.v0);
}
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v___y_115_);
lean_dec_ref(v_____do__lift_114_);
return v_res_121_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__0(void){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_instMonadEIO___redArg();
return v___x_122_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_123_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__0, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__0);
v___x_124_ = l_StateRefT_x27_instMonad___redArg(v___x_123_);
return v___x_124_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue(void){
_start:
{
lean_object* v___x_153_; lean_object* v_toApplicative_154_; lean_object* v_toFunctor_155_; lean_object* v_toSeq_156_; lean_object* v_toSeqLeft_157_; lean_object* v_toSeqRight_158_; lean_object* v___f_159_; lean_object* v___f_160_; lean_object* v___f_161_; lean_object* v___f_162_; lean_object* v___x_163_; lean_object* v___f_164_; lean_object* v___f_165_; lean_object* v___f_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v_toApplicative_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_200_; 
v___x_153_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1);
v_toApplicative_154_ = lean_ctor_get(v___x_153_, 0);
v_toFunctor_155_ = lean_ctor_get(v_toApplicative_154_, 0);
v_toSeq_156_ = lean_ctor_get(v_toApplicative_154_, 2);
v_toSeqLeft_157_ = lean_ctor_get(v_toApplicative_154_, 3);
v_toSeqRight_158_ = lean_ctor_get(v_toApplicative_154_, 4);
v___f_159_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__2));
v___f_160_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__3));
lean_inc_ref_n(v_toFunctor_155_, 2);
v___f_161_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_161_, 0, v_toFunctor_155_);
v___f_162_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_162_, 0, v_toFunctor_155_);
v___x_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_163_, 0, v___f_161_);
lean_ctor_set(v___x_163_, 1, v___f_162_);
lean_inc(v_toSeqRight_158_);
v___f_164_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_164_, 0, v_toSeqRight_158_);
lean_inc(v_toSeqLeft_157_);
v___f_165_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_165_, 0, v_toSeqLeft_157_);
lean_inc(v_toSeq_156_);
v___f_166_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_166_, 0, v_toSeq_156_);
v___x_167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_167_, 0, v___x_163_);
lean_ctor_set(v___x_167_, 1, v___f_159_);
lean_ctor_set(v___x_167_, 2, v___f_166_);
lean_ctor_set(v___x_167_, 3, v___f_165_);
lean_ctor_set(v___x_167_, 4, v___f_164_);
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v___f_160_);
v___x_169_ = l_StateRefT_x27_instMonad___redArg(v___x_168_);
v_toApplicative_170_ = lean_ctor_get(v___x_169_, 0);
v_isSharedCheck_200_ = !lean_is_exclusive(v___x_169_);
if (v_isSharedCheck_200_ == 0)
{
lean_object* v_unused_201_; 
v_unused_201_ = lean_ctor_get(v___x_169_, 1);
lean_dec(v_unused_201_);
v___x_172_ = v___x_169_;
v_isShared_173_ = v_isSharedCheck_200_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_toApplicative_170_);
lean_dec(v___x_169_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_200_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v_toFunctor_174_; lean_object* v_toSeq_175_; lean_object* v_toSeqLeft_176_; lean_object* v_toSeqRight_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_198_; 
v_toFunctor_174_ = lean_ctor_get(v_toApplicative_170_, 0);
v_toSeq_175_ = lean_ctor_get(v_toApplicative_170_, 2);
v_toSeqLeft_176_ = lean_ctor_get(v_toApplicative_170_, 3);
v_toSeqRight_177_ = lean_ctor_get(v_toApplicative_170_, 4);
v_isSharedCheck_198_ = !lean_is_exclusive(v_toApplicative_170_);
if (v_isSharedCheck_198_ == 0)
{
lean_object* v_unused_199_; 
v_unused_199_ = lean_ctor_get(v_toApplicative_170_, 1);
lean_dec(v_unused_199_);
v___x_179_ = v_toApplicative_170_;
v_isShared_180_ = v_isSharedCheck_198_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_toSeqRight_177_);
lean_inc(v_toSeqLeft_176_);
lean_inc(v_toSeq_175_);
lean_inc(v_toFunctor_174_);
lean_dec(v_toApplicative_170_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_198_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___f_181_; lean_object* v___f_182_; lean_object* v___f_183_; lean_object* v___f_184_; lean_object* v___f_185_; lean_object* v___x_186_; lean_object* v___f_187_; lean_object* v___f_188_; lean_object* v___f_189_; lean_object* v___x_191_; 
v___f_181_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__4));
v___f_182_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__5));
v___f_183_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__6));
lean_inc_ref(v_toFunctor_174_);
v___f_184_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_184_, 0, v_toFunctor_174_);
v___f_185_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_185_, 0, v_toFunctor_174_);
v___x_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_186_, 0, v___f_184_);
lean_ctor_set(v___x_186_, 1, v___f_185_);
v___f_187_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_187_, 0, v_toSeqRight_177_);
v___f_188_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_188_, 0, v_toSeqLeft_176_);
v___f_189_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_189_, 0, v_toSeq_175_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 4, v___f_187_);
lean_ctor_set(v___x_179_, 3, v___f_188_);
lean_ctor_set(v___x_179_, 2, v___f_189_);
lean_ctor_set(v___x_179_, 1, v___f_182_);
lean_ctor_set(v___x_179_, 0, v___x_186_);
v___x_191_ = v___x_179_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v___f_182_);
lean_ctor_set(v_reuseFailAlloc_197_, 2, v___f_189_);
lean_ctor_set(v_reuseFailAlloc_197_, 3, v___f_188_);
lean_ctor_set(v_reuseFailAlloc_197_, 4, v___f_187_);
v___x_191_ = v_reuseFailAlloc_197_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_193_; 
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 1, v___f_183_);
lean_ctor_set(v___x_172_, 0, v___x_191_);
v___x_193_ = v___x_172_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v___f_183_);
v___x_193_ = v_reuseFailAlloc_196_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_194_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__18));
v___x_195_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_195_, 0, lean_box(0));
lean_closure_set(v___x_195_, 1, lean_box(0));
lean_closure_set(v___x_195_, 2, v___x_193_);
lean_closure_set(v___x_195_, 3, lean_box(0));
lean_closure_set(v___x_195_, 4, lean_box(0));
lean_closure_set(v___x_195_, 5, v___x_194_);
lean_closure_set(v___x_195_, 6, v___f_181_);
return v___x_195_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___lam__0(lean_object* v_f_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v___x_209_; lean_object* v_subst_210_; lean_object* v_jpParamMask_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_222_; 
v___x_209_ = lean_st_ref_take(v___y_203_);
v_subst_210_ = lean_ctor_get(v___x_209_, 0);
v_jpParamMask_211_ = lean_ctor_get(v___x_209_, 1);
v_isSharedCheck_222_ = !lean_is_exclusive(v___x_209_);
if (v_isSharedCheck_222_ == 0)
{
v___x_213_ = v___x_209_;
v_isShared_214_ = v_isSharedCheck_222_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_jpParamMask_211_);
lean_inc(v_subst_210_);
lean_dec(v___x_209_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_222_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_218_; 
v___x_215_ = lean_box(0);
v___x_216_ = lean_apply_1(v_f_202_, v_subst_210_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 0, v___x_216_);
v___x_218_ = v___x_213_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_jpParamMask_211_);
v___x_218_ = v_reuseFailAlloc_221_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_219_; uint8_t v_tag_220_; 
v___x_219_ = lean_st_ref_put(v___y_203_, v___x_218_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_220_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___lam__0___boxed(lean_object* v_f_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstStateToImpureMPure___lam__0(v_f_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2___redArg(lean_object* v_a_233_, lean_object* v_b_234_, lean_object* v_x_235_){
_start:
{
if (!lean_is_scalar(v_x_235_))
{
lean_object* v_key_236_; lean_object* v_value_237_; lean_object* v_tail_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_250_; 
v_key_236_ = lean_ctor_get(v_x_235_, 0);
v_value_237_ = lean_ctor_get(v_x_235_, 1);
v_tail_238_ = lean_ctor_get(v_x_235_, 2);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_235_);
if (v_isSharedCheck_250_ == 0)
{
v___x_240_ = v_x_235_;
v_isShared_241_ = v_isSharedCheck_250_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_tail_238_);
lean_inc(v_value_237_);
lean_inc(v_key_236_);
lean_dec(v_x_235_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_250_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
uint8_t v___x_242_; 
v___x_242_ = l_Lean_instBEqFVarId_beq(v_key_236_, v_a_233_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2___redArg(v_a_233_, v_b_234_, v_tail_238_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 2, v___x_243_);
v___x_245_ = v___x_240_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_key_236_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_value_237_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
else
{
lean_object* v___x_248_; 
lean_dec(v_value_237_);
lean_dec(v_key_236_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 1, v_b_234_);
lean_ctor_set(v___x_240_, 0, v_a_233_);
v___x_248_ = v___x_240_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_a_233_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_b_234_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v_tail_238_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
}
}
else
{
lean_dec(v_b_234_);
lean_dec(v_a_233_);
return v_x_235_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
if (!lean_is_scalar(v_x_252_))
{
lean_object* v_key_253_; lean_object* v_value_254_; lean_object* v_tail_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_278_; 
v_key_253_ = lean_ctor_get(v_x_252_, 0);
v_value_254_ = lean_ctor_get(v_x_252_, 1);
v_tail_255_ = lean_ctor_get(v_x_252_, 2);
v_isSharedCheck_278_ = !lean_is_exclusive(v_x_252_);
if (v_isSharedCheck_278_ == 0)
{
v___x_257_ = v_x_252_;
v_isShared_258_ = v_isSharedCheck_278_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_tail_255_);
lean_inc(v_value_254_);
lean_inc(v_key_253_);
lean_dec(v_x_252_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_278_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint64_t v___x_262_; uint64_t v_fold_263_; uint64_t v___x_264_; uint64_t v___x_265_; uint64_t v___x_266_; size_t v___x_267_; size_t v___x_268_; size_t v___x_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_274_; 
v___x_259_ = lean_array_get_size(v_x_251_);
v___x_260_ = l_Lean_instHashableFVarId_hash(v_key_253_);
v___x_261_ = 32ULL;
v___x_262_ = lean_uint64_shift_right(v___x_260_, v___x_261_);
v_fold_263_ = lean_uint64_xor(v___x_260_, v___x_262_);
v___x_264_ = 16ULL;
v___x_265_ = lean_uint64_shift_right(v_fold_263_, v___x_264_);
v___x_266_ = lean_uint64_xor(v_fold_263_, v___x_265_);
v___x_267_ = lean_uint64_to_usize(v___x_266_);
v___x_268_ = lean_usize_of_nat(v___x_259_);
v___x_269_ = ((size_t)1ULL);
v___x_270_ = lean_usize_sub(v___x_268_, v___x_269_);
v___x_271_ = lean_usize_land(v___x_267_, v___x_270_);
v___x_272_ = lean_array_uget_borrowed(v_x_251_, v___x_271_);
lean_inc(v___x_272_);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 2, v___x_272_);
v___x_274_ = v___x_257_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_key_253_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_value_254_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v___x_272_);
v___x_274_ = v_reuseFailAlloc_277_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_275_; 
v___x_275_ = lean_array_uset(v_x_251_, v___x_271_, v___x_274_);
v_x_251_ = v___x_275_;
v_x_252_ = v_tail_255_;
goto _start;
}
}
}
else
{
return v_x_251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2___redArg(lean_object* v_i_279_, lean_object* v_source_280_, lean_object* v_target_281_){
_start:
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = lean_array_get_size(v_source_280_);
v___x_283_ = lean_nat_dec_lt(v_i_279_, v___x_282_);
if (v___x_283_ == 0)
{
lean_dec_ref(v_source_280_);
lean_dec(v_i_279_);
return v_target_281_;
}
else
{
lean_object* v_xs_284_; lean_object* v_es_285_; lean_object* v___x_286_; lean_object* v_source_287_; lean_object* v_target_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v_xs_284_ = lean_ensure_exclusive_array(v_source_280_);
v_es_285_ = lean_array_fget_borrowed(v_xs_284_, v_i_279_);
v___x_286_ = lean_box(0);
v_source_287_ = lean_array_fset_exclusive_no_dec(v_xs_284_, v_i_279_, v___x_286_);
v_target_288_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2_spec__3___redArg(v_target_281_, v_es_285_);
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = lean_nat_add(v_i_279_, v___x_289_);
lean_dec(v_i_279_);
v_i_279_ = v___x_290_;
v_source_280_ = v_source_287_;
v_target_281_ = v_target_288_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1___redArg(lean_object* v_data_292_){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v_nbuckets_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_293_ = lean_array_get_size(v_data_292_);
v___x_294_ = lean_unsigned_to_nat(2u);
v_nbuckets_295_ = lean_nat_mul(v___x_293_, v___x_294_);
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_box(0);
v___x_298_ = lean_mk_array(v_nbuckets_295_, v___x_297_);
v___x_299_ = lean_array_propagate_mark(v_data_292_, v___x_298_);
v___x_300_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2___redArg(v___x_296_, v_data_292_, v___x_299_);
return v___x_300_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg(lean_object* v_a_301_, lean_object* v_x_302_){
_start:
{
if (!lean_is_scalar(v_x_302_))
{
lean_object* v_key_304_; lean_object* v_tail_305_; uint8_t v___x_306_; 
v_key_304_ = lean_ctor_get(v_x_302_, 0);
v_tail_305_ = lean_ctor_get(v_x_302_, 2);
v___x_306_ = l_Lean_instBEqFVarId_beq(v_key_304_, v_a_301_);
if (v___x_306_ == 0)
{
v_x_302_ = v_tail_305_;
goto _start;
}
else
{
return v___x_306_;
}
}
else
{
uint8_t v___x_303_; 
v___x_303_ = 0;
return v___x_303_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg___boxed(lean_object* v_a_308_, lean_object* v_x_309_){
_start:
{
uint8_t v_res_310_; lean_object* v_r_311_; 
v_res_310_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg(v_a_308_, v_x_309_);
lean_dec(v_x_309_);
lean_dec(v_a_308_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(lean_object* v_m_312_, lean_object* v_a_313_, lean_object* v_b_314_){
_start:
{
lean_object* v_size_315_; lean_object* v_buckets_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_359_; 
v_size_315_ = lean_ctor_get(v_m_312_, 0);
v_buckets_316_ = lean_ctor_get(v_m_312_, 1);
v_isSharedCheck_359_ = !lean_is_exclusive(v_m_312_);
if (v_isSharedCheck_359_ == 0)
{
v___x_318_ = v_m_312_;
v_isShared_319_ = v_isSharedCheck_359_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_buckets_316_);
lean_inc(v_size_315_);
lean_dec(v_m_312_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_359_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; uint64_t v_fold_324_; uint64_t v___x_325_; uint64_t v___x_326_; uint64_t v___x_327_; size_t v___x_328_; size_t v___x_329_; size_t v___x_330_; size_t v___x_331_; size_t v___x_332_; lean_object* v_bkt_333_; uint8_t v___x_334_; 
v___x_320_ = lean_array_get_size(v_buckets_316_);
v___x_321_ = l_Lean_instHashableFVarId_hash(v_a_313_);
v___x_322_ = 32ULL;
v___x_323_ = lean_uint64_shift_right(v___x_321_, v___x_322_);
v_fold_324_ = lean_uint64_xor(v___x_321_, v___x_323_);
v___x_325_ = 16ULL;
v___x_326_ = lean_uint64_shift_right(v_fold_324_, v___x_325_);
v___x_327_ = lean_uint64_xor(v_fold_324_, v___x_326_);
v___x_328_ = lean_uint64_to_usize(v___x_327_);
v___x_329_ = lean_usize_of_nat(v___x_320_);
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_sub(v___x_329_, v___x_330_);
v___x_332_ = lean_usize_land(v___x_328_, v___x_331_);
v_bkt_333_ = lean_array_uget_borrowed(v_buckets_316_, v___x_332_);
v___x_334_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg(v_a_313_, v_bkt_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v_size_x27_336_; lean_object* v___x_337_; lean_object* v_buckets_x27_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_335_ = lean_unsigned_to_nat(1u);
v_size_x27_336_ = lean_nat_add(v_size_315_, v___x_335_);
lean_dec(v_size_315_);
lean_inc(v_bkt_333_);
v___x_337_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_337_, 0, v_a_313_);
lean_ctor_set(v___x_337_, 1, v_b_314_);
lean_ctor_set(v___x_337_, 2, v_bkt_333_);
v_buckets_x27_338_ = lean_array_uset(v_buckets_316_, v___x_332_, v___x_337_);
v___x_339_ = lean_unsigned_to_nat(4u);
v___x_340_ = lean_nat_mul(v_size_x27_336_, v___x_339_);
v___x_341_ = lean_unsigned_to_nat(3u);
v___x_342_ = lean_nat_div(v___x_340_, v___x_341_);
lean_dec(v___x_340_);
v___x_343_ = lean_array_get_size(v_buckets_x27_338_);
v___x_344_ = lean_nat_dec_le(v___x_342_, v___x_343_);
lean_dec(v___x_342_);
if (v___x_344_ == 0)
{
lean_object* v_val_345_; lean_object* v___x_347_; 
v_val_345_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1___redArg(v_buckets_x27_338_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_val_345_);
lean_ctor_set(v___x_318_, 0, v_size_x27_336_);
v___x_347_ = v___x_318_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_size_x27_336_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_val_345_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
else
{
lean_object* v___x_350_; 
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_buckets_x27_338_);
lean_ctor_set(v___x_318_, 0, v_size_x27_336_);
v___x_350_ = v___x_318_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v_size_x27_336_);
lean_ctor_set(v_reuseFailAlloc_351_, 1, v_buckets_x27_338_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
return v___x_350_;
}
}
}
else
{
lean_object* v___x_352_; lean_object* v_buckets_x27_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_357_; 
lean_inc(v_bkt_333_);
v___x_352_ = lean_box(0);
v_buckets_x27_353_ = lean_array_uset(v_buckets_316_, v___x_332_, v___x_352_);
v___x_354_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2___redArg(v_a_313_, v_b_314_, v_bkt_333_);
v___x_355_ = lean_array_uset(v_buckets_x27_353_, v___x_332_, v___x_354_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v___x_355_);
v___x_357_ = v___x_318_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_size_315_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg(lean_object* v_p_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_fvarId_366_; lean_object* v_binderName_367_; lean_object* v_type_368_; uint8_t v_borrow_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_411_; 
v_fvarId_366_ = lean_ctor_get(v_p_360_, 0);
v_binderName_367_ = lean_ctor_get(v_p_360_, 1);
v_type_368_ = lean_ctor_get(v_p_360_, 2);
v_borrow_369_ = lean_ctor_get_uint8(v_p_360_, sizeof(void*)*3);
v_isSharedCheck_411_ = !lean_is_exclusive(v_p_360_);
if (v_isSharedCheck_411_ == 0)
{
v___x_371_ = v_p_360_;
v_isShared_372_ = v_isSharedCheck_411_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_type_368_);
lean_inc(v_binderName_367_);
lean_inc(v_fvarId_366_);
lean_dec(v_p_360_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_411_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___y_373_; uint8_t v___y_374_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_368_, v_a_363_, v_a_364_);
v___y_373_ = _res.v0;
v___y_374_ = _res.v1;
}
if (v___y_374_ == 0)
{
lean_object* v___y_376_; uint8_t v___x_408_; 
v___x_408_ = l_Lean_Expr_isVoid(v___y_373_);
if (v___x_408_ == 0)
{
uint8_t v___x_409_; 
v___x_409_ = l_Lean_Expr_isErased(v___y_373_);
if (v___x_409_ == 0)
{
v___y_376_ = v_a_362_;
goto v___jp_375_;
}
else
{
goto v___jp_394_;
}
}
else
{
goto v___jp_394_;
}
v___jp_375_:
{
uint8_t v___x_377_; lean_object* v___x_379_; 
v___x_377_ = 1;
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 2, v___y_373_);
v___x_379_ = v___x_371_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_fvarId_366_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_binderName_367_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v___y_373_);
lean_ctor_set_uint8(v_reuseFailAlloc_393_, sizeof(void*)*3, v_borrow_369_);
v___x_379_ = v_reuseFailAlloc_393_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_380_; lean_object* v_lctx_381_; lean_object* v_nextIdx_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_392_; 
v___x_380_ = lean_st_ref_take(v___y_376_);
v_lctx_381_ = lean_ctor_get(v___x_380_, 0);
v_nextIdx_382_ = lean_ctor_get(v___x_380_, 1);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_380_);
if (v_isSharedCheck_392_ == 0)
{
v___x_384_ = v___x_380_;
v_isShared_385_ = v_isSharedCheck_392_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_nextIdx_382_);
lean_inc(v_lctx_381_);
lean_dec(v___x_380_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_392_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_386_; lean_object* v___x_388_; 
lean_inc_ref(v___x_379_);
v___x_386_ = l_Lean_Compiler_LCNF_LCtx_addParam(v___x_377_, v_lctx_381_, v___x_379_);
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 0, v___x_386_);
v___x_388_ = v___x_384_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_nextIdx_382_);
v___x_388_ = v_reuseFailAlloc_391_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_389_; uint8_t v_tag_390_; 
v___x_389_ = lean_st_ref_put(v___y_376_, v___x_388_);
v_tag_390_ = 0;
struct lean_results_1 _res = {v___x_379_, v_tag_390_};
return _res;
}
}
}
}
v___jp_394_:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v_subst_397_; lean_object* v_jpParamMask_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_407_; 
v___x_395_ = lean_box(0);
v___x_396_ = lean_st_ref_take(v_a_361_);
v_subst_397_ = lean_ctor_get(v___x_396_, 0);
v_jpParamMask_398_ = lean_ctor_get(v___x_396_, 1);
v_isSharedCheck_407_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_407_ == 0)
{
v___x_400_ = v___x_396_;
v_isShared_401_ = v_isSharedCheck_407_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_jpParamMask_398_);
lean_inc(v_subst_397_);
lean_dec(v___x_396_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_407_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_402_; lean_object* v___x_404_; 
lean_inc(v_fvarId_366_);
v___x_402_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_397_, v_fvarId_366_, v___x_395_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 0, v___x_402_);
v___x_404_ = v___x_400_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_jpParamMask_398_);
v___x_404_ = v_reuseFailAlloc_406_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_405_; 
v___x_405_ = lean_st_ref_put(v_a_361_, v___x_404_);
v___y_376_ = v_a_362_;
goto v___jp_375_;
}
}
}
}
else
{
uint8_t v_tag_410_; 
lean_del_object(v___x_371_);
lean_dec(v_binderName_367_);
lean_dec(v_fvarId_366_);
v_tag_410_ = 1;
struct lean_results_1 _res = {v___y_373_, v_tag_410_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg___boxed(lean_object* v_p_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg(v_p_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v_a_416_);
lean_dec_ref(v_a_415_);
lean_dec(v_a_414_);
lean_dec(v_a_413_);
return v_res_418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure(lean_object* v_p_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg(v_p_419_, v_a_420_, v_a_422_, v_a_423_, v_a_424_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___boxed(lean_object* v_p_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure(v_p_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0(lean_object* v_00_u03b2_436_, lean_object* v_m_437_, lean_object* v_a_438_, lean_object* v_b_439_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_m_437_, v_a_438_, v_b_439_);
return v___x_440_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0(lean_object* v_00_u03b2_441_, lean_object* v_a_442_, lean_object* v_x_443_){
_start:
{
uint8_t v___x_444_; 
v___x_444_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___redArg(v_a_442_, v_x_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0___boxed(lean_object* v_00_u03b2_445_, lean_object* v_a_446_, lean_object* v_x_447_){
_start:
{
uint8_t v_res_448_; lean_object* v_r_449_; 
v_res_448_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__0(v_00_u03b2_445_, v_a_446_, v_x_447_);
lean_dec(v_x_447_);
lean_dec(v_a_446_);
v_r_449_ = lean_box(v_res_448_);
return v_r_449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1(lean_object* v_00_u03b2_450_, lean_object* v_data_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1___redArg(v_data_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2(lean_object* v_00_u03b2_453_, lean_object* v_a_454_, lean_object* v_b_455_, lean_object* v_x_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__2___redArg(v_a_454_, v_b_455_, v_x_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_458_, lean_object* v_i_459_, lean_object* v_source_460_, lean_object* v_target_461_){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2___redArg(v_i_459_, v_source_460_, v_target_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_463_, lean_object* v_x_464_, lean_object* v_x_465_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0_spec__1_spec__2_spec__3___redArg(v_x_464_, v_x_465_);
return v___x_466_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_473_ = lean_box(0);
v___x_474_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__3));
v___x_475_ = l_Lean_Expr_const___override(v___x_474_, v___x_473_);
return v___x_475_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg(lean_object* v_upperBound_476_, lean_object* v_a_477_, lean_object* v_b_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
uint8_t v___x_484_; 
v___x_484_ = lean_nat_dec_lt(v_a_477_, v_upperBound_476_);
if (v___x_484_ == 0)
{
uint8_t v_tag_485_; 
lean_dec(v_a_477_);
v_tag_485_ = 0;
struct lean_results_1 _res = {v_b_478_, v_tag_485_};
return _res;
}
else
{
lean_object* v_fst_486_; lean_object* v_snd_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_511_; 
v_fst_486_ = lean_ctor_get(v_b_478_, 0);
v_snd_487_ = lean_ctor_get(v_b_478_, 1);
v_isSharedCheck_511_ = !lean_is_exclusive(v_b_478_);
if (v_isSharedCheck_511_ == 0)
{
v___x_489_ = v_b_478_;
v_isShared_490_ = v_isSharedCheck_511_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_snd_487_);
lean_inc(v_fst_486_);
lean_dec(v_b_478_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_511_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v___x_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v___x_491_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_491_, v___y_480_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
uint8_t v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v___x_494_ = 1;
v___x_495_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_496_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_497_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
lean_ctor_set(v___x_497_, 1, v_snd_487_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_494_, v___y_492_, v___x_495_, v___x_497_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v_fvarId_500_; lean_object* v___x_501_; lean_object* v___x_503_; 
v_fvarId_500_ = lean_ctor_get(v___y_498_, 0);
lean_inc(v_fvarId_500_);
v___x_501_ = lean_array_push(v_fst_486_, v___y_498_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 1, v_fvarId_500_);
lean_ctor_set(v___x_489_, 0, v___x_501_);
v___x_503_ = v___x_489_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v___x_501_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_fvarId_500_);
v___x_503_ = v_reuseFailAlloc_508_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = lean_unsigned_to_nat(1u);
v___x_505_ = lean_nat_add(v_a_477_, v___x_504_);
lean_dec(v_a_477_);
v_a_477_ = v___x_505_;
v_b_478_ = v___x_503_;
goto _start;
}
}
else
{
uint8_t v_tag_509_; 
lean_del_object(v___x_489_);
lean_dec(v_fst_486_);
lean_dec(v_a_477_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_509_};
return _res;
}
}
else
{
uint8_t v_tag_510_; 
lean_del_object(v___x_489_);
lean_dec(v_snd_487_);
lean_dec(v_fst_486_);
lean_dec(v_a_477_);
v_tag_510_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_510_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___boxed(lean_object* v_upperBound_512_, lean_object* v_a_513_, lean_object* v_b_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg(v_upperBound_512_, v_a_513_, v_b_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec(v_upperBound_512_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(lean_object* v_base_523_, lean_object* v_depth_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v___x_530_; lean_object* v_decls_531_; lean_object* v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v___x_530_ = lean_unsigned_to_nat(0u);
v_decls_531_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___closed__0));
v___x_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_532_, 0, v_decls_531_);
lean_ctor_set(v___x_532_, 1, v_base_523_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg(v_depth_524_, v___x_530_, v___x_532_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
lean_object* v_fst_535_; uint8_t v_tag_536_; 
v_fst_535_ = lean_ctor_get(v___y_533_, 0);
lean_inc(v_fst_535_);
lean_dec(v___y_533_);
v_tag_536_ = 0;
struct lean_results_1 _res = {v_fst_535_, v_tag_536_};
return _res;
}
else
{
uint8_t v_tag_537_; 
v_tag_537_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_537_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___boxed(lean_object* v_base_538_, lean_object* v_depth_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_res_545_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(v_base_538_, v_depth_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec(v_a_543_);
lean_dec_ref(v_a_542_);
lean_dec(v_a_541_);
lean_dec_ref(v_a_540_);
lean_dec(v_depth_539_);
return v_res_545_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0(lean_object* v_upperBound_546_, lean_object* v_inst_547_, lean_object* v_R_548_, lean_object* v_a_549_, lean_object* v_b_550_, lean_object* v_c_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg(v_upperBound_546_, v_a_549_, v_b_550_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___boxed(lean_object* v_upperBound_559_, lean_object* v_inst_560_, lean_object* v_R_561_, lean_object* v_a_562_, lean_object* v_b_563_, lean_object* v_c_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
lean_object* v_res_570_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0(v_upperBound_559_, v_inst_560_, v_R_561_, v_a_562_, v_b_563_, v_c_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_);
v_res_570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_570_, 0, _res.v0);
}
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec_ref(v___y_565_);
lean_dec(v_upperBound_559_);
return v_res_570_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg(lean_object* v_ctorName_571_, lean_object* v_as_x27_572_, lean_object* v_b_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
if (!lean_is_scalar(v_as_x27_572_))
{
lean_object* v_head_580_; lean_object* v_tail_581_; lean_object* v_fst_582_; lean_object* v_snd_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_616_; 
v_head_580_ = lean_ctor_get(v_as_x27_572_, 0);
v_tail_581_ = lean_ctor_get(v_as_x27_572_, 1);
v_fst_582_ = lean_ctor_get(v_b_573_, 0);
v_snd_583_ = lean_ctor_get(v_b_573_, 1);
v_isSharedCheck_616_ = !lean_is_exclusive(v_b_573_);
if (v_isSharedCheck_616_ == 0)
{
v___x_585_ = v_b_573_;
v_isShared_586_ = v_isSharedCheck_616_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_snd_583_);
lean_inc(v_fst_582_);
lean_dec(v_b_573_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_616_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___y_594_; uint8_t v___y_595_; 
v___x_587_ = lean_unsigned_to_nat(1u);
v___x_588_ = lean_nat_add(v_head_580_, v___x_587_);
v___x_589_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_590_ = lean_nat_mul(v___x_588_, v___x_589_);
lean_dec(v___x_588_);
v___x_591_ = lean_array_get_size(v_snd_583_);
lean_inc(v___x_590_);
v___x_592_ = l_Array_extract___redArg(v_snd_583_, v___x_590_, v___x_591_);
v___x_593_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_593_, v___y_575_);
v___y_594_ = _res.v0;
v___y_595_ = _res.v1;
}
if (v___y_595_ == 0)
{
uint8_t v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___y_601_; uint8_t v___y_602_; 
v___x_596_ = 1;
v___x_597_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_598_ = lean_array_get_size(v___x_592_);
lean_inc(v_ctorName_571_);
v___x_599_ = l_Lean_Compiler_LCNF_spillCtorInfo(v_ctorName_571_, v___x_598_);
v___x_600_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v___x_592_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_596_, v___y_594_, v___x_597_, v___x_600_, v___y_574_, v___y_575_, v___y_576_, v___y_577_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
lean_object* v_fvarId_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_610_; 
v_fvarId_603_ = lean_ctor_get(v___y_601_, 0);
lean_inc(v_fvarId_603_);
v___x_604_ = lean_array_push(v_fst_582_, v___y_601_);
v___x_605_ = lean_unsigned_to_nat(0u);
v___x_606_ = l_Array_extract___redArg(v_snd_583_, v___x_605_, v___x_590_);
lean_dec(v_snd_583_);
v___x_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_607_, 0, v_fvarId_603_);
v___x_608_ = lean_array_push(v___x_606_, v___x_607_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 1, v___x_608_);
lean_ctor_set(v___x_585_, 0, v___x_604_);
v___x_610_ = v___x_585_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_604_);
lean_ctor_set(v_reuseFailAlloc_613_, 1, v___x_608_);
v___x_610_ = v_reuseFailAlloc_613_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
v_as_x27_572_ = v_tail_581_;
v_b_573_ = v___x_610_;
goto _start;
}
}
else
{
uint8_t v_tag_614_; 
lean_dec(v___x_590_);
lean_del_object(v___x_585_);
lean_dec(v_snd_583_);
lean_dec(v_fst_582_);
lean_dec(v_ctorName_571_);
v_tag_614_ = 1;
struct lean_results_1 _res = {v___y_601_, v_tag_614_};
return _res;
}
}
else
{
uint8_t v_tag_615_; 
lean_dec_ref(v___x_592_);
lean_dec(v___x_590_);
lean_del_object(v___x_585_);
lean_dec(v_snd_583_);
lean_dec(v_fst_582_);
lean_dec(v_ctorName_571_);
v_tag_615_ = 1;
struct lean_results_1 _res = {v___y_594_, v_tag_615_};
return _res;
}
}
}
else
{
uint8_t v_tag_579_; 
lean_dec(v_ctorName_571_);
v_tag_579_ = 0;
struct lean_results_1 _res = {v_b_573_, v_tag_579_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg___boxed(lean_object* v_ctorName_617_, lean_object* v_as_x27_618_, lean_object* v_b_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg(v_ctorName_617_, v_as_x27_618_, v_b_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v___y_623_);
lean_dec_ref(v___y_622_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v_as_x27_618_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs(lean_object* v_ctorName_626_, lean_object* v_objArgs_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
lean_object* v_decls_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
v_decls_633_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs___closed__0));
v___x_634_ = lean_array_get_size(v_objArgs_627_);
v___x_635_ = l_Lean_Compiler_LCNF_numSpillObjs(v___x_634_);
v___x_636_ = l_List_range(v___x_635_);
v___x_637_ = l_List_reverse___redArg(v___x_636_);
v___x_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_638_, 0, v_decls_633_);
lean_ctor_set(v___x_638_, 1, v_objArgs_627_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg(v_ctorName_626_, v___x_637_, v___x_638_, v_a_628_, v_a_629_, v_a_630_, v_a_631_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
lean_dec(v___x_637_);
if (v___y_640_ == 0)
{
lean_object* v_fst_641_; lean_object* v_snd_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_650_; 
v_fst_641_ = lean_ctor_get(v___y_639_, 0);
v_snd_642_ = lean_ctor_get(v___y_639_, 1);
v_isSharedCheck_650_ = !lean_is_exclusive(v___y_639_);
if (v_isSharedCheck_650_ == 0)
{
v___x_644_ = v___y_639_;
v_isShared_645_ = v_isSharedCheck_650_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_snd_642_);
lean_inc(v_fst_641_);
lean_dec(v___y_639_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_650_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_647_; 
if (v_isShared_645_ == 0)
{
v___x_647_ = v___x_644_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_fst_641_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_snd_642_);
v___x_647_ = v_reuseFailAlloc_649_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
uint8_t v_tag_648_; 
v_tag_648_ = 0;
struct lean_results_1 _res = {v___x_647_, v_tag_648_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_639_, v___y_640_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs___boxed(lean_object* v_ctorName_651_, lean_object* v_objArgs_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_){
_start:
{
lean_object* v_res_658_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs(v_ctorName_651_, v_objArgs_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v_a_656_);
lean_dec_ref(v_a_655_);
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0(lean_object* v_ctorName_659_, lean_object* v_as_660_, lean_object* v_as_x27_661_, lean_object* v_b_662_, lean_object* v_a_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___redArg(v_ctorName_659_, v_as_x27_661_, v_b_662_, v___y_664_, v___y_665_, v___y_666_, v___y_667_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0___boxed(lean_object* v_ctorName_671_, lean_object* v_as_672_, lean_object* v_as_x27_673_, lean_object* v_b_674_, lean_object* v_a_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs_spec__0(v_ctorName_671_, v_as_672_, v_as_x27_673_, v_b_674_, v_a_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v_as_x27_673_);
lean_dec(v_as_672_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls_spec__0(lean_object* v_as_682_, size_t v_i_683_, size_t v_stop_684_, lean_object* v_b_685_){
_start:
{
uint8_t v___x_686_; 
v___x_686_ = lean_usize_dec_eq(v_i_683_, v_stop_684_);
if (v___x_686_ == 0)
{
size_t v___x_687_; size_t v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_687_ = ((size_t)1ULL);
v___x_688_ = lean_usize_sub(v_i_683_, v___x_687_);
v___x_689_ = lean_array_uget_borrowed(v_as_682_, v___x_688_);
lean_inc(v___x_689_);
v___x_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_690_, 0, v___x_689_);
lean_ctor_set(v___x_690_, 1, v_b_685_);
v_i_683_ = v___x_688_;
v_b_685_ = v___x_690_;
goto _start;
}
else
{
return v_b_685_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls_spec__0___boxed(lean_object* v_as_692_, lean_object* v_i_693_, lean_object* v_stop_694_, lean_object* v_b_695_){
_start:
{
size_t v_i_boxed_696_; size_t v_stop_boxed_697_; lean_object* v_res_698_; 
v_i_boxed_696_ = lean_unbox_usize(v_i_693_);
lean_dec(v_i_693_);
v_stop_boxed_697_ = lean_unbox_usize(v_stop_694_);
lean_dec(v_stop_694_);
v_res_698_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls_spec__0(v_as_692_, v_i_boxed_696_, v_stop_boxed_697_, v_b_695_);
lean_dec_ref(v_as_692_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(lean_object* v_decls_699_, lean_object* v_code_700_){
_start:
{
lean_object* v___x_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_701_ = lean_array_get_size(v_decls_699_);
v___x_702_ = lean_unsigned_to_nat(0u);
v___x_703_ = lean_nat_dec_lt(v___x_702_, v___x_701_);
if (v___x_703_ == 0)
{
return v_code_700_;
}
else
{
size_t v___x_704_; size_t v___x_705_; lean_object* v___x_706_; 
v___x_704_ = lean_usize_of_nat(v___x_701_);
v___x_705_ = ((size_t)0ULL);
v___x_706_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls_spec__0(v_decls_699_, v___x_704_, v___x_705_, v_code_700_);
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls___boxed(lean_object* v_decls_707_, lean_object* v_code_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v_decls_707_, v_code_708_);
lean_dec_ref(v_decls_707_);
return v_res_709_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__2(void){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_713_ = lean_box(0);
v___x_714_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__1));
v___x_715_ = l_Lean_Expr_const___override(v___x_714_, v___x_713_);
return v___x_715_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__3(void){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_716_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__2);
v___x_717_ = lean_box(1);
v___x_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
lean_ctor_set(v___x_718_, 1, v___x_716_);
return v___x_718_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_box(0);
v___x_723_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__5));
v___x_724_ = l_Lean_Expr_const___override(v___x_723_, v___x_722_);
return v___x_724_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__9(void){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v___x_728_ = lean_box(0);
v___x_729_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__8));
v___x_730_ = l_Lean_Expr_const___override(v___x_729_, v___x_728_);
return v___x_730_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__10(void){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_731_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__9);
v___x_732_ = lean_box(1);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
lean_ctor_set(v___x_733_, 1, v___x_731_);
return v___x_733_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__11(void){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Lean_Compiler_LCNF_instInhabitedLetDecl_default___redArg();
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(lean_object* v_base_735_, lean_object* v_spills_736_, lean_object* v_ctorInfo_737_, lean_object* v_field_738_){
_start:
{
switch(lean_obj_tag(v_field_738_))
{
case 0:
{
lean_object* v___x_739_; 
lean_dec(v_base_735_);
v___x_739_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__3, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__3);
return v___x_739_;
}
case 1:
{
lean_object* v_i_740_; lean_object* v_type_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_749_; 
v_i_740_ = lean_ctor_get(v_field_738_, 0);
v_type_741_ = lean_ctor_get(v_field_738_, 1);
v_isSharedCheck_749_ = !lean_is_exclusive(v_field_738_);
if (v_isSharedCheck_749_ == 0)
{
v___x_743_ = v_field_738_;
v_isShared_744_ = v_isSharedCheck_749_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_type_741_);
lean_inc(v_i_740_);
lean_dec(v_field_738_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_749_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
if (v_isShared_744_ == 0)
{
lean_ctor_set_tag(v___x_743_, 6);
lean_ctor_set(v___x_743_, 1, v_base_735_);
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_i_740_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_base_735_);
v___x_746_ = v_reuseFailAlloc_748_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; 
v___x_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
lean_ctor_set(v___x_747_, 1, v_type_741_);
return v___x_747_;
}
}
}
case 2:
{
lean_object* v_i_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_i_750_ = lean_ctor_get(v_field_738_, 0);
lean_inc(v_i_750_);
lean_dec_ref_known(v_field_738_, 1);
v___x_751_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_751_, 0, v_i_750_);
lean_ctor_set(v___x_751_, 1, v_base_735_);
v___x_752_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_751_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
return v___x_753_;
}
case 3:
{
lean_object* v_offset_754_; lean_object* v_type_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_766_; 
v_offset_754_ = lean_ctor_get(v_field_738_, 1);
v_type_755_ = lean_ctor_get(v_field_738_, 2);
v_isSharedCheck_766_ = !lean_is_exclusive(v_field_738_);
if (v_isSharedCheck_766_ == 0)
{
lean_object* v_unused_767_; 
v_unused_767_ = lean_ctor_get(v_field_738_, 0);
lean_dec(v_unused_767_);
v___x_757_ = v_field_738_;
v_isShared_758_ = v_isSharedCheck_766_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_type_755_);
lean_inc(v_offset_754_);
lean_dec(v_field_738_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_766_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v_size_759_; lean_object* v_usize_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
v_size_759_ = lean_ctor_get(v_ctorInfo_737_, 2);
v_usize_760_ = lean_ctor_get(v_ctorInfo_737_, 3);
v___x_761_ = lean_nat_add(v_size_759_, v_usize_760_);
if (v_isShared_758_ == 0)
{
lean_ctor_set_tag(v___x_757_, 8);
lean_ctor_set(v___x_757_, 2, v_base_735_);
lean_ctor_set(v___x_757_, 0, v___x_761_);
v___x_763_ = v___x_757_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(8, 3, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_offset_754_);
lean_ctor_set(v_reuseFailAlloc_765_, 2, v_base_735_);
v___x_763_ = v_reuseFailAlloc_765_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_764_; 
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v_type_755_);
return v___x_764_;
}
}
}
case 4:
{
lean_object* v___x_768_; 
lean_dec(v_base_735_);
v___x_768_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__10, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__10_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__10);
return v___x_768_;
}
case 5:
{
lean_object* v_depth_769_; lean_object* v_i_770_; lean_object* v_type_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v_fvarId_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec(v_base_735_);
v_depth_769_ = lean_ctor_get(v_field_738_, 0);
lean_inc(v_depth_769_);
v_i_770_ = lean_ctor_get(v_field_738_, 1);
lean_inc(v_i_770_);
v_type_771_ = lean_ctor_get(v_field_738_, 2);
lean_inc_ref(v_type_771_);
lean_dec_ref_known(v_field_738_, 3);
v___x_772_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__11, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__11);
v___x_773_ = lean_unsigned_to_nat(1u);
v___x_774_ = lean_nat_sub(v_depth_769_, v___x_773_);
lean_dec(v_depth_769_);
v___x_775_ = lean_array_get_borrowed(v___x_772_, v_spills_736_, v___x_774_);
lean_dec(v___x_774_);
v_fvarId_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc(v_fvarId_776_);
v___x_777_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_777_, 0, v_i_770_);
lean_ctor_set(v___x_777_, 1, v_fvarId_776_);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set(v___x_778_, 1, v_type_771_);
return v___x_778_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___boxed(lean_object* v_base_779_, lean_object* v_spills_780_, lean_object* v_ctorInfo_781_, lean_object* v_field_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(v_base_779_, v_spills_780_, v_ctorInfo_781_, v_field_782_);
lean_dec_ref(v_ctorInfo_781_);
lean_dec_ref(v_spills_780_);
return v_res_783_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2(void){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_787_ = lean_box(0);
v___x_788_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__1));
v___x_789_ = l_Lean_Expr_const___override(v___x_788_, v___x_787_);
return v___x_789_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5(void){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_793_ = lean_box(0);
v___x_794_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__4));
v___x_795_ = l_Lean_Expr_const___override(v___x_794_, v___x_793_);
return v___x_795_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType(lean_object* v_layoutType_796_, lean_object* v_monoType_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v___x_801_; uint8_t v___x_802_; 
v___x_801_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2);
v___x_802_ = lean_expr_eqv(v_layoutType_796_, v___x_801_);
if (v___x_802_ == 0)
{
uint8_t v_tag_803_; 
lean_dec_ref(v_monoType_797_);
v_tag_803_ = 0;
struct lean_results_1 _res = {v_layoutType_796_, v_tag_803_};
return _res;
}
else
{
uint8_t v___x_804_; 
v___x_804_ = l_Lean_Expr_hasLooseBVars(v_monoType_797_);
if (v___x_804_ == 0)
{
uint8_t v___x_805_; 
v___x_805_ = l_Lean_Expr_hasFVar(v_monoType_797_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_806_ = l_Lean_Expr_getAppFn(v_monoType_797_);
v___x_807_ = l_Lean_Expr_isConst(v___x_806_);
lean_dec_ref(v___x_806_);
if (v___x_807_ == 0)
{
uint8_t v_tag_808_; 
lean_dec_ref(v_monoType_797_);
v_tag_808_ = 0;
struct lean_results_1 _res = {v_layoutType_796_, v_tag_808_};
return _res;
}
else
{
lean_object* v___y_809_; uint8_t v___y_810_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_monoType_797_, v_a_798_, v_a_799_);
v___y_809_ = _res.v0;
v___y_810_ = _res.v1;
}
if (v___y_810_ == 0)
{
lean_object* v___x_811_; lean_object* v___x_812_; uint8_t v___x_813_; 
v___x_811_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v___y_809_);
lean_dec(v___y_809_);
v___x_812_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_813_ = lean_expr_eqv(v___x_811_, v___x_812_);
if (v___x_813_ == 0)
{
lean_object* v___x_814_; uint8_t v___x_815_; 
v___x_814_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5);
v___x_815_ = lean_expr_eqv(v___x_811_, v___x_814_);
if (v___x_815_ == 0)
{
uint8_t v_tag_816_; 
lean_dec_ref(v___x_811_);
v_tag_816_ = 0;
struct lean_results_1 _res = {v_layoutType_796_, v_tag_816_};
return _res;
}
else
{
uint8_t v_tag_817_; 
lean_dec_ref(v_layoutType_796_);
v_tag_817_ = 0;
struct lean_results_1 _res = {v___x_811_, v_tag_817_};
return _res;
}
}
else
{
uint8_t v_tag_818_; 
lean_dec_ref(v_layoutType_796_);
v_tag_818_ = 0;
struct lean_results_1 _res = {v___x_811_, v_tag_818_};
return _res;
}
}
else
{
lean_dec_ref(v_layoutType_796_);
struct lean_results_1 _res = {v___y_809_, v___y_810_};
return _res;
}
}
}
else
{
uint8_t v_tag_819_; 
lean_dec_ref(v_monoType_797_);
v_tag_819_ = 0;
struct lean_results_1 _res = {v_layoutType_796_, v_tag_819_};
return _res;
}
}
else
{
uint8_t v_tag_820_; 
lean_dec_ref(v_monoType_797_);
v_tag_820_ = 0;
struct lean_results_1 _res = {v_layoutType_796_, v_tag_820_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___boxed(lean_object* v_layoutType_821_, lean_object* v_monoType_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType(v_layoutType_821_, v_monoType_822_, v_a_823_, v_a_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(lean_object* v_arg_827_, lean_object* v_a_828_){
_start:
{
uint8_t v___x_830_; uint8_t v___x_831_; uint32_t v_idx_832_; lean_object* v_subst_833_; lean_object* v___x_834_; 
v___x_830_ = 0;
v___x_831_ = 1;
v_idx_832_ = 0;
v_subst_833_ = lean_st_ref_get_field(v_a_828_, v_idx_832_);
v___x_834_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v___x_830_, v_subst_833_, v_arg_827_, v___x_831_);
lean_dec_ref(v_subst_833_);
if (lean_obj_tag(v___x_834_) == 1)
{
lean_object* v_fvarId_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_843_; 
v_fvarId_835_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_843_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_843_ == 0)
{
v___x_837_ = v___x_834_;
v_isShared_838_ = v_isSharedCheck_843_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_fvarId_835_);
lean_dec(v___x_834_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_843_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_840_; 
if (v_isShared_838_ == 0)
{
v___x_840_ = v___x_837_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_fvarId_835_);
v___x_840_ = v_reuseFailAlloc_842_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
uint8_t v_tag_841_; 
v_tag_841_ = 0;
struct lean_results_1 _res = {v___x_840_, v_tag_841_};
return _res;
}
}
}
else
{
lean_object* v___x_844_; uint8_t v_tag_845_; 
lean_dec(v___x_834_);
v___x_844_ = lean_box(0);
v_tag_845_ = 0;
struct lean_results_1 _res = {v___x_844_, v_tag_845_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg___boxed(lean_object* v_arg_846_, lean_object* v_a_847_, lean_object* v_a_848_){
_start:
{
lean_object* v_res_849_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_arg_846_, v_a_847_);
v_res_849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_849_, 0, _res.v0);
}
lean_dec(v_a_847_);
return v_res_849_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure(lean_object* v_arg_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_arg_850_, v_a_851_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___boxed(lean_object* v_arg_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_){
_start:
{
lean_object* v_res_866_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure(v_arg_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v_a_864_);
lean_dec_ref(v_a_863_);
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
lean_dec(v_a_860_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity_spec__0(lean_object* v_msg_867_){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_868_ = l_Lean_instInhabitedExpr;
v___x_869_ = lean_panic_fn_borrowed(v___x_868_, v_msg_867_);
return v___x_869_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_873_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__2));
v___x_874_ = lean_unsigned_to_nat(11u);
v___x_875_ = lean_unsigned_to_nat(126u);
v___x_876_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__1));
v___x_877_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_878_ = l_mkPanicMessageWithDecl(v___x_877_, v___x_876_, v___x_875_, v___x_874_, v___x_873_);
return v___x_878_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4(void){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_879_ = lean_box(0);
v___x_880_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__1));
v___x_881_ = l_Lean_mkConst(v___x_880_, v___x_879_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(lean_object* v_type_882_, lean_object* v_arity_883_){
_start:
{
lean_object* v___x_887_; uint8_t v___x_888_; 
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = lean_nat_dec_eq(v_arity_883_, v___x_887_);
if (v___x_888_ == 0)
{
switch(lean_ptr_tag(v_type_882_))
{
case 7:
{
lean_object* v_body_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v_body_889_ = lean_ctor_get(v_type_882_, 2);
v___x_890_ = lean_unsigned_to_nat(1u);
v___x_891_ = lean_nat_sub(v_arity_883_, v___x_890_);
lean_dec(v_arity_883_);
v_type_882_ = v_body_889_;
v_arity_883_ = v___x_891_;
goto _start;
}
case 4:
{
lean_object* v_declName_893_; 
lean_dec(v_arity_883_);
v_declName_893_ = lean_ctor_get(v_type_882_, 0);
if (lean_obj_tag(v_declName_893_) == 1)
{
lean_object* v_pre_894_; 
v_pre_894_ = lean_ctor_get(v_declName_893_, 0);
if (lean_obj_tag(v_pre_894_) == 0)
{
lean_object* v_str_895_; lean_object* v___x_896_; uint8_t v___x_897_; 
v_str_895_ = lean_ctor_get(v_declName_893_, 1);
v___x_896_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__0));
v___x_897_ = lean_string_dec_eq(v_str_895_, v___x_896_);
if (v___x_897_ == 0)
{
goto v___jp_884_;
}
else
{
lean_object* v___x_898_; 
v___x_898_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4);
return v___x_898_;
}
}
else
{
goto v___jp_884_;
}
}
else
{
goto v___jp_884_;
}
}
default: 
{
lean_dec(v_arity_883_);
goto v___jp_884_;
}
}
}
else
{
lean_dec(v_arity_883_);
lean_inc_ref(v_type_882_);
return v_type_882_;
}
v___jp_884_:
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3);
v___x_886_ = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity_spec__0(v___x_885_);
return v___x_886_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___boxed(lean_object* v_type_899_, lean_object* v_arity_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(v_type_899_, v_arity_900_);
lean_dec_ref(v_type_899_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_lowerResultType(lean_object* v_type_902_, lean_object* v_arity_903_, lean_object* v_a_904_, lean_object* v_a_905_){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(v_type_902_, v_arity_903_);
return l_Lean_Compiler_LCNF_toImpureType(v___x_907_, v_a_904_, v_a_905_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_lowerResultType___boxed(lean_object* v_type_910_, lean_object* v_arity_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_lowerResultType(v_type_910_, v_arity_911_, v_a_912_, v_a_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
lean_dec(v_a_913_);
lean_dec_ref(v_a_912_);
lean_dec_ref(v_type_910_);
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(lean_object* v___x_929_, lean_object* v___x_930_, lean_object* v_as_931_, size_t v_sz_932_, size_t v_i_933_, lean_object* v_b_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
uint8_t v___x_938_; 
v___x_938_ = lean_usize_dec_lt(v_i_933_, v_sz_932_);
if (v___x_938_ == 0)
{
uint8_t v_tag_939_; 
v_tag_939_ = 0;
struct lean_results_1 _res = {v_b_934_, v_tag_939_};
return _res;
}
else
{
lean_object* v_a_943_; lean_object* v___x_944_; 
lean_dec_ref(v_b_934_);
v_a_943_ = lean_array_uget_borrowed(v_as_931_, v_i_933_);
lean_inc(v_a_943_);
v___x_944_ = l_Lean_Compiler_getImplementedBy_x3f(v___x_929_, v_a_943_);
if (!lean_is_scalar(v___x_944_))
{
lean_dec_ref_known(v___x_944_, 1);
goto v___jp_940_;
}
else
{
uint8_t v___x_945_; 
lean_inc(v_a_943_);
v___x_945_ = l_Lean_isExtern(v___x_929_, v_a_943_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___y_948_; uint8_t v___y_949_; 
v___x_946_ = lean_unsigned_to_nat(0u);
v___x_947_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2));
lean_inc(v_a_943_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_a_943_, v___y_935_, v___y_936_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
lean_object* v_ctorInfo_953_; lean_object* v_size_954_; lean_object* v_usize_955_; lean_object* v_ssize_956_; uint8_t v___x_957_; 
v_ctorInfo_953_ = lean_ctor_get(v___y_948_, 0);
lean_inc_ref(v_ctorInfo_953_);
lean_dec(v___y_948_);
v_size_954_ = lean_ctor_get(v_ctorInfo_953_, 2);
lean_inc(v_size_954_);
v_usize_955_ = lean_ctor_get(v_ctorInfo_953_, 3);
lean_inc(v_usize_955_);
v_ssize_956_ = lean_ctor_get(v_ctorInfo_953_, 4);
lean_inc(v_ssize_956_);
lean_dec_ref(v_ctorInfo_953_);
v___x_957_ = lean_nat_dec_eq(v_size_954_, v___x_930_);
lean_dec(v_size_954_);
if (v___x_957_ == 0)
{
lean_dec(v_ssize_956_);
lean_dec(v_usize_955_);
goto v___jp_950_;
}
else
{
uint8_t v___x_958_; 
v___x_958_ = lean_nat_dec_eq(v_usize_955_, v___x_946_);
lean_dec(v_usize_955_);
if (v___x_958_ == 0)
{
lean_dec(v_ssize_956_);
goto v___jp_950_;
}
else
{
uint8_t v___x_959_; 
v___x_959_ = lean_nat_dec_eq(v_ssize_956_, v___x_946_);
lean_dec(v_ssize_956_);
if (v___x_959_ == 0)
{
goto v___jp_950_;
}
else
{
size_t v___x_960_; size_t v___x_961_; 
v___x_960_ = ((size_t)1ULL);
v___x_961_ = lean_usize_add(v_i_933_, v___x_960_);
v_i_933_ = v___x_961_;
v_b_934_ = v___x_947_;
goto _start;
}
}
}
v___jp_950_:
{
lean_object* v___x_951_; uint8_t v_tag_952_; 
v___x_951_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__4));
v_tag_952_ = 0;
struct lean_results_1 _res = {v___x_951_, v_tag_952_};
return _res;
}
}
else
{
uint8_t v_tag_964_; 
v_tag_964_ = 1;
struct lean_results_1 _res = {v___y_948_, v_tag_964_};
return _res;
}
}
else
{
goto v___jp_940_;
}
}
v___jp_940_:
{
lean_object* v___x_941_; uint8_t v_tag_942_; 
v___x_941_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__1));
v_tag_942_ = 0;
struct lean_results_1 _res = {v___x_941_, v_tag_942_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___boxed(lean_object* v___x_965_, lean_object* v___x_966_, lean_object* v_as_967_, lean_object* v_sz_968_, lean_object* v_i_969_, lean_object* v_b_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
size_t v_sz_boxed_974_; size_t v_i_boxed_975_; lean_object* v_res_976_; 
v_sz_boxed_974_ = lean_unbox_usize(v_sz_968_);
lean_dec(v_sz_968_);
v_i_boxed_975_ = lean_unbox_usize(v_i_969_);
lean_dec(v_i_969_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(v___x_965_, v___x_966_, v_as_967_, v_sz_boxed_974_, v_i_boxed_975_, v_b_970_, v___y_971_, v___y_972_);
v_res_976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_976_, 0, _res.v0);
}
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec_ref(v_as_967_);
lean_dec(v___x_966_);
lean_dec_ref(v___x_965_);
return v_res_976_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(lean_object* v_type_977_, lean_object* v_a_978_, lean_object* v_a_979_){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = l_Lean_Expr_getAppFn(v_type_977_);
v___x_985_ = l_Lean_Expr_constName_x3f(v___x_984_);
lean_dec_ref(v___x_984_);
if (lean_obj_tag(v___x_985_) == 1)
{
lean_object* v_val_986_; lean_object* v___x_987_; lean_object* v_env_991_; uint8_t v___x_992_; 
v_val_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc_n(v_val_986_, 2);
lean_dec_ref_known(v___x_985_, 1);
v___x_987_ = lean_st_ref_get(v_a_979_);
v_env_991_ = lean_ctor_get(v___x_987_, 0);
lean_inc_ref(v_env_991_);
lean_dec(v___x_987_);
v___x_992_ = l_Lean_IR_UnboxResult_hasUnboxAttr(v_env_991_, v_val_986_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; uint8_t v_tag_994_; 
lean_dec_ref(v_env_991_);
lean_dec(v_val_986_);
v___x_993_ = lean_box(0);
v_tag_994_ = 0;
struct lean_results_1 _res = {v___x_993_, v_tag_994_};
return _res;
}
else
{
uint8_t v___x_995_; lean_object* v___x_996_; 
v___x_995_ = 0;
v___x_996_ = l_Lean_Environment_find_x3f(v_env_991_, v_val_986_, v___x_995_);
if (lean_obj_tag(v___x_996_) == 1)
{
lean_object* v_val_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1047_; 
v_val_997_ = lean_ctor_get(v___x_996_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_996_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_999_ = v___x_996_;
v_isShared_1000_ = v_isSharedCheck_1047_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_val_997_);
lean_dec(v___x_996_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1047_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
if (lean_obj_tag(v_val_997_) == 5)
{
lean_object* v_val_1001_; lean_object* v_ctors_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v_val_1001_ = lean_ctor_get(v_val_997_, 0);
lean_inc_ref(v_val_1001_);
lean_dec_ref_known(v_val_997_, 1);
v_ctors_1002_ = lean_ctor_get(v_val_1001_, 4);
lean_inc(v_ctors_1002_);
lean_dec_ref(v_val_1001_);
v___x_1003_ = lean_array_mk(v_ctors_1002_);
v___x_1004_ = lean_array_get_size(v___x_1003_);
v___x_1005_ = lean_unsigned_to_nat(2u);
v___x_1006_ = lean_nat_dec_lt(v___x_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = lean_unsigned_to_nat(256u);
v___x_1008_ = lean_nat_dec_lt(v___x_1007_, v___x_1004_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = l_Lean_mkCasesOnName(v_val_986_);
v___x_1010_ = l_Lean_Compiler_getImplementedBy_x3f(v_env_991_, v___x_1009_);
if (!lean_is_scalar(v___x_1010_))
{
lean_object* v___x_1045_; uint8_t v_tag_1046_; 
lean_dec_ref_known(v___x_1010_, 1);
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
lean_dec_ref(v_env_991_);
v___x_1045_ = lean_box(0);
v_tag_1046_ = 0;
struct lean_results_1 _res = {v___x_1045_, v_tag_1046_};
return _res;
}
else
{
lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1011_ = lean_unsigned_to_nat(0u);
v___x_1012_ = lean_nat_dec_lt(v___x_1011_, v___x_1004_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1013_; uint8_t v_tag_1014_; 
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
lean_dec_ref(v_env_991_);
v___x_1013_ = lean_box(0);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
else
{
lean_object* v___x_1015_; lean_object* v___y_1016_; uint8_t v___y_1017_; 
v___x_1015_ = lean_array_fget_borrowed(v___x_1003_, v___x_1011_);
lean_inc(v___x_1015_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v___x_1015_, v_a_978_, v_a_979_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
if (v___y_1017_ == 0)
{
lean_object* v_ctorInfo_1018_; lean_object* v_size_1019_; uint8_t v___x_1020_; 
v_ctorInfo_1018_ = lean_ctor_get(v___y_1016_, 0);
lean_inc_ref(v_ctorInfo_1018_);
lean_dec(v___y_1016_);
v_size_1019_ = lean_ctor_get(v_ctorInfo_1018_, 2);
lean_inc(v_size_1019_);
lean_dec_ref(v_ctorInfo_1018_);
v___x_1020_ = lean_nat_dec_eq(v_size_1019_, v___x_1011_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; size_t v_sz_1022_; size_t v___x_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; 
v___x_1021_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2));
v_sz_1022_ = lean_array_size(v___x_1003_);
v___x_1023_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(v_env_991_, v_size_1019_, v___x_1003_, v_sz_1022_, v___x_1023_, v___x_1021_, v_a_978_, v_a_979_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
lean_dec_ref(v_env_991_);
if (v___y_1025_ == 0)
{
lean_object* v_fst_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1039_; 
v_fst_1026_ = lean_ctor_get(v___y_1024_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___y_1024_);
if (v_isSharedCheck_1039_ == 0)
{
lean_object* v_unused_1040_; 
v_unused_1040_ = lean_ctor_get(v___y_1024_, 1);
lean_dec(v_unused_1040_);
v___x_1028_ = v___y_1024_;
v_isShared_1029_ = v_isSharedCheck_1039_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_fst_1026_);
lean_dec(v___y_1024_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1039_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
if (!lean_is_scalar(v_fst_1026_))
{
lean_object* v_val_1037_; uint8_t v_tag_1038_; 
lean_del_object(v___x_1028_);
lean_dec(v_size_1019_);
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
v_val_1037_ = lean_ctor_get(v_fst_1026_, 0);
lean_inc(v_val_1037_);
lean_dec_ref_known(v_fst_1026_, 1);
v_tag_1038_ = 0;
struct lean_results_1 _res = {v_val_1037_, v_tag_1038_};
return _res;
}
else
{
lean_object* v___x_1031_; 
if (v_isShared_1029_ == 0)
{
lean_ctor_set(v___x_1028_, 1, v_size_1019_);
lean_ctor_set(v___x_1028_, 0, v___x_1003_);
v___x_1031_ = v___x_1028_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v___x_1003_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v_size_1019_);
v___x_1031_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
lean_object* v___x_1033_; 
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 0, v___x_1031_);
v___x_1033_ = v___x_999_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___x_1031_);
v___x_1033_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
uint8_t v_tag_1034_; 
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1041_; 
lean_dec(v_size_1019_);
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
v_tag_1041_ = 1;
struct lean_results_1 _res = {v___y_1024_, v_tag_1041_};
return _res;
}
}
else
{
lean_object* v___x_1042_; uint8_t v_tag_1043_; 
lean_dec(v_size_1019_);
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
lean_dec_ref(v_env_991_);
v___x_1042_ = lean_box(0);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1042_, v_tag_1043_};
return _res;
}
}
else
{
uint8_t v_tag_1044_; 
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
lean_dec_ref(v_env_991_);
v_tag_1044_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1044_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
lean_dec_ref(v_env_991_);
lean_dec(v_val_986_);
goto v___jp_988_;
}
}
else
{
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_999_);
lean_dec_ref(v_env_991_);
lean_dec(v_val_986_);
goto v___jp_988_;
}
}
else
{
lean_del_object(v___x_999_);
lean_dec(v_val_997_);
lean_dec_ref(v_env_991_);
lean_dec(v_val_986_);
goto v___jp_981_;
}
}
}
else
{
lean_dec(v___x_996_);
lean_dec_ref(v_env_991_);
lean_dec(v_val_986_);
goto v___jp_981_;
}
}
v___jp_988_:
{
lean_object* v___x_989_; uint8_t v_tag_990_; 
v___x_989_ = lean_box(0);
v_tag_990_ = 0;
struct lean_results_1 _res = {v___x_989_, v_tag_990_};
return _res;
}
}
else
{
lean_object* v___x_1048_; uint8_t v_tag_1049_; 
lean_dec(v___x_985_);
v___x_1048_ = lean_box(0);
v_tag_1049_ = 0;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
v___jp_981_:
{
lean_object* v___x_982_; uint8_t v_tag_983_; 
v___x_982_ = lean_box(0);
v_tag_983_ = 0;
struct lean_results_1 _res = {v___x_982_, v_tag_983_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f___boxed(lean_object* v_type_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(v_type_1050_, v_a_1051_, v_a_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec_ref(v_type_1050_);
return v_res_1054_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = lean_box(0);
v___x_1059_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1));
v___x_1060_ = l_Lean_Expr_const___override(v___x_1059_, v___x_1058_);
return v___x_1060_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5(void){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1064_ = lean_box(0);
v___x_1065_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4));
v___x_1066_ = l_Lean_Expr_const___override(v___x_1065_, v___x_1064_);
return v___x_1066_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1070_ = lean_box(0);
v___x_1071_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7));
v___x_1072_ = l_Lean_Expr_const___override(v___x_1071_, v___x_1070_);
return v___x_1072_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11(void){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1076_ = lean_box(0);
v___x_1077_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10));
v___x_1078_ = l_Lean_Expr_const___override(v___x_1077_, v___x_1076_);
return v___x_1078_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = lean_box(0);
v___x_1083_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13));
v___x_1084_ = l_Lean_Expr_const___override(v___x_1083_, v___x_1082_);
return v___x_1084_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1088_ = lean_box(0);
v___x_1089_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16));
v___x_1090_ = l_Lean_Expr_const___override(v___x_1089_, v___x_1088_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(lean_object* v_v_1091_){
_start:
{
switch(lean_ptr_tag(v_v_1091_))
{
case 0:
{
lean_object* v_val_1092_; uint8_t v___x_1093_; 
v_val_1092_ = lean_ctor_get(v_v_1091_, 0);
v___x_1093_ = l_Lean_Compiler_LCNF_Nat_isPossibleRef(v_val_1092_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5);
return v___x_1094_;
}
else
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2);
return v___x_1095_;
}
}
case 2:
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2);
return v___x_1096_;
}
case 3:
{
lean_object* v___x_1097_; 
v___x_1097_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5);
return v___x_1097_;
}
case 4:
{
lean_object* v___x_1098_; 
v___x_1098_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8);
return v___x_1098_;
}
case 5:
{
lean_object* v___x_1099_; 
v___x_1099_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11);
return v___x_1099_;
}
case 6:
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6);
return v___x_1100_;
}
case 8:
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14);
return v___x_1101_;
}
case 9:
{
lean_object* v___x_1102_; 
v___x_1102_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17);
return v___x_1102_;
}
default: 
{
lean_object* v___x_1103_; 
v___x_1103_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
return v___x_1103_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___boxed(lean_object* v_v_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(v_v_1104_);
lean_dec_ref(v_v_1104_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(lean_object* v_as_1106_, size_t v_i_1107_, size_t v_stop_1108_, lean_object* v_b_1109_){
_start:
{
lean_object* v___y_1111_; uint8_t v___x_1115_; 
v___x_1115_ = lean_usize_dec_eq(v_i_1107_, v_stop_1108_);
if (v___x_1115_ == 0)
{
lean_object* v___x_1116_; lean_object* v_snd_1117_; uint8_t v___x_1118_; 
v___x_1116_ = lean_array_uget_borrowed(v_as_1106_, v_i_1107_);
v_snd_1117_ = lean_ctor_get(v___x_1116_, 1);
v___x_1118_ = lean_unbox(v_snd_1117_);
if (v___x_1118_ == 0)
{
v___y_1111_ = v_b_1109_;
goto v___jp_1110_;
}
else
{
lean_object* v_fst_1119_; lean_object* v___x_1120_; 
v_fst_1119_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_fst_1119_);
v___x_1120_ = lean_array_push(v_b_1109_, v_fst_1119_);
v___y_1111_ = v___x_1120_;
goto v___jp_1110_;
}
}
else
{
return v_b_1109_;
}
v___jp_1110_:
{
size_t v___x_1112_; size_t v___x_1113_; 
v___x_1112_ = ((size_t)1ULL);
v___x_1113_ = lean_usize_add(v_i_1107_, v___x_1112_);
v_i_1107_ = v___x_1113_;
v_b_1109_ = v___y_1111_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4___boxed(lean_object* v_as_1121_, lean_object* v_i_1122_, lean_object* v_stop_1123_, lean_object* v_b_1124_){
_start:
{
size_t v_i_boxed_1125_; size_t v_stop_boxed_1126_; lean_object* v_res_1127_; 
v_i_boxed_1125_ = lean_unbox_usize(v_i_1122_);
lean_dec(v_i_1122_);
v_stop_boxed_1126_ = lean_unbox_usize(v_stop_1123_);
lean_dec(v_stop_1123_);
v_res_1127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(v_as_1121_, v_i_boxed_1125_, v_stop_boxed_1126_, v_b_1124_);
lean_dec_ref(v_as_1121_);
return v_res_1127_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(lean_object* v_msg_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v___x_1136_; lean_object* v_toApplicative_1137_; lean_object* v_toFunctor_1138_; lean_object* v_toSeq_1139_; lean_object* v_toSeqLeft_1140_; lean_object* v_toSeqRight_1141_; lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___f_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; lean_object* v___f_1147_; lean_object* v___f_1148_; lean_object* v___f_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v_toApplicative_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1185_; 
v___x_1136_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1);
v_toApplicative_1137_ = lean_ctor_get(v___x_1136_, 0);
v_toFunctor_1138_ = lean_ctor_get(v_toApplicative_1137_, 0);
v_toSeq_1139_ = lean_ctor_get(v_toApplicative_1137_, 2);
v_toSeqLeft_1140_ = lean_ctor_get(v_toApplicative_1137_, 3);
v_toSeqRight_1141_ = lean_ctor_get(v_toApplicative_1137_, 4);
v___f_1142_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__2));
v___f_1143_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__3));
lean_inc_ref_n(v_toFunctor_1138_, 2);
v___f_1144_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1144_, 0, v_toFunctor_1138_);
v___f_1145_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1145_, 0, v_toFunctor_1138_);
v___x_1146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___f_1144_);
lean_ctor_set(v___x_1146_, 1, v___f_1145_);
lean_inc(v_toSeqRight_1141_);
v___f_1147_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1147_, 0, v_toSeqRight_1141_);
lean_inc(v_toSeqLeft_1140_);
v___f_1148_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1148_, 0, v_toSeqLeft_1140_);
lean_inc(v_toSeq_1139_);
v___f_1149_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1149_, 0, v_toSeq_1139_);
v___x_1150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1146_);
lean_ctor_set(v___x_1150_, 1, v___f_1142_);
lean_ctor_set(v___x_1150_, 2, v___f_1149_);
lean_ctor_set(v___x_1150_, 3, v___f_1148_);
lean_ctor_set(v___x_1150_, 4, v___f_1147_);
v___x_1151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
lean_ctor_set(v___x_1151_, 1, v___f_1143_);
v___x_1152_ = l_StateRefT_x27_instMonad___redArg(v___x_1151_);
v_toApplicative_1153_ = lean_ctor_get(v___x_1152_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1185_ == 0)
{
lean_object* v_unused_1186_; 
v_unused_1186_ = lean_ctor_get(v___x_1152_, 1);
lean_dec(v_unused_1186_);
v___x_1155_ = v___x_1152_;
v_isShared_1156_ = v_isSharedCheck_1185_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_toApplicative_1153_);
lean_dec(v___x_1152_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1185_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v_toFunctor_1157_; lean_object* v_toSeq_1158_; lean_object* v_toSeqLeft_1159_; lean_object* v_toSeqRight_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1183_; 
v_toFunctor_1157_ = lean_ctor_get(v_toApplicative_1153_, 0);
v_toSeq_1158_ = lean_ctor_get(v_toApplicative_1153_, 2);
v_toSeqLeft_1159_ = lean_ctor_get(v_toApplicative_1153_, 3);
v_toSeqRight_1160_ = lean_ctor_get(v_toApplicative_1153_, 4);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_toApplicative_1153_);
if (v_isSharedCheck_1183_ == 0)
{
lean_object* v_unused_1184_; 
v_unused_1184_ = lean_ctor_get(v_toApplicative_1153_, 1);
lean_dec(v_unused_1184_);
v___x_1162_ = v_toApplicative_1153_;
v_isShared_1163_ = v_isSharedCheck_1183_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_toSeqRight_1160_);
lean_inc(v_toSeqLeft_1159_);
lean_inc(v_toSeq_1158_);
lean_inc(v_toFunctor_1157_);
lean_dec(v_toApplicative_1153_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1183_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___f_1164_; lean_object* v___f_1165_; lean_object* v___f_1166_; lean_object* v___f_1167_; lean_object* v___x_1168_; lean_object* v___f_1169_; lean_object* v___f_1170_; lean_object* v___f_1171_; lean_object* v___x_1173_; 
v___f_1164_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__5));
v___f_1165_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__6));
lean_inc_ref(v_toFunctor_1157_);
v___f_1166_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1166_, 0, v_toFunctor_1157_);
v___f_1167_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1167_, 0, v_toFunctor_1157_);
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___f_1166_);
lean_ctor_set(v___x_1168_, 1, v___f_1167_);
v___f_1169_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1169_, 0, v_toSeqRight_1160_);
v___f_1170_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1170_, 0, v_toSeqLeft_1159_);
v___f_1171_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1171_, 0, v_toSeq_1158_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v___f_1169_);
lean_ctor_set(v___x_1162_, 3, v___f_1170_);
lean_ctor_set(v___x_1162_, 2, v___f_1171_);
lean_ctor_set(v___x_1162_, 1, v___f_1164_);
lean_ctor_set(v___x_1162_, 0, v___x_1168_);
v___x_1173_ = v___x_1162_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v___x_1168_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v___f_1164_);
lean_ctor_set(v_reuseFailAlloc_1182_, 2, v___f_1171_);
lean_ctor_set(v_reuseFailAlloc_1182_, 3, v___f_1170_);
lean_ctor_set(v_reuseFailAlloc_1182_, 4, v___f_1169_);
v___x_1173_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
lean_object* v___x_1175_; 
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 1, v___f_1165_);
lean_ctor_set(v___x_1155_, 0, v___x_1173_);
v___x_1175_ = v___x_1155_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1173_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v___f_1165_);
v___x_1175_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_35165__overap_1179_; lean_object* v___x_1180_; 
v___x_1176_ = l_StateRefT_x27_instMonad___redArg(v___x_1175_);
v___x_1177_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0);
v___x_1178_ = l_instInhabitedOfMonad___redArg(v___x_1176_, v___x_1177_);
v___x_35165__overap_1179_ = lean_panic_fn_borrowed(v___x_1178_, v_msg_1129_);
lean_dec(v___x_1178_);
lean_inc(v___y_1134_);
lean_inc_ref(v___y_1133_);
lean_inc(v___y_1132_);
lean_inc_ref(v___y_1131_);
lean_inc(v___y_1130_);
v___x_1180_ = lean_apply_6(v___x_35165__overap_1179_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1180_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1180_);
lean_dec_ref(v___x_1180_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___boxed(lean_object* v_msg_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v_msg_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(lean_object* v_as_1195_, size_t v_i_1196_, size_t v_stop_1197_, lean_object* v_b_1198_){
_start:
{
lean_object* v___y_1200_; uint8_t v___x_1204_; 
v___x_1204_ = lean_usize_dec_eq(v_i_1196_, v_stop_1197_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; lean_object* v___x_1206_; uint8_t v___x_1207_; 
v___x_1205_ = lean_array_uget_borrowed(v_as_1195_, v_i_1196_);
v___x_1206_ = l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(v___x_1205_);
v___x_1207_ = lean_nat_dec_le(v_b_1198_, v___x_1206_);
if (v___x_1207_ == 0)
{
lean_dec(v___x_1206_);
v___y_1200_ = v_b_1198_;
goto v___jp_1199_;
}
else
{
lean_dec(v_b_1198_);
v___y_1200_ = v___x_1206_;
goto v___jp_1199_;
}
}
else
{
return v_b_1198_;
}
v___jp_1199_:
{
size_t v___x_1201_; size_t v___x_1202_; 
v___x_1201_ = ((size_t)1ULL);
v___x_1202_ = lean_usize_add(v_i_1196_, v___x_1201_);
v_i_1196_ = v___x_1202_;
v_b_1198_ = v___y_1200_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10___boxed(lean_object* v_as_1208_, lean_object* v_i_1209_, lean_object* v_stop_1210_, lean_object* v_b_1211_){
_start:
{
size_t v_i_boxed_1212_; size_t v_stop_boxed_1213_; lean_object* v_res_1214_; 
v_i_boxed_1212_ = lean_unbox_usize(v_i_1209_);
lean_dec(v_i_1209_);
v_stop_boxed_1213_ = lean_unbox_usize(v_stop_1210_);
lean_dec(v_stop_1210_);
v_res_1214_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(v_as_1208_, v_i_boxed_1212_, v_stop_boxed_1213_, v_b_1211_);
lean_dec_ref(v_as_1208_);
return v_res_1214_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(lean_object* v_upperBound_1216_, lean_object* v_params_1217_, lean_object* v___x_1218_, lean_object* v_discr_1219_, lean_object* v_a_1220_, lean_object* v_b_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v_a_1225_; uint8_t v___x_1230_; 
v___x_1230_ = lean_nat_dec_lt(v_a_1220_, v_upperBound_1216_);
if (v___x_1230_ == 0)
{
uint8_t v_tag_1231_; 
lean_dec(v_a_1220_);
lean_dec(v_discr_1219_);
v_tag_1231_ = 0;
struct lean_results_1 _res = {v_b_1221_, v_tag_1231_};
return _res;
}
else
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v___x_1232_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0);
v___x_1233_ = lean_box(0);
v___x_1234_ = lean_array_get_borrowed(v___x_1232_, v_params_1217_, v_a_1220_);
v___x_1235_ = lean_nat_dec_eq(v_a_1220_, v___x_1218_);
if (v___x_1235_ == 0)
{
lean_object* v_fvarId_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v_subst_1239_; lean_object* v_jpParamMask_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1249_; 
v_fvarId_1236_ = lean_ctor_get(v___x_1234_, 0);
v___x_1237_ = lean_box(0);
v___x_1238_ = lean_st_ref_take(v___y_1222_);
v_subst_1239_ = lean_ctor_get(v___x_1238_, 0);
v_jpParamMask_1240_ = lean_ctor_get(v___x_1238_, 1);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1242_ = v___x_1238_;
v_isShared_1243_ = v_isSharedCheck_1249_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_jpParamMask_1240_);
lean_inc(v_subst_1239_);
lean_dec(v___x_1238_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1249_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1244_; lean_object* v___x_1246_; 
lean_inc(v_fvarId_1236_);
v___x_1244_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1239_, v_fvarId_1236_, v___x_1237_);
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 0, v___x_1244_);
v___x_1246_ = v___x_1242_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1244_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_jpParamMask_1240_);
v___x_1246_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1247_; 
v___x_1247_ = lean_st_ref_put(v___y_1222_, v___x_1246_);
v_a_1225_ = v___x_1233_;
goto v___jp_1224_;
}
}
}
else
{
lean_object* v_fvarId_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v_subst_1253_; lean_object* v_jpParamMask_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1263_; 
v_fvarId_1250_ = lean_ctor_get(v___x_1234_, 0);
lean_inc(v_discr_1219_);
v___x_1251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1251_, 0, v_discr_1219_);
v___x_1252_ = lean_st_ref_take(v___y_1222_);
v_subst_1253_ = lean_ctor_get(v___x_1252_, 0);
v_jpParamMask_1254_ = lean_ctor_get(v___x_1252_, 1);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1252_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1256_ = v___x_1252_;
v_isShared_1257_ = v_isSharedCheck_1263_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_jpParamMask_1254_);
lean_inc(v_subst_1253_);
lean_dec(v___x_1252_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1263_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1258_; lean_object* v___x_1260_; 
lean_inc(v_fvarId_1250_);
v___x_1258_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1253_, v_fvarId_1250_, v___x_1251_);
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 0, v___x_1258_);
v___x_1260_ = v___x_1256_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v___x_1258_);
lean_ctor_set(v_reuseFailAlloc_1262_, 1, v_jpParamMask_1254_);
v___x_1260_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
lean_object* v___x_1261_; 
v___x_1261_ = lean_st_ref_put(v___y_1222_, v___x_1260_);
v_a_1225_ = v___x_1233_;
goto v___jp_1224_;
}
}
}
}
v___jp_1224_:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = lean_unsigned_to_nat(1u);
v___x_1227_ = lean_nat_add(v_a_1220_, v___x_1226_);
lean_dec(v_a_1220_);
v_a_1220_ = v___x_1227_;
v_b_1221_ = v_a_1225_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___boxed(lean_object* v_upperBound_1264_, lean_object* v_params_1265_, lean_object* v___x_1266_, lean_object* v_discr_1267_, lean_object* v_a_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
lean_object* v_res_1272_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(v_upperBound_1264_, v_params_1265_, v___x_1266_, v_discr_1267_, v_a_1268_, v_b_1269_, v___y_1270_);
v_res_1272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1272_, 0, _res.v0);
}
lean_dec(v___y_1270_);
lean_dec(v___x_1266_);
lean_dec_ref(v_params_1265_);
lean_dec(v_upperBound_1264_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(size_t v_sz_1273_, size_t v_i_1274_, lean_object* v_bs_1275_){
_start:
{
uint8_t v___x_1276_; 
v___x_1276_ = lean_usize_dec_lt(v_i_1274_, v_sz_1273_);
if (v___x_1276_ == 0)
{
return v_bs_1275_;
}
else
{
lean_object* v_v_1277_; lean_object* v_type_1278_; lean_object* v___x_1279_; lean_object* v_bs_x27_1280_; uint8_t v___y_1282_; uint8_t v___x_1288_; 
v_v_1277_ = lean_array_uget_borrowed(v_bs_1275_, v_i_1274_);
v_type_1278_ = lean_ctor_get(v_v_1277_, 2);
lean_inc_ref(v_type_1278_);
v___x_1279_ = lean_unsigned_to_nat(0u);
v_bs_x27_1280_ = lean_array_uset(v_bs_1275_, v_i_1274_, v___x_1279_);
v___x_1288_ = l_Lean_Expr_isVoid(v_type_1278_);
if (v___x_1288_ == 0)
{
uint8_t v___x_1289_; 
v___x_1289_ = l_Lean_Expr_isErased(v_type_1278_);
lean_dec_ref(v_type_1278_);
if (v___x_1289_ == 0)
{
v___y_1282_ = v___x_1276_;
goto v___jp_1281_;
}
else
{
v___y_1282_ = v___x_1288_;
goto v___jp_1281_;
}
}
else
{
uint8_t v___x_1290_; 
lean_dec_ref(v_type_1278_);
v___x_1290_ = 0;
v___y_1282_ = v___x_1290_;
goto v___jp_1281_;
}
v___jp_1281_:
{
size_t v___x_1283_; size_t v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1283_ = ((size_t)1ULL);
v___x_1284_ = lean_usize_add(v_i_1274_, v___x_1283_);
v___x_1285_ = lean_box(v___y_1282_);
v___x_1286_ = lean_array_uset(v_bs_x27_1280_, v_i_1274_, v___x_1285_);
v_i_1274_ = v___x_1284_;
v_bs_1275_ = v___x_1286_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3___boxed(lean_object* v_sz_1291_, lean_object* v_i_1292_, lean_object* v_bs_1293_){
_start:
{
size_t v_sz_boxed_1294_; size_t v_i_boxed_1295_; lean_object* v_res_1296_; 
v_sz_boxed_1294_ = lean_unbox_usize(v_sz_1291_);
lean_dec(v_sz_1291_);
v_i_boxed_1295_ = lean_unbox_usize(v_i_1292_);
lean_dec(v_i_1292_);
v_res_1296_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(v_sz_boxed_1294_, v_i_boxed_1295_, v_bs_1293_);
return v_res_1296_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(size_t v_sz_1297_, size_t v_i_1298_, lean_object* v_bs_1299_, lean_object* v___y_1300_){
_start:
{
uint8_t v___x_1302_; 
v___x_1302_ = lean_usize_dec_lt(v_i_1298_, v_sz_1297_);
if (v___x_1302_ == 0)
{
uint8_t v_tag_1303_; 
v_tag_1303_ = 0;
struct lean_results_1 _res = {v_bs_1299_, v_tag_1303_};
return _res;
}
else
{
lean_object* v_v_1304_; lean_object* v___x_1305_; lean_object* v_bs_x27_1306_; lean_object* v___y_1307_; uint8_t v___y_1308_; 
v_v_1304_ = lean_array_uget(v_bs_1299_, v_i_1298_);
v___x_1305_ = lean_unsigned_to_nat(0u);
v_bs_x27_1306_ = lean_array_uset(v_bs_1299_, v_i_1298_, v___x_1305_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_v_1304_, v___y_1300_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
size_t v___x_1309_; size_t v___x_1310_; lean_object* v___x_1311_; 
v___x_1309_ = ((size_t)1ULL);
v___x_1310_ = lean_usize_add(v_i_1298_, v___x_1309_);
v___x_1311_ = lean_array_uset(v_bs_x27_1306_, v_i_1298_, v___y_1307_);
v_i_1298_ = v___x_1310_;
v_bs_1299_ = v___x_1311_;
goto _start;
}
else
{
uint8_t v_tag_1314_; 
lean_dec_ref(v_bs_x27_1306_);
v_tag_1314_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1314_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg___boxed(lean_object* v_sz_1315_, lean_object* v_i_1316_, lean_object* v_bs_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
size_t v_sz_boxed_1320_; size_t v_i_boxed_1321_; lean_object* v_res_1322_; 
v_sz_boxed_1320_ = lean_unbox_usize(v_sz_1315_);
lean_dec(v_sz_1315_);
v_i_boxed_1321_ = lean_unbox_usize(v_i_1316_);
lean_dec(v_i_1316_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_boxed_1320_, v_i_boxed_1321_, v_bs_1317_, v___y_1318_);
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
lean_dec(v___y_1318_);
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(lean_object* v_upperBound_1323_, lean_object* v_fieldInfo_1324_, lean_object* v___x_1325_, lean_object* v_a_1326_, lean_object* v_b_1327_){
_start:
{
lean_object* v_a_1330_; uint8_t v___x_1335_; 
v___x_1335_ = lean_nat_dec_lt(v_a_1326_, v_upperBound_1323_);
if (v___x_1335_ == 0)
{
uint8_t v_tag_1336_; 
lean_dec(v_a_1326_);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v_b_1327_, v_tag_1336_};
return _res;
}
else
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_array_fget_borrowed(v_fieldInfo_1324_, v_a_1326_);
switch(lean_obj_tag(v___x_1337_))
{
case 1:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = lean_box(0);
v___x_1339_ = lean_array_get_borrowed(v___x_1338_, v___x_1325_, v_a_1326_);
lean_inc(v___x_1339_);
v___x_1340_ = lean_array_push(v_b_1327_, v___x_1339_);
v_a_1330_ = v___x_1340_;
goto v___jp_1329_;
}
case 5:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = lean_box(0);
v___x_1342_ = lean_array_get_borrowed(v___x_1341_, v___x_1325_, v_a_1326_);
lean_inc(v___x_1342_);
v___x_1343_ = lean_array_push(v_b_1327_, v___x_1342_);
v_a_1330_ = v___x_1343_;
goto v___jp_1329_;
}
default: 
{
v_a_1330_ = v_b_1327_;
goto v___jp_1329_;
}
}
}
v___jp_1329_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_unsigned_to_nat(1u);
v___x_1332_ = lean_nat_add(v_a_1326_, v___x_1331_);
lean_dec(v_a_1326_);
v_a_1326_ = v___x_1332_;
v_b_1327_ = v_a_1330_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg___boxed(lean_object* v_upperBound_1344_, lean_object* v_fieldInfo_1345_, lean_object* v___x_1346_, lean_object* v_a_1347_, lean_object* v_b_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v_res_1350_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(v_upperBound_1344_, v_fieldInfo_1345_, v___x_1346_, v_a_1347_, v_b_1348_);
v_res_1350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1350_, 0, _res.v0);
}
lean_dec_ref(v___x_1346_);
lean_dec_ref(v_fieldInfo_1345_);
lean_dec(v_upperBound_1344_);
return v_res_1350_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1351_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1352_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0);
v___x_1353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
return v___x_1353_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2(void){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1354_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1);
v___x_1355_ = lean_unsigned_to_nat(0u);
v___x_1356_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1355_);
lean_ctor_set(v___x_1356_, 1, v___x_1355_);
lean_ctor_set(v___x_1356_, 2, v___x_1355_);
lean_ctor_set(v___x_1356_, 3, v___x_1355_);
lean_ctor_set(v___x_1356_, 4, v___x_1354_);
lean_ctor_set(v___x_1356_, 5, v___x_1354_);
lean_ctor_set(v___x_1356_, 6, v___x_1354_);
lean_ctor_set(v___x_1356_, 7, v___x_1354_);
lean_ctor_set(v___x_1356_, 8, v___x_1354_);
lean_ctor_set(v___x_1356_, 9, v___x_1354_);
lean_ctor_set(v___x_1356_, 10, v___x_1354_);
return v___x_1356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(lean_object* v_msg_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_ref_1363_; uint32_t v_idx_1364_; lean_object* v_env_1365_; lean_object* v___x_1366_; lean_object* v___y_1367_; uint8_t v___y_1368_; 
v_ref_1363_ = lean_ctor_get(v___y_1360_, 2);
v_idx_1364_ = 0;
v_env_1365_ = lean_st_ref_get_field(v___y_1361_, v_idx_1364_);
v___x_1366_ = lean_st_ref_get(v___y_1359_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_1358_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (v___y_1368_ == 0)
{
lean_object* v_lctx_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1383_; 
v_lctx_1369_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1383_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1383_ == 0)
{
lean_object* v_unused_1384_; 
v_unused_1384_ = lean_ctor_get(v___x_1366_, 1);
lean_dec(v_unused_1384_);
v___x_1371_ = v___x_1366_;
v_isShared_1372_ = v_isSharedCheck_1383_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_lctx_1369_);
lean_dec(v___x_1366_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1383_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
uint8_t v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1379_; 
v___x_1373_ = lean_unbox(v___y_1367_);
lean_dec(v___y_1367_);
v___x_1374_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1369_, v___x_1373_);
lean_dec_ref(v_lctx_1369_);
v___x_1375_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1360_);
v___x_1376_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2);
v___x_1377_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1377_, 0, v_env_1365_);
lean_ctor_set(v___x_1377_, 1, v___x_1376_);
lean_ctor_set(v___x_1377_, 2, v___x_1374_);
lean_ctor_set(v___x_1377_, 3, v___x_1375_);
if (v_isShared_1372_ == 0)
{
lean_ctor_set_tag(v___x_1371_, 4);
lean_ctor_set(v___x_1371_, 1, v_msg_1357_);
lean_ctor_set(v___x_1371_, 0, v___x_1377_);
v___x_1379_ = v___x_1371_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1377_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v_msg_1357_);
v___x_1379_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1380_; uint8_t v_tag_1381_; 
lean_inc(v_ref_1363_);
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v_ref_1363_);
lean_ctor_set(v___x_1380_, 1, v___x_1379_);
v_tag_1381_ = 1;
struct lean_results_1 _res = {v___x_1380_, v_tag_1381_};
return _res;
}
}
}
else
{
uint8_t v_tag_1385_; 
lean_dec(v___x_1366_);
lean_dec_ref(v_env_1365_);
lean_dec_ref(v_msg_1357_);
v_tag_1385_ = 1;
struct lean_results_1 _res = {v___y_1367_, v_tag_1385_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___boxed(lean_object* v_msg_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v_res_1392_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v_msg_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(lean_object* v_as_1393_, size_t v_i_1394_, size_t v_stop_1395_, lean_object* v_b_1396_, lean_object* v___y_1397_){
_start:
{
lean_object* v_a_1400_; uint8_t v___x_1405_; 
v___x_1405_ = lean_usize_dec_eq(v_i_1394_, v_stop_1395_);
if (v___x_1405_ == 0)
{
lean_object* v___x_1406_; lean_object* v_snd_1407_; uint8_t v___x_1408_; 
v___x_1406_ = lean_array_uget_borrowed(v_as_1393_, v_i_1394_);
v_snd_1407_ = lean_ctor_get(v___x_1406_, 1);
v___x_1408_ = lean_unbox(v_snd_1407_);
if (v___x_1408_ == 0)
{
v_a_1400_ = v_b_1396_;
goto v___jp_1399_;
}
else
{
lean_object* v_fst_1409_; lean_object* v___y_1410_; uint8_t v___y_1411_; 
v_fst_1409_ = lean_ctor_get(v___x_1406_, 0);
lean_inc(v_fst_1409_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_fst_1409_, v___y_1397_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
if (v___y_1411_ == 0)
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_array_push(v_b_1396_, v___y_1410_);
v_a_1400_ = v___x_1412_;
goto v___jp_1399_;
}
else
{
uint8_t v_tag_1413_; 
lean_dec_ref(v_b_1396_);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v___y_1410_, v_tag_1413_};
return _res;
}
}
}
else
{
uint8_t v_tag_1414_; 
v_tag_1414_ = 0;
struct lean_results_1 _res = {v_b_1396_, v_tag_1414_};
return _res;
}
v___jp_1399_:
{
size_t v___x_1401_; size_t v___x_1402_; 
v___x_1401_ = ((size_t)1ULL);
v___x_1402_ = lean_usize_add(v_i_1394_, v___x_1401_);
v_i_1394_ = v___x_1402_;
v_b_1396_ = v_a_1400_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg___boxed(lean_object* v_as_1415_, lean_object* v_i_1416_, lean_object* v_stop_1417_, lean_object* v_b_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
size_t v_i_boxed_1421_; size_t v_stop_boxed_1422_; lean_object* v_res_1423_; 
v_i_boxed_1421_ = lean_unbox_usize(v_i_1416_);
lean_dec(v_i_1416_);
v_stop_boxed_1422_ = lean_unbox_usize(v_stop_1417_);
lean_dec(v_stop_1417_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(v_as_1415_, v_i_boxed_1421_, v_stop_boxed_1422_, v_b_1418_, v___y_1419_);
v_res_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1423_, 0, _res.v0);
}
lean_dec(v___y_1419_);
lean_dec_ref(v_as_1415_);
return v_res_1423_;
}
}
static lean_object* _init_l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0(void){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Array_instInhabited___redArg();
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17(lean_object* v_msg_1425_){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = lean_obj_once(&l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0, &l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0_once, _init_l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0);
v___x_1427_ = lean_panic_fn_borrowed(v___x_1426_, v_msg_1425_);
return v___x_1427_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3(void){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1431_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__2));
v___x_1432_ = lean_unsigned_to_nat(11u);
v___x_1433_ = lean_unsigned_to_nat(163u);
v___x_1434_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__1));
v___x_1435_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__0));
v___x_1436_ = l_mkPanicMessageWithDecl(v___x_1435_, v___x_1434_, v___x_1433_, v___x_1432_, v___x_1431_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(lean_object* v_a_1437_, lean_object* v_x_1438_){
_start:
{
if (!lean_is_scalar(v_x_1438_))
{
lean_object* v_key_1441_; lean_object* v_value_1442_; lean_object* v_tail_1443_; uint8_t v___x_1444_; 
v_key_1441_ = lean_ctor_get(v_x_1438_, 0);
v_value_1442_ = lean_ctor_get(v_x_1438_, 1);
v_tail_1443_ = lean_ctor_get(v_x_1438_, 2);
v___x_1444_ = l_Lean_instBEqFVarId_beq(v_key_1441_, v_a_1437_);
if (v___x_1444_ == 0)
{
v_x_1438_ = v_tail_1443_;
goto _start;
}
else
{
lean_inc(v_value_1442_);
return v_value_1442_;
}
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1439_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3);
v___x_1440_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17(v___x_1439_);
return v___x_1440_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___boxed(lean_object* v_a_1446_, lean_object* v_x_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(v_a_1446_, v_x_1447_);
lean_dec(v_x_1447_);
lean_dec(v_a_1446_);
return v_res_1448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(lean_object* v_m_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v_buckets_1451_; lean_object* v___x_1452_; uint64_t v___x_1453_; uint64_t v___x_1454_; uint64_t v___x_1455_; uint64_t v_fold_1456_; uint64_t v___x_1457_; uint64_t v___x_1458_; uint64_t v___x_1459_; size_t v___x_1460_; size_t v___x_1461_; size_t v___x_1462_; size_t v___x_1463_; size_t v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v_buckets_1451_ = lean_ctor_get(v_m_1449_, 1);
v___x_1452_ = lean_array_get_size(v_buckets_1451_);
v___x_1453_ = l_Lean_instHashableFVarId_hash(v_a_1450_);
v___x_1454_ = 32ULL;
v___x_1455_ = lean_uint64_shift_right(v___x_1453_, v___x_1454_);
v_fold_1456_ = lean_uint64_xor(v___x_1453_, v___x_1455_);
v___x_1457_ = 16ULL;
v___x_1458_ = lean_uint64_shift_right(v_fold_1456_, v___x_1457_);
v___x_1459_ = lean_uint64_xor(v_fold_1456_, v___x_1458_);
v___x_1460_ = lean_uint64_to_usize(v___x_1459_);
v___x_1461_ = lean_usize_of_nat(v___x_1452_);
v___x_1462_ = ((size_t)1ULL);
v___x_1463_ = lean_usize_sub(v___x_1461_, v___x_1462_);
v___x_1464_ = lean_usize_land(v___x_1460_, v___x_1463_);
v___x_1465_ = lean_array_uget_borrowed(v_buckets_1451_, v___x_1464_);
v___x_1466_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(v_a_1450_, v___x_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5___boxed(lean_object* v_m_1467_, lean_object* v_a_1468_){
_start:
{
lean_object* v_res_1469_; 
v_res_1469_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(v_m_1467_, v_a_1468_);
lean_dec(v_a_1468_);
lean_dec_ref(v_m_1467_);
return v_res_1469_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(size_t v_sz_1470_, size_t v_i_1471_, lean_object* v_bs_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
uint8_t v___x_1478_; 
v___x_1478_ = lean_usize_dec_lt(v_i_1471_, v_sz_1470_);
if (v___x_1478_ == 0)
{
uint8_t v_tag_1479_; 
v_tag_1479_ = 0;
struct lean_results_1 _res = {v_bs_1472_, v_tag_1479_};
return _res;
}
else
{
lean_object* v_v_1480_; lean_object* v___x_1481_; lean_object* v_bs_x27_1482_; lean_object* v___y_1483_; uint8_t v___y_1484_; 
v_v_1480_ = lean_array_uget(v_bs_1472_, v_i_1471_);
v___x_1481_ = lean_unsigned_to_nat(0u);
v_bs_x27_1482_ = lean_array_uset(v_bs_1472_, v_i_1471_, v___x_1481_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg(v_v_1480_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
size_t v___x_1485_; size_t v___x_1486_; lean_object* v___x_1487_; 
v___x_1485_ = ((size_t)1ULL);
v___x_1486_ = lean_usize_add(v_i_1471_, v___x_1485_);
v___x_1487_ = lean_array_uset(v_bs_x27_1482_, v_i_1471_, v___y_1483_);
v_i_1471_ = v___x_1486_;
v_bs_1472_ = v___x_1487_;
goto _start;
}
else
{
uint8_t v_tag_1490_; 
lean_dec_ref(v_bs_x27_1482_);
v_tag_1490_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1490_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg___boxed(lean_object* v_sz_1491_, lean_object* v_i_1492_, lean_object* v_bs_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
size_t v_sz_boxed_1499_; size_t v_i_boxed_1500_; lean_object* v_res_1501_; 
v_sz_boxed_1499_ = lean_unbox_usize(v_sz_1491_);
lean_dec(v_sz_1491_);
v_i_boxed_1500_ = lean_unbox_usize(v_i_1492_);
lean_dec(v_i_1492_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_boxed_1499_, v_i_boxed_1500_, v_bs_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
v_res_1501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1501_, 0, _res.v0);
}
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
lean_dec(v___y_1494_);
return v_res_1501_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2(void){
_start:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1504_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__1));
v___x_1505_ = lean_unsigned_to_nat(12u);
v___x_1506_ = lean_unsigned_to_nat(188u);
v___x_1507_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0));
v___x_1508_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_1509_ = l_mkPanicMessageWithDecl(v___x_1508_, v___x_1507_, v___x_1506_, v___x_1505_, v___x_1504_);
return v___x_1509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(lean_object* v_k_1510_, lean_object* v_decl_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v___x_1518_; lean_object* v_lctx_1519_; lean_object* v_nextIdx_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1534_; 
v___x_1518_ = lean_st_ref_take(v_a_1514_);
v_lctx_1519_ = lean_ctor_get(v___x_1518_, 0);
v_nextIdx_1520_ = lean_ctor_get(v___x_1518_, 1);
v_isSharedCheck_1534_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1534_ == 0)
{
v___x_1522_ = v___x_1518_;
v_isShared_1523_ = v_isSharedCheck_1534_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_nextIdx_1520_);
lean_inc(v_lctx_1519_);
lean_dec(v___x_1518_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1534_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
uint8_t v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1527_; 
v___x_1524_ = 1;
lean_inc_ref(v_decl_1511_);
v___x_1525_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1524_, v_lctx_1519_, v_decl_1511_);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 0, v___x_1525_);
v___x_1527_ = v___x_1522_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1525_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_nextIdx_1520_);
v___x_1527_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
lean_object* v___x_1528_; lean_object* v___y_1529_; uint8_t v___y_1530_; 
v___x_1528_ = lean_st_ref_put(v_a_1514_, v___x_1527_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1510_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_);
v___y_1529_ = _res.v0;
v___y_1530_ = _res.v1;
}
if (v___y_1530_ == 0)
{
lean_object* v___x_1531_; uint8_t v_tag_1532_; 
v___x_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1531_, 0, v_decl_1511_);
lean_ctor_set(v___x_1531_, 1, v___y_1529_);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___x_1531_, v_tag_1532_};
return _res;
}
else
{
lean_dec_ref(v_decl_1511_);
struct lean_results_1 _res = {v___y_1529_, v___y_1530_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(lean_object* v_k_1535_, lean_object* v_fvarId_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v_subst_1545_; lean_object* v_jpParamMask_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1557_; 
v___x_1543_ = lean_box(0);
v___x_1544_ = lean_st_ref_take(v_a_1537_);
v_subst_1545_ = lean_ctor_get(v___x_1544_, 0);
v_jpParamMask_1546_ = lean_ctor_get(v___x_1544_, 1);
v_isSharedCheck_1557_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1548_ = v___x_1544_;
v_isShared_1549_ = v_isSharedCheck_1557_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_jpParamMask_1546_);
lean_inc(v_subst_1545_);
lean_dec(v___x_1544_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1557_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1550_; lean_object* v___x_1552_; 
v___x_1550_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1545_, v_fvarId_1536_, v___x_1543_);
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 0, v___x_1550_);
v___x_1552_ = v___x_1548_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_jpParamMask_1546_);
v___x_1552_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1553_; 
v___x_1553_ = lean_st_ref_put(v_a_1537_, v___x_1552_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1535_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(lean_object* v_decl_1559_, lean_object* v_k_1560_, lean_object* v_name_1561_, lean_object* v_numParams_1562_, lean_object* v_args_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_){
_start:
{
lean_object* v_fvarId_1570_; lean_object* v_binderName_1571_; lean_object* v_type_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1614_; 
v_fvarId_1570_ = lean_ctor_get(v_decl_1559_, 0);
v_binderName_1571_ = lean_ctor_get(v_decl_1559_, 1);
v_type_1572_ = lean_ctor_get(v_decl_1559_, 2);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_decl_1559_);
if (v_isSharedCheck_1614_ == 0)
{
lean_object* v_unused_1615_; 
v_unused_1615_ = lean_ctor_get(v_decl_1559_, 3);
lean_dec(v_unused_1615_);
v___x_1574_ = v_decl_1559_;
v_isShared_1575_ = v_isSharedCheck_1614_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_type_1572_);
lean_inc(v_binderName_1571_);
lean_inc(v_fvarId_1570_);
lean_dec(v_decl_1559_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1614_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___y_1576_; uint8_t v___y_1577_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1572_, v_a_1567_, v_a_1568_);
v___y_1576_ = _res.v0;
v___y_1577_ = _res.v1;
}
if (v___y_1577_ == 0)
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___y_1588_; uint8_t v___y_1589_; 
v___x_1578_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v___y_1576_);
lean_dec(v___y_1576_);
v___x_1579_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1562_);
v___x_1580_ = l_Array_extract___redArg(v_args_1563_, v___x_1579_, v_numParams_1562_);
v___x_1581_ = lean_array_get_size(v_args_1563_);
v___x_1582_ = l_Array_extract___redArg(v_args_1563_, v_numParams_1562_, v___x_1581_);
v___x_1583_ = 1;
v___x_1584_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___closed__0));
lean_inc(v_binderName_1571_);
v___x_1585_ = l_Lean_Name_str___override(v_binderName_1571_, v___x_1584_);
v___x_1586_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_1587_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1587_, 0, v_name_1561_);
lean_ctor_set(v___x_1587_, 1, v___x_1580_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1583_, v___x_1585_, v___x_1586_, v___x_1587_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
v___y_1588_ = _res.v0;
v___y_1589_ = _res.v1;
}
if (v___y_1589_ == 0)
{
lean_object* v_fvarId_1590_; lean_object* v___x_1591_; lean_object* v___x_1593_; 
v_fvarId_1590_ = lean_ctor_get(v___y_1588_, 0);
lean_inc(v_fvarId_1590_);
v___x_1591_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1591_, 0, v_fvarId_1590_);
lean_ctor_set(v___x_1591_, 1, v___x_1582_);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 3, v___x_1591_);
lean_ctor_set(v___x_1574_, 2, v___x_1578_);
v___x_1593_ = v___x_1574_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v_fvarId_1570_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_binderName_1571_);
lean_ctor_set(v_reuseFailAlloc_1611_, 2, v___x_1578_);
lean_ctor_set(v_reuseFailAlloc_1611_, 3, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
lean_object* v___x_1594_; lean_object* v_lctx_1595_; lean_object* v_nextIdx_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1610_; 
v___x_1594_ = lean_st_ref_take(v_a_1566_);
v_lctx_1595_ = lean_ctor_get(v___x_1594_, 0);
v_nextIdx_1596_ = lean_ctor_get(v___x_1594_, 1);
v_isSharedCheck_1610_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1598_ = v___x_1594_;
v_isShared_1599_ = v_isSharedCheck_1610_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_nextIdx_1596_);
lean_inc(v_lctx_1595_);
lean_dec(v___x_1594_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1610_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_inc_ref(v___x_1593_);
v___x_1600_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1583_, v_lctx_1595_, v___x_1593_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 0, v___x_1600_);
v___x_1602_ = v___x_1598_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_nextIdx_1596_);
v___x_1602_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1603_; lean_object* v___y_1604_; uint8_t v___y_1605_; 
v___x_1603_ = lean_st_ref_put(v_a_1566_, v___x_1602_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1560_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v_tag_1608_; 
v___x_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1593_);
lean_ctor_set(v___x_1606_, 1, v___y_1604_);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v___y_1588_);
lean_ctor_set(v___x_1607_, 1, v___x_1606_);
v_tag_1608_ = 0;
struct lean_results_1 _res = {v___x_1607_, v_tag_1608_};
return _res;
}
else
{
lean_dec_ref(v___x_1593_);
lean_dec(v___y_1588_);
struct lean_results_1 _res = {v___y_1604_, v___y_1605_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1612_; 
lean_dec_ref(v___x_1582_);
lean_dec_ref(v___x_1578_);
lean_del_object(v___x_1574_);
lean_dec(v_binderName_1571_);
lean_dec(v_fvarId_1570_);
lean_dec_ref(v_k_1560_);
v_tag_1612_ = 1;
struct lean_results_1 _res = {v___y_1588_, v_tag_1612_};
return _res;
}
}
else
{
uint8_t v_tag_1613_; 
lean_del_object(v___x_1574_);
lean_dec(v_binderName_1571_);
lean_dec(v_fvarId_1570_);
lean_dec(v_numParams_1562_);
lean_dec(v_name_1561_);
lean_dec_ref(v_k_1560_);
v_tag_1613_ = 1;
struct lean_results_1 _res = {v___y_1576_, v_tag_1613_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(lean_object* v_decl_1616_, lean_object* v_k_1617_, lean_object* v_name_1618_, lean_object* v_args_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_){
_start:
{
lean_object* v_fvarId_1626_; lean_object* v_binderName_1627_; lean_object* v_type_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1641_; 
v_fvarId_1626_ = lean_ctor_get(v_decl_1616_, 0);
v_binderName_1627_ = lean_ctor_get(v_decl_1616_, 1);
v_type_1628_ = lean_ctor_get(v_decl_1616_, 2);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_decl_1616_);
if (v_isSharedCheck_1641_ == 0)
{
lean_object* v_unused_1642_; 
v_unused_1642_ = lean_ctor_get(v_decl_1616_, 3);
lean_dec(v_unused_1642_);
v___x_1630_ = v_decl_1616_;
v_isShared_1631_ = v_isSharedCheck_1641_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_type_1628_);
lean_inc(v_binderName_1627_);
lean_inc(v_fvarId_1626_);
lean_dec(v_decl_1616_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1641_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___y_1632_; uint8_t v___y_1633_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1628_, v_a_1623_, v_a_1624_);
v___y_1632_ = _res.v0;
v___y_1633_ = _res.v1;
}
if (v___y_1633_ == 0)
{
lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1634_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1634_, 0, v_name_1618_);
lean_ctor_set(v___x_1634_, 1, v_args_1619_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 3, v___x_1634_);
lean_ctor_set(v___x_1630_, 2, v___y_1632_);
v___x_1636_ = v___x_1630_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_fvarId_1626_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v_binderName_1627_);
lean_ctor_set(v_reuseFailAlloc_1639_, 2, v___y_1632_);
lean_ctor_set(v_reuseFailAlloc_1639_, 3, v___x_1634_);
v___x_1636_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1617_, v___x_1636_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_);
}
}
else
{
uint8_t v_tag_1640_; 
lean_del_object(v___x_1630_);
lean_dec(v_binderName_1627_);
lean_dec(v_fvarId_1626_);
lean_dec_ref(v_args_1619_);
lean_dec(v_name_1618_);
lean_dec_ref(v_k_1617_);
v_tag_1640_ = 1;
struct lean_results_1 _res = {v___y_1632_, v_tag_1640_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(lean_object* v_decl_1643_, lean_object* v_k_1644_, lean_object* v_name_1645_, lean_object* v_args_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_){
_start:
{
lean_object* v_fvarId_1653_; lean_object* v_binderName_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1665_; 
v_fvarId_1653_ = lean_ctor_get(v_decl_1643_, 0);
v_binderName_1654_ = lean_ctor_get(v_decl_1643_, 1);
v_isSharedCheck_1665_ = !lean_is_exclusive(v_decl_1643_);
if (v_isSharedCheck_1665_ == 0)
{
lean_object* v_unused_1666_; lean_object* v_unused_1667_; 
v_unused_1666_ = lean_ctor_get(v_decl_1643_, 3);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v_decl_1643_, 2);
lean_dec(v_unused_1667_);
v___x_1656_ = v_decl_1643_;
v_isShared_1657_ = v_isSharedCheck_1665_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_binderName_1654_);
lean_inc(v_fvarId_1653_);
lean_dec(v_decl_1643_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1665_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1661_; 
v___x_1658_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_1659_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v___x_1659_, 0, v_name_1645_);
lean_ctor_set(v___x_1659_, 1, v_args_1646_);
if (v_isShared_1657_ == 0)
{
lean_ctor_set(v___x_1656_, 3, v___x_1659_);
lean_ctor_set(v___x_1656_, 2, v___x_1658_);
v___x_1661_ = v___x_1656_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_fvarId_1653_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v_binderName_1654_);
lean_ctor_set(v_reuseFailAlloc_1664_, 2, v___x_1658_);
lean_ctor_set(v_reuseFailAlloc_1664_, 3, v___x_1659_);
v___x_1661_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1644_, v___x_1661_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(lean_object* v_decl_1668_, lean_object* v_k_1669_, lean_object* v_name_1670_, lean_object* v_numParams_1671_, lean_object* v_args_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_){
_start:
{
lean_object* v_numArgs_1679_; uint8_t v___x_1680_; 
v_numArgs_1679_ = lean_array_get_size(v_args_1672_);
v___x_1680_ = lean_nat_dec_lt(v_numArgs_1679_, v_numParams_1671_);
if (v___x_1680_ == 0)
{
uint8_t v___x_1681_; 
v___x_1681_ = lean_nat_dec_eq(v_numArgs_1679_, v_numParams_1671_);
if (v___x_1681_ == 0)
{
lean_object* v___y_1682_; uint8_t v___y_1683_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(v_decl_1668_, v_k_1669_, v_name_1670_, v_numParams_1671_, v_args_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_);
v___y_1682_ = _res.v0;
v___y_1683_ = _res.v1;
}
lean_dec_ref(v_args_1672_);
struct lean_results_1 _res = {v___y_1682_, v___y_1683_};
return _res;
}
else
{
lean_dec(v_numParams_1671_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(v_decl_1668_, v_k_1669_, v_name_1670_, v_args_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_);
}
}
else
{
lean_dec(v_numParams_1671_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(v_decl_1668_, v_k_1669_, v_name_1670_, v_args_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_);
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4(void){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1689_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__3));
v___x_1690_ = lean_unsigned_to_nat(14u);
v___x_1691_ = lean_unsigned_to_nat(260u);
v___x_1692_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0));
v___x_1693_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_1694_ = l_mkPanicMessageWithDecl(v___x_1693_, v___x_1692_, v___x_1691_, v___x_1690_, v___x_1689_);
return v___x_1694_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9(void){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; 
v___x_1701_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__2);
v___x_1702_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1702_, 0, v___x_1701_);
return v___x_1702_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(lean_object* v_decl_1711_, lean_object* v_k_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_){
_start:
{
lean_object* v___y_1720_; lean_object* v___y_1721_; lean_object* v___y_1722_; lean_object* v___y_1723_; lean_object* v___y_1724_; lean_object* v_fvarId_1728_; lean_object* v_binderName_1729_; lean_object* v_type_1730_; lean_object* v_value_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; uint8_t v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v_subst_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_2145_; 
v_fvarId_1728_ = lean_ctor_get(v_decl_1711_, 0);
v_binderName_1729_ = lean_ctor_get(v_decl_1711_, 1);
v_type_1730_ = lean_ctor_get(v_decl_1711_, 2);
v_value_1731_ = lean_ctor_get(v_decl_1711_, 3);
v___x_1732_ = lean_box(0);
v___x_1733_ = 0;
v___x_1734_ = 1;
v___x_1735_ = lean_box(0);
v___x_1736_ = lean_st_ref_get(v_a_1713_);
v_subst_1737_ = lean_ctor_get(v___x_1736_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_2145_ == 0)
{
lean_object* v_unused_2146_; 
v_unused_2146_ = lean_ctor_get(v___x_1736_, 1);
lean_dec(v_unused_2146_);
v___x_1739_ = v___x_1736_;
v_isShared_1740_ = v_isSharedCheck_2145_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_subst_1737_);
lean_dec(v___x_1736_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_2145_;
goto v_resetjp_1738_;
}
v___jp_1719_:
{
lean_object* v___x_1725_; 
v___x_1725_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_1725_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
}
v_resetjp_1738_:
{
lean_object* v___x_1741_; 
lean_inc(v_value_1731_);
v___x_1741_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v___x_1733_, v_subst_1737_, v_value_1731_, v___x_1734_);
lean_dec_ref(v_subst_1737_);
switch(lean_obj_tag(v___x_1741_))
{
case 0:
{
lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1759_; 
lean_inc(v_binderName_1729_);
lean_inc(v_fvarId_1728_);
lean_del_object(v___x_1739_);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_decl_1711_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; lean_object* v_unused_1761_; lean_object* v_unused_1762_; lean_object* v_unused_1763_; 
v_unused_1760_ = lean_ctor_get(v_decl_1711_, 3);
lean_dec(v_unused_1760_);
v_unused_1761_ = lean_ctor_get(v_decl_1711_, 2);
lean_dec(v_unused_1761_);
v_unused_1762_ = lean_ctor_get(v_decl_1711_, 1);
lean_dec(v_unused_1762_);
v_unused_1763_ = lean_ctor_get(v_decl_1711_, 0);
lean_dec(v_unused_1763_);
v___x_1743_ = v_decl_1711_;
v_isShared_1744_ = v_isSharedCheck_1759_;
goto v_resetjp_1742_;
}
else
{
lean_dec(v_decl_1711_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1759_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v_value_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1758_; 
v_value_1745_ = lean_ctor_get(v___x_1741_, 0);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1741_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1747_ = v___x_1741_;
v_isShared_1748_ = v_isSharedCheck_1758_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_value_1745_);
lean_dec(v___x_1741_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1758_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1751_; 
v___x_1749_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(v_value_1745_);
if (v_isShared_1748_ == 0)
{
v___x_1751_ = v___x_1747_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_value_1745_);
v___x_1751_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
lean_object* v___x_1753_; 
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 3, v___x_1751_);
lean_ctor_set(v___x_1743_, 2, v___x_1749_);
v___x_1753_ = v___x_1743_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v_fvarId_1728_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_binderName_1729_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v___x_1751_);
v___x_1753_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1712_, v___x_1753_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
case 1:
{
lean_inc(v_fvarId_1728_);
lean_del_object(v___x_1739_);
lean_dec_ref(v_decl_1711_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(v_k_1712_, v_fvarId_1728_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
case 2:
{
lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1865_; 
lean_inc_ref(v_type_1730_);
lean_inc(v_binderName_1729_);
lean_inc(v_fvarId_1728_);
lean_del_object(v___x_1739_);
v_isSharedCheck_1865_ = !lean_is_exclusive(v_decl_1711_);
if (v_isSharedCheck_1865_ == 0)
{
lean_object* v_unused_1866_; lean_object* v_unused_1867_; lean_object* v_unused_1868_; lean_object* v_unused_1869_; 
v_unused_1866_ = lean_ctor_get(v_decl_1711_, 3);
lean_dec(v_unused_1866_);
v_unused_1867_ = lean_ctor_get(v_decl_1711_, 2);
lean_dec(v_unused_1867_);
v_unused_1868_ = lean_ctor_get(v_decl_1711_, 1);
lean_dec(v_unused_1868_);
v_unused_1869_ = lean_ctor_get(v_decl_1711_, 0);
lean_dec(v_unused_1869_);
v___x_1767_ = v_decl_1711_;
v_isShared_1768_ = v_isSharedCheck_1865_;
goto v_resetjp_1766_;
}
else
{
lean_dec(v_decl_1711_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1865_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v_typeName_1769_; lean_object* v_idx_1770_; lean_object* v_struct_1771_; lean_object* v___y_1772_; uint8_t v___y_1773_; 
v_typeName_1769_ = lean_ctor_get(v___x_1741_, 0);
lean_inc_n(v_typeName_1769_, 2);
v_idx_1770_ = lean_ctor_get(v___x_1741_, 1);
lean_inc(v_idx_1770_);
v_struct_1771_ = lean_ctor_get(v___x_1741_, 2);
lean_inc(v_struct_1771_);
lean_dec_ref_known(v___x_1741_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_typeName_1769_, v_a_1716_, v_a_1717_);
v___y_1772_ = _res.v0;
v___y_1773_ = _res.v1;
}
if (v___y_1773_ == 0)
{
if (lean_obj_tag(v___y_1772_) == 1)
{
lean_object* v_val_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1811_; 
lean_dec(v_typeName_1769_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
v_val_1774_ = lean_ctor_get(v___y_1772_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v___y_1772_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1776_ = v___y_1772_;
v_isShared_1777_ = v_isSharedCheck_1811_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_val_1774_);
lean_dec(v___y_1772_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1811_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v_fieldIdx_1778_; uint8_t v___x_1779_; 
v_fieldIdx_1778_ = lean_ctor_get(v_val_1774_, 2);
lean_inc(v_fieldIdx_1778_);
lean_dec(v_val_1774_);
v___x_1779_ = lean_nat_dec_eq(v_fieldIdx_1778_, v_idx_1770_);
lean_dec(v_idx_1770_);
lean_dec(v_fieldIdx_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; lean_object* v_subst_1781_; lean_object* v_jpParamMask_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1793_; 
lean_del_object(v___x_1776_);
lean_dec(v_struct_1771_);
v___x_1780_ = lean_st_ref_take(v_a_1713_);
v_subst_1781_ = lean_ctor_get(v___x_1780_, 0);
v_jpParamMask_1782_ = lean_ctor_get(v___x_1780_, 1);
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1780_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1784_ = v___x_1780_;
v_isShared_1785_ = v_isSharedCheck_1793_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_jpParamMask_1782_);
lean_inc(v_subst_1781_);
lean_dec(v___x_1780_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1793_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v___x_1786_; lean_object* v___x_1788_; 
v___x_1786_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1781_, v_fvarId_1728_, v___x_1735_);
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 0, v___x_1786_);
v___x_1788_ = v___x_1784_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1786_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_jpParamMask_1782_);
v___x_1788_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
lean_object* v___x_1789_; 
v___x_1789_ = lean_st_ref_put(v_a_1713_, v___x_1788_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
else
{
lean_object* v___x_1795_; 
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 0, v_struct_1771_);
v___x_1795_ = v___x_1776_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_struct_1771_);
v___x_1795_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
lean_object* v___x_1796_; lean_object* v_subst_1797_; lean_object* v_jpParamMask_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1809_; 
v___x_1796_ = lean_st_ref_take(v_a_1713_);
v_subst_1797_ = lean_ctor_get(v___x_1796_, 0);
v_jpParamMask_1798_ = lean_ctor_get(v___x_1796_, 1);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1800_ = v___x_1796_;
v_isShared_1801_ = v_isSharedCheck_1809_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_jpParamMask_1798_);
lean_inc(v_subst_1797_);
lean_dec(v___x_1796_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1809_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1802_; lean_object* v___x_1804_; 
v___x_1802_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1797_, v_fvarId_1728_, v___x_1795_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 0, v___x_1802_);
v___x_1804_ = v___x_1800_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1808_, 1, v_jpParamMask_1798_);
v___x_1804_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1805_; 
v___x_1805_ = lean_st_ref_put(v_a_1713_, v___x_1804_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
}
else
{
uint32_t v_idx_1812_; lean_object* v_subst_1813_; lean_object* v___x_1814_; 
lean_dec(v___y_1772_);
v_idx_1812_ = 0;
v_subst_1813_ = lean_st_ref_get_field(v_a_1713_, v_idx_1812_);
v___x_1814_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1813_, v_struct_1771_, v___x_1734_);
lean_dec_ref(v_subst_1813_);
if (!lean_is_scalar(v___x_1814_))
{
lean_object* v_fvarId_1815_; uint32_t v_idx_1816_; lean_object* v_env_1817_; uint8_t v___x_1818_; lean_object* v___x_1819_; 
v_fvarId_1815_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_fvarId_1815_);
lean_dec_ref_known(v___x_1814_, 1);
v_idx_1816_ = 0;
v_env_1817_ = lean_st_ref_get_field(v_a_1717_, v_idx_1816_);
v___x_1818_ = 0;
v___x_1819_ = l_Lean_Environment_find_x3f(v_env_1817_, v_typeName_1769_, v___x_1818_);
lean_dec(v_typeName_1769_);
lean_dec_ref(v_env_1817_);
if (lean_obj_tag(v___x_1819_) == 1)
{
lean_object* v_val_1820_; 
v_val_1820_ = lean_ctor_get(v___x_1819_, 0);
lean_inc(v_val_1820_);
lean_dec_ref_known(v___x_1819_, 1);
if (lean_obj_tag(v_val_1820_) == 5)
{
lean_object* v_val_1821_; lean_object* v_ctors_1822_; 
v_val_1821_ = lean_ctor_get(v_val_1820_, 0);
lean_inc_ref(v_val_1821_);
lean_dec_ref_known(v_val_1820_, 1);
v_ctors_1822_ = lean_ctor_get(v_val_1821_, 4);
lean_inc(v_ctors_1822_);
lean_dec_ref(v_val_1821_);
if (lean_obj_tag(v_ctors_1822_) == 1)
{
lean_object* v_tail_1823_; 
v_tail_1823_ = lean_ctor_get(v_ctors_1822_, 1);
if (lean_obj_tag(v_tail_1823_) == 0)
{
lean_object* v_head_1824_; lean_object* v___y_1825_; uint8_t v___y_1826_; 
v_head_1824_ = lean_ctor_get(v_ctors_1822_, 0);
lean_inc(v_head_1824_);
lean_dec_ref_known(v_ctors_1822_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_head_1824_, v_a_1716_, v_a_1717_);
v___y_1825_ = _res.v0;
v___y_1826_ = _res.v1;
}
if (v___y_1826_ == 0)
{
lean_object* v_ctorInfo_1827_; lean_object* v_fieldInfo_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___y_1831_; uint8_t v___y_1832_; 
v_ctorInfo_1827_ = lean_ctor_get(v___y_1825_, 0);
lean_inc_ref(v_ctorInfo_1827_);
v_fieldInfo_1828_ = lean_ctor_get(v___y_1825_, 1);
lean_inc_ref(v_fieldInfo_1828_);
lean_dec(v___y_1825_);
v___x_1829_ = lean_array_get(v___x_1732_, v_fieldInfo_1828_, v_idx_1770_);
lean_dec(v_idx_1770_);
lean_dec_ref(v_fieldInfo_1828_);
v___x_1830_ = l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(v___x_1829_);
lean_inc(v_fvarId_1815_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(v_fvarId_1815_, v___x_1830_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
lean_dec(v___x_1830_);
if (v___y_1832_ == 0)
{
lean_object* v___x_1833_; lean_object* v_fst_1834_; lean_object* v_snd_1835_; lean_object* v___y_1836_; uint8_t v___y_1837_; 
v___x_1833_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(v_fvarId_1815_, v___y_1831_, v_ctorInfo_1827_, v___x_1829_);
lean_dec_ref(v_ctorInfo_1827_);
v_fst_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_fst_1834_);
v_snd_1835_ = lean_ctor_get(v___x_1833_, 1);
lean_inc(v_snd_1835_);
lean_dec_ref(v___x_1833_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType(v_snd_1835_, v_type_1730_, v_a_1716_, v_a_1717_);
v___y_1836_ = _res.v0;
v___y_1837_ = _res.v1;
}
if (v___y_1837_ == 0)
{
if (lean_obj_tag(v_fst_1834_) == 1)
{
lean_dec(v___y_1836_);
lean_dec(v___y_1831_);
lean_del_object(v___x_1767_);
lean_dec(v_binderName_1729_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(v_k_1712_, v_fvarId_1728_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
else
{
lean_object* v___x_1841_; 
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 3, v_fst_1834_);
lean_ctor_set(v___x_1767_, 2, v___y_1836_);
v___x_1841_ = v___x_1767_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_fvarId_1728_);
lean_ctor_set(v_reuseFailAlloc_1846_, 1, v_binderName_1729_);
lean_ctor_set(v_reuseFailAlloc_1846_, 2, v___y_1836_);
lean_ctor_set(v_reuseFailAlloc_1846_, 3, v_fst_1834_);
v___x_1841_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
lean_object* v___y_1842_; uint8_t v___y_1843_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1712_, v___x_1841_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
if (v___y_1843_ == 0)
{
lean_object* v___x_1844_; uint8_t v_tag_1845_; 
v___x_1844_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v___y_1831_, v___y_1842_);
lean_dec(v___y_1831_);
v_tag_1845_ = 0;
struct lean_results_1 _res = {v___x_1844_, v_tag_1845_};
return _res;
}
else
{
lean_dec(v___y_1831_);
struct lean_results_1 _res = {v___y_1842_, v___y_1843_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1847_; 
lean_dec(v_fst_1834_);
lean_dec(v___y_1831_);
lean_del_object(v___x_1767_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v_tag_1847_ = 1;
struct lean_results_1 _res = {v___y_1836_, v_tag_1847_};
return _res;
}
}
else
{
uint8_t v_tag_1848_; 
lean_dec(v___x_1829_);
lean_dec_ref(v_ctorInfo_1827_);
lean_dec(v_fvarId_1815_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v_tag_1848_ = 1;
struct lean_results_1 _res = {v___y_1831_, v_tag_1848_};
return _res;
}
}
else
{
uint8_t v_tag_1849_; 
lean_dec(v_fvarId_1815_);
lean_dec(v_idx_1770_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v_tag_1849_ = 1;
struct lean_results_1 _res = {v___y_1825_, v_tag_1849_};
return _res;
}
}
else
{
lean_dec_ref_known(v_ctors_1822_, 2);
lean_dec(v_fvarId_1815_);
lean_dec(v_idx_1770_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v___y_1720_ = v_a_1713_;
v___y_1721_ = v_a_1714_;
v___y_1722_ = v_a_1715_;
v___y_1723_ = v_a_1716_;
v___y_1724_ = v_a_1717_;
goto v___jp_1719_;
}
}
else
{
lean_dec(v_ctors_1822_);
lean_dec(v_fvarId_1815_);
lean_dec(v_idx_1770_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v___y_1720_ = v_a_1713_;
v___y_1721_ = v_a_1714_;
v___y_1722_ = v_a_1715_;
v___y_1723_ = v_a_1716_;
v___y_1724_ = v_a_1717_;
goto v___jp_1719_;
}
}
else
{
lean_dec(v_val_1820_);
lean_dec(v_fvarId_1815_);
lean_dec(v_idx_1770_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v___y_1720_ = v_a_1713_;
v___y_1721_ = v_a_1714_;
v___y_1722_ = v_a_1715_;
v___y_1723_ = v_a_1716_;
v___y_1724_ = v_a_1717_;
goto v___jp_1719_;
}
}
else
{
lean_dec(v___x_1819_);
lean_dec(v_fvarId_1815_);
lean_dec(v_idx_1770_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v___y_1720_ = v_a_1713_;
v___y_1721_ = v_a_1714_;
v___y_1722_ = v_a_1715_;
v___y_1723_ = v_a_1716_;
v___y_1724_ = v_a_1717_;
goto v___jp_1719_;
}
}
else
{
lean_object* v___x_1850_; lean_object* v_subst_1851_; lean_object* v_jpParamMask_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1863_; 
lean_dec(v_idx_1770_);
lean_dec(v_typeName_1769_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
v___x_1850_ = lean_st_ref_take(v_a_1713_);
v_subst_1851_ = lean_ctor_get(v___x_1850_, 0);
v_jpParamMask_1852_ = lean_ctor_get(v___x_1850_, 1);
v_isSharedCheck_1863_ = !lean_is_exclusive(v___x_1850_);
if (v_isSharedCheck_1863_ == 0)
{
v___x_1854_ = v___x_1850_;
v_isShared_1855_ = v_isSharedCheck_1863_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_jpParamMask_1852_);
lean_inc(v_subst_1851_);
lean_dec(v___x_1850_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1863_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1856_; lean_object* v___x_1858_; 
v___x_1856_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1851_, v_fvarId_1728_, v___x_1735_);
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 0, v___x_1856_);
v___x_1858_ = v___x_1854_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v___x_1856_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v_jpParamMask_1852_);
v___x_1858_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
lean_object* v___x_1859_; 
v___x_1859_ = lean_st_ref_put(v_a_1713_, v___x_1858_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
else
{
uint8_t v_tag_1864_; 
lean_dec(v_struct_1771_);
lean_dec(v_idx_1770_);
lean_dec(v_typeName_1769_);
lean_del_object(v___x_1767_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v_tag_1864_ = 1;
struct lean_results_1 _res = {v___y_1772_, v_tag_1864_};
return _res;
}
}
}
case 3:
{
lean_object* v_declName_1870_; lean_object* v_args_1871_; size_t v_sz_1872_; size_t v___x_1873_; lean_object* v___y_1874_; uint8_t v___y_1875_; 
v_declName_1870_ = lean_ctor_get(v___x_1741_, 0);
lean_inc(v_declName_1870_);
v_args_1871_ = lean_ctor_get(v___x_1741_, 2);
lean_inc_ref_n(v_args_1871_, 2);
lean_dec_ref_known(v___x_1741_, 3);
v_sz_1872_ = lean_array_size(v_args_1871_);
v___x_1873_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_1872_, v___x_1873_, v_args_1871_, v_a_1713_);
v___y_1874_ = _res.v0;
v___y_1875_ = _res.v1;
}
if (v___y_1875_ == 0)
{
lean_object* v___y_1876_; uint8_t v___y_1877_; 
lean_inc(v_declName_1870_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_declName_1870_, v_a_1717_);
v___y_1876_ = _res.v0;
v___y_1877_ = _res.v1;
}
if (v___y_1877_ == 0)
{
if (lean_obj_tag(v___y_1876_) == 1)
{
lean_object* v_val_1878_; lean_object* v_params_1879_; lean_object* v___x_1880_; 
lean_dec_ref(v_args_1871_);
lean_del_object(v___x_1739_);
v_val_1878_ = lean_ctor_get(v___y_1876_, 0);
lean_inc(v_val_1878_);
lean_dec_ref_known(v___y_1876_, 1);
v_params_1879_ = lean_ctor_get(v_val_1878_, 3);
lean_inc_ref(v_params_1879_);
lean_dec(v_val_1878_);
v___x_1880_ = lean_array_get_size(v_params_1879_);
lean_dec_ref(v_params_1879_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(v_decl_1711_, v_k_1712_, v_declName_1870_, v___x_1880_, v___y_1874_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
else
{
lean_object* v___y_1883_; uint8_t v___y_1884_; 
lean_dec(v___y_1876_);
lean_inc(v_declName_1870_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(v_declName_1870_, v_a_1717_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
if (lean_obj_tag(v___y_1883_) == 1)
{
lean_object* v_val_1885_; lean_object* v_toSignature_1886_; lean_object* v_params_1887_; lean_object* v___x_1888_; 
lean_dec_ref(v_args_1871_);
lean_del_object(v___x_1739_);
v_val_1885_ = lean_ctor_get(v___y_1883_, 0);
lean_inc(v_val_1885_);
lean_dec_ref_known(v___y_1883_, 1);
v_toSignature_1886_ = lean_ctor_get(v_val_1885_, 0);
lean_inc_ref(v_toSignature_1886_);
lean_dec(v_val_1885_);
v_params_1887_ = lean_ctor_get(v_toSignature_1886_, 3);
lean_inc_ref(v_params_1887_);
lean_dec_ref(v_toSignature_1886_);
v___x_1888_ = lean_array_get_size(v_params_1887_);
lean_dec_ref(v_params_1887_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(v_decl_1711_, v_k_1712_, v_declName_1870_, v___x_1888_, v___y_1874_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
else
{
uint32_t v_idx_1891_; lean_object* v_env_1892_; uint8_t v___x_1893_; lean_object* v___x_1894_; 
lean_dec(v___y_1883_);
v_idx_1891_ = 0;
v_env_1892_ = lean_st_ref_get_field(v_a_1717_, v_idx_1891_);
v___x_1893_ = 0;
v___x_1894_ = l_Lean_Environment_find_x3f(v_env_1892_, v_declName_1870_, v___x_1893_);
lean_dec_ref(v_env_1892_);
if (!lean_is_scalar(v___x_1894_))
{
lean_object* v_val_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_2110_; 
v_val_1898_ = lean_ctor_get(v___x_1894_, 0);
v_isSharedCheck_2110_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_2110_ == 0)
{
v___x_1900_ = v___x_1894_;
v_isShared_1901_ = v_isSharedCheck_2110_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_val_1898_);
lean_dec(v___x_1894_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_2110_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
switch(lean_obj_tag(v_val_1898_))
{
case 0:
{
lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1920_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_val_1898_);
if (v_isSharedCheck_1920_ == 0)
{
lean_object* v_unused_1921_; 
v_unused_1921_ = lean_ctor_get(v_val_1898_, 0);
lean_dec(v_unused_1921_);
v___x_1903_ = v_val_1898_;
v_isShared_1904_ = v_isSharedCheck_1920_;
goto v_resetjp_1902_;
}
else
{
lean_dec(v_val_1898_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1920_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1908_; 
v___x_1905_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1906_ = l_Lean_Name_toString(v_declName_1870_, v___x_1734_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set_tag(v___x_1903_, 3);
lean_ctor_set(v___x_1903_, 0, v___x_1906_);
v___x_1908_ = v___x_1903_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___x_1906_);
v___x_1908_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
lean_object* v___x_1910_; 
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 5);
lean_ctor_set(v___x_1739_, 1, v___x_1908_);
lean_ctor_set(v___x_1739_, 0, v___x_1905_);
v___x_1910_ = v___x_1739_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v___x_1908_);
v___x_1910_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1911_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1912_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1912_);
v___x_1914_ = v___x_1900_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v___x_1912_);
v___x_1914_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1914_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
case 2:
{
lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1940_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_isSharedCheck_1940_ = !lean_is_exclusive(v_val_1898_);
if (v_isSharedCheck_1940_ == 0)
{
lean_object* v_unused_1941_; 
v_unused_1941_ = lean_ctor_get(v_val_1898_, 0);
lean_dec(v_unused_1941_);
v___x_1923_ = v_val_1898_;
v_isShared_1924_ = v_isSharedCheck_1940_;
goto v_resetjp_1922_;
}
else
{
lean_dec(v_val_1898_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1940_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1928_; 
v___x_1925_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1926_ = l_Lean_Name_toString(v_declName_1870_, v___x_1734_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set_tag(v___x_1923_, 3);
lean_ctor_set(v___x_1923_, 0, v___x_1926_);
v___x_1928_ = v___x_1923_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___x_1926_);
v___x_1928_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
lean_object* v___x_1930_; 
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 5);
lean_ctor_set(v___x_1739_, 1, v___x_1928_);
lean_ctor_set(v___x_1739_, 0, v___x_1925_);
v___x_1930_ = v___x_1739_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v___x_1925_);
lean_ctor_set(v_reuseFailAlloc_1938_, 1, v___x_1928_);
v___x_1930_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1931_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1930_);
lean_ctor_set(v___x_1932_, 1, v___x_1931_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1932_);
v___x_1934_ = v___x_1900_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1934_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
case 4:
{
lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1960_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_isSharedCheck_1960_ = !lean_is_exclusive(v_val_1898_);
if (v_isSharedCheck_1960_ == 0)
{
lean_object* v_unused_1961_; 
v_unused_1961_ = lean_ctor_get(v_val_1898_, 0);
lean_dec(v_unused_1961_);
v___x_1943_ = v_val_1898_;
v_isShared_1944_ = v_isSharedCheck_1960_;
goto v_resetjp_1942_;
}
else
{
lean_dec(v_val_1898_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1960_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1948_; 
v___x_1945_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1946_ = l_Lean_Name_toString(v_declName_1870_, v___x_1734_);
if (v_isShared_1944_ == 0)
{
lean_ctor_set_tag(v___x_1943_, 3);
lean_ctor_set(v___x_1943_, 0, v___x_1946_);
v___x_1948_ = v___x_1943_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v___x_1946_);
v___x_1948_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
lean_object* v___x_1950_; 
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 5);
lean_ctor_set(v___x_1739_, 1, v___x_1948_);
lean_ctor_set(v___x_1739_, 0, v___x_1945_);
v___x_1950_ = v___x_1739_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1945_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v___x_1948_);
v___x_1950_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1954_; 
v___x_1951_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1952_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1950_);
lean_ctor_set(v___x_1952_, 1, v___x_1951_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1952_);
v___x_1954_ = v___x_1900_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v___x_1952_);
v___x_1954_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1954_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
case 5:
{
lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1980_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_isSharedCheck_1980_ = !lean_is_exclusive(v_val_1898_);
if (v_isSharedCheck_1980_ == 0)
{
lean_object* v_unused_1981_; 
v_unused_1981_ = lean_ctor_get(v_val_1898_, 0);
lean_dec(v_unused_1981_);
v___x_1963_ = v_val_1898_;
v_isShared_1964_ = v_isSharedCheck_1980_;
goto v_resetjp_1962_;
}
else
{
lean_dec(v_val_1898_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1980_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1968_; 
v___x_1965_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1966_ = l_Lean_Name_toString(v_declName_1870_, v___x_1734_);
if (v_isShared_1964_ == 0)
{
lean_ctor_set_tag(v___x_1963_, 3);
lean_ctor_set(v___x_1963_, 0, v___x_1966_);
v___x_1968_ = v___x_1963_;
goto v_reusejp_1967_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v___x_1966_);
v___x_1968_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1967_;
}
v_reusejp_1967_:
{
lean_object* v___x_1970_; 
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 5);
lean_ctor_set(v___x_1739_, 1, v___x_1968_);
lean_ctor_set(v___x_1739_, 0, v___x_1965_);
v___x_1970_ = v___x_1739_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v___x_1968_);
v___x_1970_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1974_; 
v___x_1971_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1972_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1970_);
lean_ctor_set(v___x_1972_, 1, v___x_1971_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1972_);
v___x_1974_ = v___x_1900_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v___x_1972_);
v___x_1974_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1974_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
case 6:
{
lean_object* v_val_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_2087_; 
lean_del_object(v___x_1900_);
lean_del_object(v___x_1739_);
v_val_1982_ = lean_ctor_get(v_val_1898_, 0);
v_isSharedCheck_2087_ = !lean_is_exclusive(v_val_1898_);
if (v_isSharedCheck_2087_ == 0)
{
v___x_1984_ = v_val_1898_;
v_isShared_1985_ = v_isSharedCheck_2087_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_val_1982_);
lean_dec(v_val_1898_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_2087_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v_induct_1986_; lean_object* v_cidx_1987_; lean_object* v_numParams_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; 
v_induct_1986_ = lean_ctor_get(v_val_1982_, 1);
lean_inc_n(v_induct_1986_, 2);
v_cidx_1987_ = lean_ctor_get(v_val_1982_, 2);
lean_inc(v_cidx_1987_);
v_numParams_1988_ = lean_ctor_get(v_val_1982_, 3);
lean_inc(v_numParams_1988_);
lean_dec_ref(v_val_1982_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_induct_1986_, v_a_1716_, v_a_1717_);
v___y_1989_ = _res.v0;
v___y_1990_ = _res.v1;
}
if (v___y_1990_ == 0)
{
if (lean_obj_tag(v___y_1989_) == 1)
{
lean_object* v_val_1991_; lean_object* v_numParams_1992_; lean_object* v_fieldIdx_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v_subst_1997_; lean_object* v_jpParamMask_1998_; lean_object* v___x_2000_; uint8_t v_isShared_2001_; uint8_t v_isSharedCheck_2009_; 
lean_inc(v_fvarId_1728_);
lean_dec(v_numParams_1988_);
lean_dec(v_cidx_1987_);
lean_dec(v_induct_1986_);
lean_del_object(v___x_1984_);
lean_dec(v___y_1874_);
lean_dec(v_declName_1870_);
lean_dec_ref(v_decl_1711_);
v_val_1991_ = lean_ctor_get(v___y_1989_, 0);
lean_inc(v_val_1991_);
lean_dec_ref_known(v___y_1989_, 1);
v_numParams_1992_ = lean_ctor_get(v_val_1991_, 1);
lean_inc(v_numParams_1992_);
v_fieldIdx_1993_ = lean_ctor_get(v_val_1991_, 2);
lean_inc(v_fieldIdx_1993_);
lean_dec(v_val_1991_);
v___x_1994_ = lean_nat_add(v_numParams_1992_, v_fieldIdx_1993_);
lean_dec(v_fieldIdx_1993_);
lean_dec(v_numParams_1992_);
v___x_1995_ = lean_array_get(v___x_1735_, v_args_1871_, v___x_1994_);
lean_dec(v___x_1994_);
lean_dec_ref(v_args_1871_);
v___x_1996_ = lean_st_ref_take(v_a_1713_);
v_subst_1997_ = lean_ctor_get(v___x_1996_, 0);
v_jpParamMask_1998_ = lean_ctor_get(v___x_1996_, 1);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1996_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_2000_ = v___x_1996_;
v_isShared_2001_ = v_isSharedCheck_2009_;
goto v_resetjp_1999_;
}
else
{
lean_inc(v_jpParamMask_1998_);
lean_inc(v_subst_1997_);
lean_dec(v___x_1996_);
v___x_2000_ = lean_box(0);
v_isShared_2001_ = v_isSharedCheck_2009_;
goto v_resetjp_1999_;
}
v_resetjp_1999_:
{
lean_object* v___x_2002_; lean_object* v___x_2004_; 
v___x_2002_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1997_, v_fvarId_1728_, v___x_1995_);
if (v_isShared_2001_ == 0)
{
lean_ctor_set(v___x_2000_, 0, v___x_2002_);
v___x_2004_ = v___x_2000_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v___x_2002_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v_jpParamMask_1998_);
v___x_2004_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
lean_object* v___x_2005_; 
v___x_2005_ = lean_st_ref_put(v_a_1713_, v___x_2004_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
else
{
lean_object* v___y_2010_; uint8_t v___y_2011_; 
lean_dec(v___y_1989_);
lean_dec_ref(v_args_1871_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_nameToImpureType(v_induct_1986_, v_a_1716_, v_a_1717_);
v___y_2010_ = _res.v0;
v___y_2011_ = _res.v1;
}
if (v___y_2011_ == 0)
{
uint8_t v___x_2012_; 
v___x_2012_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v___y_2010_);
if (v___x_2012_ == 0)
{
lean_object* v___y_2013_; uint8_t v___y_2014_; 
lean_dec(v___y_2010_);
lean_dec(v_cidx_1987_);
lean_del_object(v___x_1984_);
lean_inc(v_declName_1870_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_declName_1870_, v_a_1716_, v_a_1717_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
if (v___y_2014_ == 0)
{
lean_object* v_ctorInfo_2015_; lean_object* v_fieldInfo_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2066_; 
v_ctorInfo_2015_ = lean_ctor_get(v___y_2013_, 0);
v_fieldInfo_2016_ = lean_ctor_get(v___y_2013_, 1);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___y_2013_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2018_ = v___y_2013_;
v_isShared_2019_ = v_isSharedCheck_2066_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_fieldInfo_2016_);
lean_inc(v_ctorInfo_2015_);
lean_dec(v___y_2013_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2066_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; uint8_t v___x_2024_; 
v___x_2020_ = lean_array_get_size(v___y_1874_);
v___x_2021_ = l_Array_extract___redArg(v___y_1874_, v_numParams_1988_, v___x_2020_);
lean_dec(v___y_1874_);
v___x_2022_ = lean_array_get_size(v___x_2021_);
v___x_2023_ = lean_array_get_size(v_fieldInfo_2016_);
v___x_2024_ = lean_nat_dec_eq(v___x_2022_, v___x_2023_);
if (v___x_2024_ == 0)
{
lean_object* v___x_2025_; uint8_t v_tag_2026_; 
lean_dec_ref(v___x_2021_);
lean_del_object(v___x_2018_);
lean_dec_ref(v_fieldInfo_2016_);
lean_dec_ref(v_ctorInfo_2015_);
lean_dec(v_declName_1870_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v___x_2025_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9);
v_tag_2026_ = 0;
struct lean_results_1 _res = {v___x_2025_, v_tag_2026_};
return _res;
}
else
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___y_2029_; uint8_t v___y_2030_; 
v___x_2027_ = lean_unsigned_to_nat(0u);
v___x_2028_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(v___x_2023_, v_fieldInfo_2016_, v___x_2021_, v___x_2027_, v___x_2028_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
lean_object* v___y_2031_; uint8_t v___y_2032_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs(v_declName_1870_, v___y_2029_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_2031_ = _res.v0;
v___y_2032_ = _res.v1;
}
if (v___y_2032_ == 0)
{
lean_object* v_fst_2033_; lean_object* v_snd_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2063_; 
v_fst_2033_ = lean_ctor_get(v___y_2031_, 0);
v_snd_2034_ = lean_ctor_get(v___y_2031_, 1);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___y_2031_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_2036_ = v___y_2031_;
v_isShared_2037_ = v_isSharedCheck_2063_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_snd_2034_);
lean_inc(v_fst_2033_);
lean_dec(v___y_2031_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2063_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
uint8_t v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2041_; 
v___x_2038_ = 1;
v___x_2039_ = l_Lean_Compiler_LCNF_CtorInfo_type(v_ctorInfo_2015_);
lean_inc_ref(v_ctorInfo_2015_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set_tag(v___x_2036_, 5);
lean_ctor_set(v___x_2036_, 0, v_ctorInfo_2015_);
v___x_2041_ = v___x_2036_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_ctorInfo_2015_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v_snd_2034_);
v___x_2041_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v_lctx_2044_; lean_object* v_nextIdx_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2061_; 
lean_inc(v_binderName_1729_);
lean_inc(v_fvarId_1728_);
v___x_2042_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2042_, 0, v_fvarId_1728_);
lean_ctor_set(v___x_2042_, 1, v_binderName_1729_);
lean_ctor_set(v___x_2042_, 2, v___x_2039_);
lean_ctor_set(v___x_2042_, 3, v___x_2041_);
v___x_2043_ = lean_st_ref_take(v_a_1715_);
v_lctx_2044_ = lean_ctor_get(v___x_2043_, 0);
v_nextIdx_2045_ = lean_ctor_get(v___x_2043_, 1);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___x_2043_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2047_ = v___x_2043_;
v_isShared_2048_ = v_isSharedCheck_2061_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_nextIdx_2045_);
lean_inc(v_lctx_2044_);
lean_dec(v___x_2043_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2061_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___x_2049_; lean_object* v___x_2051_; 
lean_inc_ref(v___x_2042_);
v___x_2049_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2038_, v_lctx_2044_, v___x_2042_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 0, v___x_2049_);
v___x_2051_ = v___x_2047_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2049_);
lean_ctor_set(v_reuseFailAlloc_2060_, 1, v_nextIdx_2045_);
v___x_2051_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
lean_object* v___x_2052_; lean_object* v___y_2053_; uint8_t v___y_2054_; 
v___x_2052_ = lean_st_ref_put(v_a_1715_, v___x_2051_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(v_decl_1711_, v_k_1712_, v_ctorInfo_2015_, v_fieldInfo_2016_, v___x_2021_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_2053_ = _res.v0;
v___y_2054_ = _res.v1;
}
lean_dec_ref(v___x_2021_);
lean_dec_ref(v_fieldInfo_2016_);
lean_dec_ref(v_ctorInfo_2015_);
if (v___y_2054_ == 0)
{
lean_object* v___x_2056_; 
if (v_isShared_2019_ == 0)
{
lean_ctor_set(v___x_2018_, 1, v___y_2053_);
lean_ctor_set(v___x_2018_, 0, v___x_2042_);
v___x_2056_ = v___x_2018_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2059_, 1, v___y_2053_);
v___x_2056_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
lean_object* v___x_2057_; uint8_t v_tag_2058_; 
v___x_2057_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v_fst_2033_, v___x_2056_);
lean_dec(v_fst_2033_);
v_tag_2058_ = 0;
struct lean_results_1 _res = {v___x_2057_, v_tag_2058_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_2042_, 4);
lean_dec(v_fst_2033_);
lean_del_object(v___x_2018_);
struct lean_results_1 _res = {v___y_2053_, v___y_2054_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2064_; 
lean_dec_ref(v___x_2021_);
lean_del_object(v___x_2018_);
lean_dec_ref(v_fieldInfo_2016_);
lean_dec_ref(v_ctorInfo_2015_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2064_ = 1;
struct lean_results_1 _res = {v___y_2031_, v_tag_2064_};
return _res;
}
}
else
{
uint8_t v_tag_2065_; 
lean_dec_ref(v___x_2021_);
lean_del_object(v___x_2018_);
lean_dec_ref(v_fieldInfo_2016_);
lean_dec_ref(v_ctorInfo_2015_);
lean_dec(v_declName_1870_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2065_ = 1;
struct lean_results_1 _res = {v___y_2029_, v_tag_2065_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2067_; 
lean_dec(v_numParams_1988_);
lean_dec(v___y_1874_);
lean_dec(v_declName_1870_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2067_ = 1;
struct lean_results_1 _res = {v___y_2013_, v_tag_2067_};
return _res;
}
}
else
{
lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2080_; 
lean_inc(v_binderName_1729_);
lean_inc(v_fvarId_1728_);
lean_dec(v_numParams_1988_);
lean_dec(v___y_1874_);
lean_dec(v_declName_1870_);
v_isSharedCheck_2080_ = !lean_is_exclusive(v_decl_1711_);
if (v_isSharedCheck_2080_ == 0)
{
lean_object* v_unused_2081_; lean_object* v_unused_2082_; lean_object* v_unused_2083_; lean_object* v_unused_2084_; 
v_unused_2081_ = lean_ctor_get(v_decl_1711_, 3);
lean_dec(v_unused_2081_);
v_unused_2082_ = lean_ctor_get(v_decl_1711_, 2);
lean_dec(v_unused_2082_);
v_unused_2083_ = lean_ctor_get(v_decl_1711_, 1);
lean_dec(v_unused_2083_);
v_unused_2084_ = lean_ctor_get(v_decl_1711_, 0);
lean_dec(v_unused_2084_);
v___x_2069_ = v_decl_1711_;
v_isShared_2070_ = v_isSharedCheck_2080_;
goto v_resetjp_2068_;
}
else
{
lean_dec(v_decl_1711_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2080_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v___x_2071_; lean_object* v___x_2073_; 
v___x_2071_ = l_Lean_Compiler_LCNF_LitValue_impureTypeScalarNumLit(v___y_2010_, v_cidx_1987_);
lean_dec(v_cidx_1987_);
if (v_isShared_1985_ == 0)
{
lean_ctor_set_tag(v___x_1984_, 0);
lean_ctor_set(v___x_1984_, 0, v___x_2071_);
v___x_2073_ = v___x_1984_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2071_);
v___x_2073_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2075_; 
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 3, v___x_2073_);
lean_ctor_set(v___x_2069_, 2, v___y_2010_);
v___x_2075_ = v___x_2069_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_fvarId_1728_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_binderName_1729_);
lean_ctor_set(v_reuseFailAlloc_2078_, 2, v___y_2010_);
lean_ctor_set(v_reuseFailAlloc_2078_, 3, v___x_2073_);
v___x_2075_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1712_, v___x_2075_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
else
{
uint8_t v_tag_2085_; 
lean_dec(v_numParams_1988_);
lean_dec(v_cidx_1987_);
lean_del_object(v___x_1984_);
lean_dec(v___y_1874_);
lean_dec(v_declName_1870_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2085_ = 1;
struct lean_results_1 _res = {v___y_2010_, v_tag_2085_};
return _res;
}
}
}
else
{
uint8_t v_tag_2086_; 
lean_dec(v_numParams_1988_);
lean_dec(v_cidx_1987_);
lean_dec(v_induct_1986_);
lean_del_object(v___x_1984_);
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec(v_declName_1870_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2086_ = 1;
struct lean_results_1 _res = {v___y_1989_, v_tag_2086_};
return _res;
}
}
}
case 7:
{
lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2106_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_val_1898_);
if (v_isSharedCheck_2106_ == 0)
{
lean_object* v_unused_2107_; 
v_unused_2107_ = lean_ctor_get(v_val_1898_, 0);
lean_dec(v_unused_2107_);
v___x_2089_ = v_val_1898_;
v_isShared_2090_ = v_isSharedCheck_2106_;
goto v_resetjp_2088_;
}
else
{
lean_dec(v_val_1898_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2106_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2091_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__11));
v___x_2092_ = l_Lean_Name_toString(v_declName_1870_, v___x_1734_);
if (v_isShared_2090_ == 0)
{
lean_ctor_set_tag(v___x_2089_, 3);
lean_ctor_set(v___x_2089_, 0, v___x_2092_);
v___x_2094_ = v___x_2089_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
lean_object* v___x_2096_; 
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 5);
lean_ctor_set(v___x_1739_, 1, v___x_2094_);
lean_ctor_set(v___x_1739_, 0, v___x_2091_);
v___x_2096_ = v___x_1739_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2091_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2100_; 
v___x_2097_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__13));
v___x_2098_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2096_);
lean_ctor_set(v___x_2098_, 1, v___x_2097_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 0);
lean_ctor_set(v___x_1900_, 0, v___x_2098_);
v___x_2100_ = v___x_1900_;
goto v_reusejp_2099_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2098_);
v___x_2100_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2099_;
}
v_reusejp_2099_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_2100_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
}
default: 
{
lean_del_object(v___x_1900_);
lean_dec(v_val_1898_);
lean_dec_ref(v_args_1871_);
lean_del_object(v___x_1739_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(v_decl_1711_, v_k_1712_, v_declName_1870_, v___y_1874_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
}
else
{
lean_object* v___x_1895_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec(v_declName_1870_);
lean_del_object(v___x_1739_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v___x_1895_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_1895_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
else
{
uint8_t v_tag_2111_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec(v_declName_1870_);
lean_del_object(v___x_1739_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2111_ = 1;
struct lean_results_1 _res = {v___y_1883_, v_tag_2111_};
return _res;
}
}
}
else
{
uint8_t v_tag_2112_; 
lean_dec(v___y_1874_);
lean_dec_ref(v_args_1871_);
lean_dec(v_declName_1870_);
lean_del_object(v___x_1739_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2112_ = 1;
struct lean_results_1 _res = {v___y_1876_, v_tag_2112_};
return _res;
}
}
else
{
uint8_t v_tag_2113_; 
lean_dec_ref(v_args_1871_);
lean_dec(v_declName_1870_);
lean_del_object(v___x_1739_);
lean_dec_ref(v_k_1712_);
lean_dec_ref(v_decl_1711_);
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_1874_, v_tag_2113_};
return _res;
}
}
case 4:
{
lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2140_; 
lean_inc_ref(v_type_1730_);
lean_inc(v_binderName_1729_);
lean_inc(v_fvarId_1728_);
lean_del_object(v___x_1739_);
v_isSharedCheck_2140_ = !lean_is_exclusive(v_decl_1711_);
if (v_isSharedCheck_2140_ == 0)
{
lean_object* v_unused_2141_; lean_object* v_unused_2142_; lean_object* v_unused_2143_; lean_object* v_unused_2144_; 
v_unused_2141_ = lean_ctor_get(v_decl_1711_, 3);
lean_dec(v_unused_2141_);
v_unused_2142_ = lean_ctor_get(v_decl_1711_, 2);
lean_dec(v_unused_2142_);
v_unused_2143_ = lean_ctor_get(v_decl_1711_, 1);
lean_dec(v_unused_2143_);
v_unused_2144_ = lean_ctor_get(v_decl_1711_, 0);
lean_dec(v_unused_2144_);
v___x_2115_ = v_decl_1711_;
v_isShared_2116_ = v_isSharedCheck_2140_;
goto v_resetjp_2114_;
}
else
{
lean_dec(v_decl_1711_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2140_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v_fvarId_2117_; lean_object* v_args_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2139_; 
v_fvarId_2117_ = lean_ctor_get(v___x_1741_, 0);
v_args_2118_ = lean_ctor_get(v___x_1741_, 1);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_1741_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2120_ = v___x_1741_;
v_isShared_2121_ = v_isSharedCheck_2139_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_args_2118_);
lean_inc(v_fvarId_2117_);
lean_dec(v___x_1741_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2139_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
size_t v_sz_2122_; size_t v___x_2123_; lean_object* v___y_2124_; uint8_t v___y_2125_; 
v_sz_2122_ = lean_array_size(v_args_2118_);
v___x_2123_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_2122_, v___x_2123_, v_args_2118_, v_a_1713_);
v___y_2124_ = _res.v0;
v___y_2125_ = _res.v1;
}
if (v___y_2125_ == 0)
{
lean_object* v___y_2126_; uint8_t v___y_2127_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1730_, v_a_1716_, v_a_1717_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
lean_object* v___x_2128_; lean_object* v___x_2130_; 
v___x_2128_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v___y_2126_);
lean_dec(v___y_2126_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___y_2124_);
v___x_2130_ = v___x_2120_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v_fvarId_2117_);
lean_ctor_set(v_reuseFailAlloc_2136_, 1, v___y_2124_);
v___x_2130_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
lean_object* v___x_2132_; 
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 3, v___x_2130_);
lean_ctor_set(v___x_2115_, 2, v___x_2128_);
v___x_2132_ = v___x_2115_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v_fvarId_1728_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v_binderName_1729_);
lean_ctor_set(v_reuseFailAlloc_2135_, 2, v___x_2128_);
lean_ctor_set(v_reuseFailAlloc_2135_, 3, v___x_2130_);
v___x_2132_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1712_, v___x_2132_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
}
}
}
else
{
uint8_t v_tag_2137_; 
lean_dec(v___y_2124_);
lean_del_object(v___x_2120_);
lean_dec(v_fvarId_2117_);
lean_del_object(v___x_2115_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v_tag_2137_ = 1;
struct lean_results_1 _res = {v___y_2126_, v_tag_2137_};
return _res;
}
}
else
{
uint8_t v_tag_2138_; 
lean_del_object(v___x_2120_);
lean_dec(v_fvarId_2117_);
lean_del_object(v___x_2115_);
lean_dec_ref(v_type_1730_);
lean_dec(v_binderName_1729_);
lean_dec(v_fvarId_1728_);
lean_dec_ref(v_k_1712_);
v_tag_2138_ = 1;
struct lean_results_1 _res = {v___y_2124_, v_tag_2138_};
return _res;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2(void){
_start:
{
lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2149_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__1));
v___x_2150_ = lean_unsigned_to_nat(15u);
v___x_2151_ = lean_unsigned_to_nat(347u);
v___x_2152_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2153_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2154_ = l_mkPanicMessageWithDecl(v___x_2153_, v___x_2152_, v___x_2151_, v___x_2150_, v___x_2149_);
return v___x_2154_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5(void){
_start:
{
lean_object* v___x_2157_; 
v___x_2157_ = l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
return v___x_2157_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7(void){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2159_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__6));
v___x_2160_ = lean_unsigned_to_nat(6u);
v___x_2161_ = lean_unsigned_to_nat(326u);
v___x_2162_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2163_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2164_ = l_mkPanicMessageWithDecl(v___x_2163_, v___x_2162_, v___x_2161_, v___x_2160_, v___x_2159_);
return v___x_2164_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9(void){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2166_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__8));
v___x_2167_ = lean_unsigned_to_nat(6u);
v___x_2168_ = lean_unsigned_to_nat(328u);
v___x_2169_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2170_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2171_ = l_mkPanicMessageWithDecl(v___x_2170_, v___x_2169_, v___x_2168_, v___x_2167_, v___x_2166_);
return v___x_2171_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11(void){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2173_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__10));
v___x_2174_ = lean_unsigned_to_nat(6u);
v___x_2175_ = lean_unsigned_to_nat(329u);
v___x_2176_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2177_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2178_ = l_mkPanicMessageWithDecl(v___x_2177_, v___x_2176_, v___x_2175_, v___x_2174_, v___x_2173_);
return v___x_2178_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13(void){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2180_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__12));
v___x_2181_ = lean_unsigned_to_nat(45u);
v___x_2182_ = lean_unsigned_to_nat(327u);
v___x_2183_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2184_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2185_ = l_mkPanicMessageWithDecl(v___x_2184_, v___x_2183_, v___x_2182_, v___x_2181_, v___x_2180_);
return v___x_2185_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2188_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__1));
v___x_2189_ = lean_unsigned_to_nat(18u);
v___x_2190_ = lean_unsigned_to_nat(370u);
v___x_2191_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__0));
v___x_2192_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2193_ = l_mkPanicMessageWithDecl(v___x_2192_, v___x_2191_, v___x_2190_, v___x_2189_, v___x_2188_);
return v___x_2193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(lean_object* v_discr_2194_, lean_object* v_k_2195_, lean_object* v_ctorInfo_2196_, lean_object* v_spills_2197_, lean_object* v_params_2198_, lean_object* v_fields_2199_, lean_object* v_i_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_){
_start:
{
lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___x_2216_; uint8_t v___x_2217_; 
v___x_2216_ = lean_array_get_size(v_params_2198_);
v___x_2217_ = lean_nat_dec_lt(v_i_2200_, v___x_2216_);
if (v___x_2217_ == 0)
{
lean_object* v___x_2218_; uint8_t v___x_2219_; 
lean_dec(v_discr_2194_);
v___x_2218_ = lean_array_get_size(v_fields_2199_);
v___x_2219_ = lean_nat_dec_lt(v_i_2200_, v___x_2218_);
lean_dec(v_i_2200_);
if (v___x_2219_ == 0)
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_2195_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_);
}
else
{
lean_dec_ref(v_k_2195_);
v___y_2208_ = v_a_2201_;
v___y_2209_ = v_a_2202_;
v___y_2210_ = v_a_2203_;
v___y_2211_ = v_a_2204_;
v___y_2212_ = v_a_2205_;
goto v___jp_2207_;
}
}
else
{
lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___x_2222_ = lean_array_get_size(v_fields_2199_);
v___x_2223_ = lean_nat_dec_lt(v_i_2200_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_dec(v_i_2200_);
lean_dec_ref(v_k_2195_);
lean_dec(v_discr_2194_);
v___y_2208_ = v_a_2201_;
v___y_2209_ = v_a_2202_;
v___y_2210_ = v_a_2203_;
v___y_2211_ = v_a_2204_;
v___y_2212_ = v_a_2205_;
goto v___jp_2207_;
}
else
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v_fst_2226_; lean_object* v_snd_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2277_; 
v___x_2224_ = lean_array_fget_borrowed(v_fields_2199_, v_i_2200_);
lean_inc(v___x_2224_);
lean_inc(v_discr_2194_);
v___x_2225_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(v_discr_2194_, v_spills_2197_, v_ctorInfo_2196_, v___x_2224_);
v_fst_2226_ = lean_ctor_get(v___x_2225_, 0);
v_snd_2227_ = lean_ctor_get(v___x_2225_, 1);
v_isSharedCheck_2277_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2277_ == 0)
{
v___x_2229_ = v___x_2225_;
v_isShared_2230_ = v_isSharedCheck_2277_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_snd_2227_);
lean_inc(v_fst_2226_);
lean_dec(v___x_2225_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2277_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v___x_2231_; lean_object* v_fvarId_2232_; lean_object* v_binderName_2233_; lean_object* v_type_2234_; lean_object* v___y_2235_; uint8_t v___y_2236_; 
v___x_2231_ = lean_array_fget_borrowed(v_params_2198_, v_i_2200_);
v_fvarId_2232_ = lean_ctor_get(v___x_2231_, 0);
v_binderName_2233_ = lean_ctor_get(v___x_2231_, 1);
v_type_2234_ = lean_ctor_get(v___x_2231_, 2);
lean_inc_ref(v_type_2234_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType(v_snd_2227_, v_type_2234_, v_a_2204_, v_a_2205_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
if (v___y_2236_ == 0)
{
if (lean_obj_tag(v_fst_2226_) == 1)
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v_subst_2239_; lean_object* v_jpParamMask_2240_; lean_object* v___x_2242_; uint8_t v_isShared_2243_; uint8_t v_isSharedCheck_2253_; 
lean_dec(v___y_2235_);
lean_del_object(v___x_2229_);
v___x_2237_ = lean_box(0);
v___x_2238_ = lean_st_ref_take(v_a_2201_);
v_subst_2239_ = lean_ctor_get(v___x_2238_, 0);
v_jpParamMask_2240_ = lean_ctor_get(v___x_2238_, 1);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2238_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2242_ = v___x_2238_;
v_isShared_2243_ = v_isSharedCheck_2253_;
goto v_resetjp_2241_;
}
else
{
lean_inc(v_jpParamMask_2240_);
lean_inc(v_subst_2239_);
lean_dec(v___x_2238_);
v___x_2242_ = lean_box(0);
v_isShared_2243_ = v_isSharedCheck_2253_;
goto v_resetjp_2241_;
}
v_resetjp_2241_:
{
lean_object* v___x_2244_; lean_object* v___x_2246_; 
lean_inc(v_fvarId_2232_);
v___x_2244_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_2239_, v_fvarId_2232_, v___x_2237_);
if (v_isShared_2243_ == 0)
{
lean_ctor_set(v___x_2242_, 0, v___x_2244_);
v___x_2246_ = v___x_2242_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v___x_2244_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v_jpParamMask_2240_);
v___x_2246_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2247_ = lean_st_ref_put(v_a_2201_, v___x_2246_);
v___x_2248_ = lean_unsigned_to_nat(1u);
v___x_2249_ = lean_nat_add(v_i_2200_, v___x_2248_);
lean_dec(v_i_2200_);
v_i_2200_ = v___x_2249_;
goto _start;
}
}
}
else
{
uint8_t v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v_lctx_2257_; lean_object* v_nextIdx_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2275_; 
v___x_2254_ = 1;
lean_inc(v_binderName_2233_);
lean_inc(v_fvarId_2232_);
v___x_2255_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2255_, 0, v_fvarId_2232_);
lean_ctor_set(v___x_2255_, 1, v_binderName_2233_);
lean_ctor_set(v___x_2255_, 2, v___y_2235_);
lean_ctor_set(v___x_2255_, 3, v_fst_2226_);
v___x_2256_ = lean_st_ref_take(v_a_2203_);
v_lctx_2257_ = lean_ctor_get(v___x_2256_, 0);
v_nextIdx_2258_ = lean_ctor_get(v___x_2256_, 1);
v_isSharedCheck_2275_ = !lean_is_exclusive(v___x_2256_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2260_ = v___x_2256_;
v_isShared_2261_ = v_isSharedCheck_2275_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_nextIdx_2258_);
lean_inc(v_lctx_2257_);
lean_dec(v___x_2256_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2275_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v___x_2262_; lean_object* v___x_2264_; 
lean_inc_ref(v___x_2255_);
v___x_2262_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2254_, v_lctx_2257_, v___x_2255_);
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 0, v___x_2262_);
v___x_2264_ = v___x_2260_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v_nextIdx_2258_);
v___x_2264_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___y_2268_; uint8_t v___y_2269_; 
v___x_2265_ = lean_st_ref_put(v_a_2203_, v___x_2264_);
v___x_2266_ = lean_unsigned_to_nat(1u);
v___x_2267_ = lean_nat_add(v_i_2200_, v___x_2266_);
lean_dec(v_i_2200_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(v_discr_2194_, v_k_2195_, v_ctorInfo_2196_, v_spills_2197_, v_params_2198_, v_fields_2199_, v___x_2267_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_);
v___y_2268_ = _res.v0;
v___y_2269_ = _res.v1;
}
if (v___y_2269_ == 0)
{
lean_object* v___x_2271_; 
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 1, v___y_2268_);
lean_ctor_set(v___x_2229_, 0, v___x_2255_);
v___x_2271_ = v___x_2229_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v___x_2255_);
lean_ctor_set(v_reuseFailAlloc_2273_, 1, v___y_2268_);
v___x_2271_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
uint8_t v_tag_2272_; 
v_tag_2272_ = 0;
struct lean_results_1 _res = {v___x_2271_, v_tag_2272_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_2255_, 4);
lean_del_object(v___x_2229_);
struct lean_results_1 _res = {v___y_2268_, v___y_2269_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2276_; 
lean_del_object(v___x_2229_);
lean_dec(v_fst_2226_);
lean_dec(v_i_2200_);
lean_dec_ref(v_k_2195_);
lean_dec(v_discr_2194_);
v_tag_2276_ = 1;
struct lean_results_1 _res = {v___y_2235_, v_tag_2276_};
return _res;
}
}
}
}
v___jp_2207_:
{
lean_object* v___x_2213_; 
v___x_2213_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2213_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(lean_object* v_discr_2278_, lean_object* v_alt_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_){
_start:
{
if (lean_ptr_tag(v_alt_2279_) == 0)
{
lean_object* v_ctorName_2286_; lean_object* v_params_2287_; lean_object* v_code_2288_; lean_object* v___y_2289_; uint8_t v___y_2290_; 
v_ctorName_2286_ = lean_ctor_get(v_alt_2279_, 0);
lean_inc(v_ctorName_2286_);
v_params_2287_ = lean_ctor_get(v_alt_2279_, 1);
lean_inc_ref(v_params_2287_);
v_code_2288_ = lean_ctor_get(v_alt_2279_, 2);
lean_inc_ref(v_code_2288_);
lean_dec_ref_known(v_alt_2279_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_ctorName_2286_, v_a_2283_, v_a_2284_);
v___y_2289_ = _res.v0;
v___y_2290_ = _res.v1;
}
if (v___y_2290_ == 0)
{
lean_object* v_ctorInfo_2291_; lean_object* v_fieldInfo_2292_; lean_object* v___x_2294_; uint8_t v_isShared_2295_; uint8_t v_isSharedCheck_2315_; 
v_ctorInfo_2291_ = lean_ctor_get(v___y_2289_, 0);
v_fieldInfo_2292_ = lean_ctor_get(v___y_2289_, 1);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___y_2289_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2294_ = v___y_2289_;
v_isShared_2295_ = v_isSharedCheck_2315_;
goto v_resetjp_2293_;
}
else
{
lean_inc(v_fieldInfo_2292_);
lean_inc(v_ctorInfo_2291_);
lean_dec(v___y_2289_);
v___x_2294_ = lean_box(0);
v_isShared_2295_ = v_isSharedCheck_2315_;
goto v_resetjp_2293_;
}
v_resetjp_2293_:
{
lean_object* v___x_2296_; lean_object* v___y_2298_; lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2296_ = lean_unsigned_to_nat(0u);
v___x_2310_ = lean_array_get_size(v_fieldInfo_2292_);
v___x_2311_ = lean_nat_dec_lt(v___x_2296_, v___x_2310_);
if (v___x_2311_ == 0)
{
v___y_2298_ = v___x_2296_;
goto v___jp_2297_;
}
else
{
size_t v___x_2312_; size_t v___x_2313_; lean_object* v___x_2314_; 
v___x_2312_ = ((size_t)0ULL);
v___x_2313_ = lean_usize_of_nat(v___x_2310_);
v___x_2314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(v_fieldInfo_2292_, v___x_2312_, v___x_2313_, v___x_2296_);
v___y_2298_ = v___x_2314_;
goto v___jp_2297_;
}
v___jp_2297_:
{
lean_object* v___y_2299_; uint8_t v___y_2300_; 
lean_inc(v_discr_2278_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(v_discr_2278_, v___y_2298_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_);
v___y_2299_ = _res.v0;
v___y_2300_ = _res.v1;
}
lean_dec(v___y_2298_);
if (v___y_2300_ == 0)
{
lean_object* v___y_2301_; uint8_t v___y_2302_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(v_discr_2278_, v_code_2288_, v_ctorInfo_2291_, v___y_2299_, v_params_2287_, v_fieldInfo_2292_, v___x_2296_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_);
v___y_2301_ = _res.v0;
v___y_2302_ = _res.v1;
}
lean_dec_ref(v_fieldInfo_2292_);
lean_dec_ref(v_params_2287_);
if (v___y_2302_ == 0)
{
lean_object* v___x_2303_; lean_object* v___x_2305_; 
v___x_2303_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v___y_2299_, v___y_2301_);
lean_dec(v___y_2299_);
if (v_isShared_2295_ == 0)
{
lean_ctor_set_tag(v___x_2294_, 1);
lean_ctor_set(v___x_2294_, 1, v___x_2303_);
v___x_2305_ = v___x_2294_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v_ctorInfo_2291_);
lean_ctor_set(v_reuseFailAlloc_2307_, 1, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
uint8_t v_tag_2306_; 
v_tag_2306_ = 0;
struct lean_results_1 _res = {v___x_2305_, v_tag_2306_};
return _res;
}
}
else
{
uint8_t v_tag_2308_; 
lean_dec(v___y_2299_);
lean_del_object(v___x_2294_);
lean_dec_ref(v_ctorInfo_2291_);
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___y_2301_, v_tag_2308_};
return _res;
}
}
else
{
uint8_t v_tag_2309_; 
lean_del_object(v___x_2294_);
lean_dec_ref(v_fieldInfo_2292_);
lean_dec_ref(v_ctorInfo_2291_);
lean_dec_ref(v_code_2288_);
lean_dec_ref(v_params_2287_);
lean_dec(v_discr_2278_);
v_tag_2309_ = 1;
struct lean_results_1 _res = {v___y_2299_, v_tag_2309_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2316_; 
lean_dec_ref(v_code_2288_);
lean_dec_ref(v_params_2287_);
lean_dec(v_discr_2278_);
v_tag_2316_ = 1;
struct lean_results_1 _res = {v___y_2289_, v_tag_2316_};
return _res;
}
}
else
{
lean_object* v_code_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2328_; 
lean_dec(v_discr_2278_);
v_code_2317_ = lean_ctor_get(v_alt_2279_, 0);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_alt_2279_);
if (v_isSharedCheck_2328_ == 0)
{
v___x_2319_ = v_alt_2279_;
v_isShared_2320_ = v_isSharedCheck_2328_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_code_2317_);
lean_dec(v_alt_2279_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2328_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___y_2321_; uint8_t v___y_2322_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_code_2317_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
lean_object* v___x_2324_; 
if (v_isShared_2320_ == 0)
{
lean_ctor_set(v___x_2319_, 0, v___y_2321_);
v___x_2324_ = v___x_2319_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v___y_2321_);
v___x_2324_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
uint8_t v_tag_2325_; 
v_tag_2325_ = 0;
struct lean_results_1 _res = {v___x_2324_, v_tag_2325_};
return _res;
}
}
else
{
uint8_t v_tag_2327_; 
lean_del_object(v___x_2319_);
v_tag_2327_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2327_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(lean_object* v_fvarId_2329_, size_t v_sz_2330_, size_t v_i_2331_, lean_object* v_bs_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
uint8_t v___x_2339_; 
v___x_2339_ = lean_usize_dec_lt(v_i_2331_, v_sz_2330_);
if (v___x_2339_ == 0)
{
uint8_t v_tag_2340_; 
lean_dec(v_fvarId_2329_);
v_tag_2340_ = 0;
struct lean_results_1 _res = {v_bs_2332_, v_tag_2340_};
return _res;
}
else
{
lean_object* v_v_2341_; lean_object* v___x_2342_; lean_object* v_bs_x27_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; 
v_v_2341_ = lean_array_uget(v_bs_2332_, v_i_2331_);
v___x_2342_ = lean_unsigned_to_nat(0u);
v_bs_x27_2343_ = lean_array_uset(v_bs_2332_, v_i_2331_, v___x_2342_);
lean_inc(v_fvarId_2329_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(v_fvarId_2329_, v_v_2341_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
v___y_2344_ = _res.v0;
v___y_2345_ = _res.v1;
}
if (v___y_2345_ == 0)
{
size_t v___x_2346_; size_t v___x_2347_; lean_object* v___x_2348_; 
v___x_2346_ = ((size_t)1ULL);
v___x_2347_ = lean_usize_add(v_i_2331_, v___x_2346_);
v___x_2348_ = lean_array_uset(v_bs_x27_2343_, v_i_2331_, v___y_2344_);
v_i_2331_ = v___x_2347_;
v_bs_2332_ = v___x_2348_;
goto _start;
}
else
{
uint8_t v_tag_2351_; 
lean_dec_ref(v_bs_x27_2343_);
lean_dec(v_fvarId_2329_);
v_tag_2351_ = 1;
struct lean_results_1 _res = {v___y_2344_, v_tag_2351_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(lean_object* v_c_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_){
_start:
{
switch(lean_ptr_tag(v_c_2352_))
{
case 0:
{
lean_object* v_decl_2359_; lean_object* v_k_2360_; 
v_decl_2359_ = lean_ctor_get(v_c_2352_, 0);
lean_inc_ref(v_decl_2359_);
v_k_2360_ = lean_ctor_get(v_c_2352_, 1);
lean_inc_ref(v_k_2360_);
lean_dec_ref_known(v_c_2352_, 2);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(v_decl_2359_, v_k_2360_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
case 1:
{
lean_object* v___x_2363_; 
lean_dec_ref_known(v_c_2352_, 2);
v___x_2363_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2363_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
case 2:
{
lean_object* v_decl_2366_; lean_object* v_k_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2436_; 
v_decl_2366_ = lean_ctor_get(v_c_2352_, 0);
v_k_2367_ = lean_ctor_get(v_c_2352_, 1);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_c_2352_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2369_ = v_c_2352_;
v_isShared_2370_ = v_isSharedCheck_2436_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_k_2367_);
lean_inc(v_decl_2366_);
lean_dec(v_c_2352_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2436_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v_fvarId_2371_; lean_object* v_binderName_2372_; lean_object* v_params_2373_; lean_object* v_type_2374_; lean_object* v_value_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2435_; 
v_fvarId_2371_ = lean_ctor_get(v_decl_2366_, 0);
v_binderName_2372_ = lean_ctor_get(v_decl_2366_, 1);
v_params_2373_ = lean_ctor_get(v_decl_2366_, 2);
v_type_2374_ = lean_ctor_get(v_decl_2366_, 3);
v_value_2375_ = lean_ctor_get(v_decl_2366_, 4);
v_isSharedCheck_2435_ = !lean_is_exclusive(v_decl_2366_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2377_ = v_decl_2366_;
v_isShared_2378_ = v_isSharedCheck_2435_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_value_2375_);
lean_inc(v_type_2374_);
lean_inc(v_params_2373_);
lean_inc(v_binderName_2372_);
lean_inc(v_fvarId_2371_);
lean_dec(v_decl_2366_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2435_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
size_t v_sz_2379_; size_t v___x_2380_; lean_object* v___y_2381_; uint8_t v___y_2382_; 
v_sz_2379_ = lean_array_size(v_params_2373_);
v___x_2380_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_2379_, v___x_2380_, v_params_2373_, v_a_2353_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2381_ = _res.v0;
v___y_2382_ = _res.v1;
}
if (v___y_2382_ == 0)
{
size_t v_sz_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v_subst_2386_; lean_object* v_jpParamMask_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2433_; 
v_sz_2383_ = lean_array_size(v___y_2381_);
lean_inc(v___y_2381_);
v___x_2384_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(v_sz_2383_, v___x_2380_, v___y_2381_);
v___x_2385_ = lean_st_ref_take(v_a_2353_);
v_subst_2386_ = lean_ctor_get(v___x_2385_, 0);
v_jpParamMask_2387_ = lean_ctor_get(v___x_2385_, 1);
v_isSharedCheck_2433_ = !lean_is_exclusive(v___x_2385_);
if (v_isSharedCheck_2433_ == 0)
{
v___x_2389_ = v___x_2385_;
v_isShared_2390_ = v_isSharedCheck_2433_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_jpParamMask_2387_);
lean_inc(v_subst_2386_);
lean_dec(v___x_2385_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2433_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2391_; lean_object* v___x_2393_; 
lean_inc_ref(v___x_2384_);
lean_inc(v_fvarId_2371_);
v___x_2391_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_jpParamMask_2387_, v_fvarId_2371_, v___x_2384_);
if (v_isShared_2390_ == 0)
{
lean_ctor_set(v___x_2389_, 1, v___x_2391_);
v___x_2393_ = v___x_2389_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v_subst_2386_);
lean_ctor_set(v_reuseFailAlloc_2432_, 1, v___x_2391_);
v___x_2393_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v___x_2394_; lean_object* v___y_2396_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; uint8_t v___x_2429_; 
v___x_2394_ = lean_st_ref_put(v_a_2353_, v___x_2393_);
v___x_2425_ = lean_unsigned_to_nat(0u);
v___x_2426_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__3));
v___x_2427_ = l_Array_zip___redArg(v___y_2381_, v___x_2384_);
lean_dec_ref(v___x_2384_);
v___x_2428_ = lean_array_get_size(v___x_2427_);
v___x_2429_ = lean_nat_dec_lt(v___x_2425_, v___x_2428_);
if (v___x_2429_ == 0)
{
lean_dec_ref(v___x_2427_);
v___y_2396_ = v___x_2426_;
goto v___jp_2395_;
}
else
{
size_t v___x_2430_; lean_object* v___x_2431_; 
v___x_2430_ = lean_usize_of_nat(v___x_2428_);
v___x_2431_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(v___x_2427_, v___x_2380_, v___x_2430_, v___x_2426_);
lean_dec_ref(v___x_2427_);
v___y_2396_ = v___x_2431_;
goto v___jp_2395_;
}
v___jp_2395_:
{
lean_object* v___y_2397_; uint8_t v___y_2398_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_value_2375_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2397_ = _res.v0;
v___y_2398_ = _res.v1;
}
if (v___y_2398_ == 0)
{
lean_object* v___y_2399_; uint8_t v___y_2400_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_2367_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2399_ = _res.v0;
v___y_2400_ = _res.v1;
}
if (v___y_2400_ == 0)
{
lean_object* v___x_2401_; lean_object* v___y_2402_; uint8_t v___y_2403_; 
v___x_2401_ = lean_array_get_size(v___y_2381_);
lean_dec(v___y_2381_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_lowerResultType(v_type_2374_, v___x_2401_, v_a_2356_, v_a_2357_);
v___y_2402_ = _res.v0;
v___y_2403_ = _res.v1;
}
lean_dec_ref(v_type_2374_);
if (v___y_2403_ == 0)
{
uint8_t v___x_2404_; lean_object* v___x_2406_; 
v___x_2404_ = 1;
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 4, v___y_2397_);
lean_ctor_set(v___x_2377_, 3, v___y_2402_);
lean_ctor_set(v___x_2377_, 2, v___y_2396_);
v___x_2406_ = v___x_2377_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v_fvarId_2371_);
lean_ctor_set(v_reuseFailAlloc_2423_, 1, v_binderName_2372_);
lean_ctor_set(v_reuseFailAlloc_2423_, 2, v___y_2396_);
lean_ctor_set(v_reuseFailAlloc_2423_, 3, v___y_2402_);
lean_ctor_set(v_reuseFailAlloc_2423_, 4, v___y_2397_);
v___x_2406_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
lean_object* v___x_2407_; lean_object* v_lctx_2408_; lean_object* v_nextIdx_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2422_; 
v___x_2407_ = lean_st_ref_take(v_a_2355_);
v_lctx_2408_ = lean_ctor_get(v___x_2407_, 0);
v_nextIdx_2409_ = lean_ctor_get(v___x_2407_, 1);
v_isSharedCheck_2422_ = !lean_is_exclusive(v___x_2407_);
if (v_isSharedCheck_2422_ == 0)
{
v___x_2411_ = v___x_2407_;
v_isShared_2412_ = v_isSharedCheck_2422_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_nextIdx_2409_);
lean_inc(v_lctx_2408_);
lean_dec(v___x_2407_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2422_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2413_; lean_object* v___x_2415_; 
lean_inc_ref(v___x_2406_);
v___x_2413_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v___x_2404_, v_lctx_2408_, v___x_2406_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 0, v___x_2413_);
v___x_2415_ = v___x_2411_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v_nextIdx_2409_);
v___x_2415_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
lean_object* v___x_2416_; lean_object* v___x_2418_; 
v___x_2416_ = lean_st_ref_put(v_a_2355_, v___x_2415_);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 1, v___y_2399_);
lean_ctor_set(v___x_2369_, 0, v___x_2406_);
v___x_2418_ = v___x_2369_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v___y_2399_);
v___x_2418_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
uint8_t v_tag_2419_; 
v_tag_2419_ = 0;
struct lean_results_1 _res = {v___x_2418_, v_tag_2419_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2424_; 
lean_dec(v___y_2399_);
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
lean_del_object(v___x_2377_);
lean_dec(v_binderName_2372_);
lean_dec(v_fvarId_2371_);
lean_del_object(v___x_2369_);
v_tag_2424_ = 1;
struct lean_results_1 _res = {v___y_2402_, v_tag_2424_};
return _res;
}
}
else
{
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
lean_dec(v___y_2381_);
lean_del_object(v___x_2377_);
lean_dec_ref(v_type_2374_);
lean_dec(v_binderName_2372_);
lean_dec(v_fvarId_2371_);
lean_del_object(v___x_2369_);
struct lean_results_1 _res = {v___y_2399_, v___y_2400_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2396_);
lean_dec(v___y_2381_);
lean_del_object(v___x_2377_);
lean_dec_ref(v_type_2374_);
lean_dec(v_binderName_2372_);
lean_dec(v_fvarId_2371_);
lean_del_object(v___x_2369_);
lean_dec_ref(v_k_2367_);
struct lean_results_1 _res = {v___y_2397_, v___y_2398_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2434_; 
lean_del_object(v___x_2377_);
lean_dec_ref(v_value_2375_);
lean_dec_ref(v_type_2374_);
lean_dec(v_binderName_2372_);
lean_dec(v_fvarId_2371_);
lean_del_object(v___x_2369_);
lean_dec_ref(v_k_2367_);
v_tag_2434_ = 1;
struct lean_results_1 _res = {v___y_2381_, v_tag_2434_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_fvarId_2437_; lean_object* v_args_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2461_; 
v_fvarId_2437_ = lean_ctor_get(v_c_2352_, 0);
v_args_2438_ = lean_ctor_get(v_c_2352_, 1);
v_isSharedCheck_2461_ = !lean_is_exclusive(v_c_2352_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2440_ = v_c_2352_;
v_isShared_2441_ = v_isSharedCheck_2461_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_args_2438_);
lean_inc(v_fvarId_2437_);
lean_dec(v_c_2352_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2461_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
lean_object* v_a_2443_; uint32_t v_idx_2448_; lean_object* v_jpParamMask_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; uint8_t v___x_2455_; 
v_idx_2448_ = 1;
v_jpParamMask_2449_ = lean_st_ref_get_field(v_a_2353_, v_idx_2448_);
v___x_2450_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(v_jpParamMask_2449_, v_fvarId_2437_);
lean_dec_ref(v_jpParamMask_2449_);
v___x_2451_ = lean_unsigned_to_nat(0u);
v___x_2452_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4));
v___x_2453_ = l_Array_zip___redArg(v_args_2438_, v___x_2450_);
lean_dec_ref(v___x_2450_);
lean_dec_ref(v_args_2438_);
v___x_2454_ = lean_array_get_size(v___x_2453_);
v___x_2455_ = lean_nat_dec_lt(v___x_2451_, v___x_2454_);
if (v___x_2455_ == 0)
{
lean_dec_ref(v___x_2453_);
v_a_2443_ = v___x_2452_;
goto v___jp_2442_;
}
else
{
size_t v___x_2456_; size_t v___x_2457_; lean_object* v___y_2458_; uint8_t v___y_2459_; 
v___x_2456_ = ((size_t)0ULL);
v___x_2457_ = lean_usize_of_nat(v___x_2454_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(v___x_2453_, v___x_2456_, v___x_2457_, v___x_2452_, v_a_2353_);
v___y_2458_ = _res.v0;
v___y_2459_ = _res.v1;
}
lean_dec_ref(v___x_2453_);
if (v___y_2459_ == 0)
{
v_a_2443_ = v___y_2458_;
goto v___jp_2442_;
}
else
{
uint8_t v_tag_2460_; 
lean_del_object(v___x_2440_);
lean_dec(v_fvarId_2437_);
v_tag_2460_ = 1;
struct lean_results_1 _res = {v___y_2458_, v_tag_2460_};
return _res;
}
}
v___jp_2442_:
{
lean_object* v___x_2445_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 1, v_a_2443_);
v___x_2445_ = v___x_2440_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v_fvarId_2437_);
lean_ctor_set(v_reuseFailAlloc_2447_, 1, v_a_2443_);
v___x_2445_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
uint8_t v_tag_2446_; 
v_tag_2446_ = 0;
struct lean_results_1 _res = {v___x_2445_, v_tag_2446_};
return _res;
}
}
}
}
case 4:
{
lean_object* v_cases_2462_; lean_object* v___x_2464_; uint8_t v_isShared_2465_; uint8_t v_isSharedCheck_2538_; 
v_cases_2462_ = lean_ctor_get(v_c_2352_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v_c_2352_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2464_ = v_c_2352_;
v_isShared_2465_ = v_isSharedCheck_2538_;
goto v_resetjp_2463_;
}
else
{
lean_inc(v_cases_2462_);
lean_dec(v_c_2352_);
v___x_2464_ = lean_box(0);
v_isShared_2465_ = v_isSharedCheck_2538_;
goto v_resetjp_2463_;
}
v_resetjp_2463_:
{
lean_object* v_typeName_2466_; lean_object* v_resultType_2467_; lean_object* v_discr_2468_; lean_object* v_alts_2469_; lean_object* v___x_2471_; uint8_t v_isShared_2472_; uint8_t v_isSharedCheck_2537_; 
v_typeName_2466_ = lean_ctor_get(v_cases_2462_, 0);
v_resultType_2467_ = lean_ctor_get(v_cases_2462_, 1);
v_discr_2468_ = lean_ctor_get(v_cases_2462_, 2);
v_alts_2469_ = lean_ctor_get(v_cases_2462_, 3);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_cases_2462_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2471_ = v_cases_2462_;
v_isShared_2472_ = v_isSharedCheck_2537_;
goto v_resetjp_2470_;
}
else
{
lean_inc(v_alts_2469_);
lean_inc(v_discr_2468_);
lean_inc(v_resultType_2467_);
lean_inc(v_typeName_2466_);
lean_dec(v_cases_2462_);
v___x_2471_ = lean_box(0);
v_isShared_2472_ = v_isSharedCheck_2537_;
goto v_resetjp_2470_;
}
v_resetjp_2470_:
{
lean_object* v___x_2473_; lean_object* v___y_2474_; uint8_t v___y_2475_; 
v___x_2473_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5);
lean_inc(v_typeName_2466_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_typeName_2466_, v_a_2356_, v_a_2357_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
if (lean_obj_tag(v___y_2474_) == 1)
{
lean_object* v_val_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; uint8_t v___x_2479_; 
lean_del_object(v___x_2471_);
lean_dec_ref(v_resultType_2467_);
lean_dec(v_typeName_2466_);
lean_del_object(v___x_2464_);
v_val_2476_ = lean_ctor_get(v___y_2474_, 0);
lean_inc(v_val_2476_);
lean_dec_ref_known(v___y_2474_, 1);
v___x_2477_ = lean_array_get_size(v_alts_2469_);
v___x_2478_ = lean_unsigned_to_nat(1u);
v___x_2479_ = lean_nat_dec_eq(v___x_2477_, v___x_2478_);
if (v___x_2479_ == 0)
{
lean_object* v___x_2480_; 
lean_dec(v_val_2476_);
lean_dec_ref(v_alts_2469_);
lean_dec(v_discr_2468_);
v___x_2480_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2480_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
else
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2483_ = lean_unsigned_to_nat(0u);
v___x_2484_ = lean_array_get(v___x_2473_, v_alts_2469_, v___x_2483_);
lean_dec_ref(v_alts_2469_);
if (lean_obj_tag(v___x_2484_) == 0)
{
lean_object* v_ctorName_2485_; lean_object* v_params_2486_; lean_object* v_code_2487_; lean_object* v_ctorName_2488_; lean_object* v_fieldIdx_2489_; uint8_t v___x_2490_; 
v_ctorName_2485_ = lean_ctor_get(v___x_2484_, 0);
lean_inc(v_ctorName_2485_);
v_params_2486_ = lean_ctor_get(v___x_2484_, 1);
lean_inc_ref(v_params_2486_);
v_code_2487_ = lean_ctor_get(v___x_2484_, 2);
lean_inc_ref(v_code_2487_);
lean_dec_ref_known(v___x_2484_, 3);
v_ctorName_2488_ = lean_ctor_get(v_val_2476_, 0);
lean_inc(v_ctorName_2488_);
v_fieldIdx_2489_ = lean_ctor_get(v_val_2476_, 2);
lean_inc(v_fieldIdx_2489_);
lean_dec(v_val_2476_);
v___x_2490_ = lean_name_eq(v_ctorName_2485_, v_ctorName_2488_);
lean_dec(v_ctorName_2488_);
lean_dec(v_ctorName_2485_);
if (v___x_2490_ == 0)
{
lean_object* v___x_2491_; 
lean_dec(v_fieldIdx_2489_);
lean_dec_ref(v_code_2487_);
lean_dec_ref(v_params_2486_);
lean_dec(v_discr_2468_);
v___x_2491_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2491_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
else
{
lean_object* v___x_2494_; uint8_t v___x_2495_; 
v___x_2494_ = lean_array_get_size(v_params_2486_);
v___x_2495_ = lean_nat_dec_lt(v_fieldIdx_2489_, v___x_2494_);
if (v___x_2495_ == 0)
{
lean_object* v___x_2496_; 
lean_dec(v_fieldIdx_2489_);
lean_dec_ref(v_code_2487_);
lean_dec_ref(v_params_2486_);
lean_dec(v_discr_2468_);
v___x_2496_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2496_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
else
{
lean_object* v___x_2499_; lean_object* v___y_2500_; uint8_t v___y_2501_; 
v___x_2499_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(v___x_2494_, v_params_2486_, v_fieldIdx_2489_, v_discr_2468_, v___x_2483_, v___x_2499_, v_a_2353_);
v___y_2500_ = _res.v0;
v___y_2501_ = _res.v1;
}
lean_dec(v_fieldIdx_2489_);
lean_dec_ref(v_params_2486_);
if (v___y_2501_ == 0)
{
lean_dec(v___y_2500_);
v_c_2352_ = v_code_2487_;
goto _start;
}
else
{
uint8_t v_tag_2504_; 
lean_dec_ref(v_code_2487_);
v_tag_2504_ = 1;
struct lean_results_1 _res = {v___y_2500_, v_tag_2504_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2505_; 
lean_dec(v___x_2484_);
lean_dec(v_val_2476_);
lean_dec(v_discr_2468_);
v___x_2505_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2505_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
}
}
else
{
uint8_t v___x_2508_; uint32_t v_idx_2509_; lean_object* v_subst_2510_; lean_object* v___x_2511_; 
lean_dec(v___y_2474_);
v___x_2508_ = 1;
v_idx_2509_ = 0;
v_subst_2510_ = lean_st_ref_get_field(v_a_2353_, v_idx_2509_);
v___x_2511_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2510_, v_discr_2468_, v___x_2508_);
lean_dec_ref(v_subst_2510_);
if (!lean_is_scalar(v___x_2511_))
{
lean_object* v_fvarId_2512_; lean_object* v___y_2513_; uint8_t v___y_2514_; 
v_fvarId_2512_ = lean_ctor_get(v___x_2511_, 0);
lean_inc(v_fvarId_2512_);
lean_dec_ref_known(v___x_2511_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_resultType_2467_, v_a_2356_, v_a_2357_);
v___y_2513_ = _res.v0;
v___y_2514_ = _res.v1;
}
if (v___y_2514_ == 0)
{
size_t v_sz_2515_; size_t v___x_2516_; lean_object* v___y_2517_; uint8_t v___y_2518_; 
v_sz_2515_ = lean_array_size(v_alts_2469_);
v___x_2516_ = ((size_t)0ULL);
lean_inc(v_fvarId_2512_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(v_fvarId_2512_, v_sz_2515_, v___x_2516_, v_alts_2469_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2517_ = _res.v0;
v___y_2518_ = _res.v1;
}
if (v___y_2518_ == 0)
{
lean_object* v___y_2519_; uint8_t v___y_2520_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_nameToImpureType(v_typeName_2466_, v_a_2356_, v_a_2357_);
v___y_2519_ = _res.v0;
v___y_2520_ = _res.v1;
}
if (v___y_2520_ == 0)
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2524_; 
v___x_2521_ = l_Lean_Expr_getAppFn(v___y_2519_);
lean_dec(v___y_2519_);
v___x_2522_ = l_Lean_Expr_constName_x21(v___x_2521_);
lean_dec_ref(v___x_2521_);
if (v_isShared_2472_ == 0)
{
lean_ctor_set(v___x_2471_, 3, v___y_2517_);
lean_ctor_set(v___x_2471_, 2, v_fvarId_2512_);
lean_ctor_set(v___x_2471_, 1, v___y_2513_);
lean_ctor_set(v___x_2471_, 0, v___x_2522_);
v___x_2524_ = v___x_2471_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v___y_2513_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_fvarId_2512_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v___y_2517_);
v___x_2524_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2526_; 
if (v_isShared_2465_ == 0)
{
lean_ctor_set(v___x_2464_, 0, v___x_2524_);
v___x_2526_ = v___x_2464_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2524_);
v___x_2526_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
uint8_t v_tag_2527_; 
v_tag_2527_ = 0;
struct lean_results_1 _res = {v___x_2526_, v_tag_2527_};
return _res;
}
}
}
else
{
uint8_t v_tag_2530_; 
lean_dec(v___y_2517_);
lean_dec(v___y_2513_);
lean_dec(v_fvarId_2512_);
lean_del_object(v___x_2471_);
lean_del_object(v___x_2464_);
v_tag_2530_ = 1;
struct lean_results_1 _res = {v___y_2519_, v_tag_2530_};
return _res;
}
}
else
{
uint8_t v_tag_2531_; 
lean_dec(v___y_2513_);
lean_dec(v_fvarId_2512_);
lean_del_object(v___x_2471_);
lean_dec(v_typeName_2466_);
lean_del_object(v___x_2464_);
v_tag_2531_ = 1;
struct lean_results_1 _res = {v___y_2517_, v_tag_2531_};
return _res;
}
}
else
{
uint8_t v_tag_2532_; 
lean_dec(v_fvarId_2512_);
lean_del_object(v___x_2471_);
lean_dec_ref(v_alts_2469_);
lean_dec(v_typeName_2466_);
lean_del_object(v___x_2464_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___y_2513_, v_tag_2532_};
return _res;
}
}
else
{
uint8_t v___x_2533_; 
lean_del_object(v___x_2471_);
lean_dec_ref(v_alts_2469_);
lean_dec_ref(v_resultType_2467_);
lean_dec(v_typeName_2466_);
lean_del_object(v___x_2464_);
v___x_2533_ = 1;
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_2533_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
}
}
else
{
uint8_t v_tag_2536_; 
lean_del_object(v___x_2471_);
lean_dec_ref(v_alts_2469_);
lean_dec(v_discr_2468_);
lean_dec_ref(v_resultType_2467_);
lean_dec(v_typeName_2466_);
lean_del_object(v___x_2464_);
v_tag_2536_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2536_};
return _res;
}
}
}
}
case 5:
{
lean_object* v_fvarId_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2555_; 
v_fvarId_2539_ = lean_ctor_get(v_c_2352_, 0);
v_isSharedCheck_2555_ = !lean_is_exclusive(v_c_2352_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2541_ = v_c_2352_;
v_isShared_2542_ = v_isSharedCheck_2555_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_fvarId_2539_);
lean_dec(v_c_2352_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2555_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
uint8_t v___x_2543_; uint32_t v_idx_2544_; lean_object* v_subst_2545_; lean_object* v___x_2546_; 
v___x_2543_ = 1;
v_idx_2544_ = 0;
v_subst_2545_ = lean_st_ref_get_field(v_a_2353_, v_idx_2544_);
v___x_2546_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2545_, v_fvarId_2539_, v___x_2543_);
lean_dec_ref(v_subst_2545_);
if (!lean_is_scalar(v___x_2546_))
{
lean_object* v_fvarId_2547_; lean_object* v___x_2549_; 
v_fvarId_2547_ = lean_ctor_get(v___x_2546_, 0);
lean_inc(v_fvarId_2547_);
lean_dec_ref_known(v___x_2546_, 1);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 0, v_fvarId_2547_);
v___x_2549_ = v___x_2541_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v_fvarId_2547_);
v___x_2549_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
uint8_t v_tag_2550_; 
v_tag_2550_ = 0;
struct lean_results_1 _res = {v___x_2549_, v_tag_2550_};
return _res;
}
}
else
{
uint8_t v___x_2552_; 
lean_del_object(v___x_2541_);
v___x_2552_ = 1;
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_2552_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
}
}
}
case 6:
{
lean_object* v_type_2556_; lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2567_; 
v_type_2556_ = lean_ctor_get(v_c_2352_, 0);
v_isSharedCheck_2567_ = !lean_is_exclusive(v_c_2352_);
if (v_isSharedCheck_2567_ == 0)
{
v___x_2558_ = v_c_2352_;
v_isShared_2559_ = v_isSharedCheck_2567_;
goto v_resetjp_2557_;
}
else
{
lean_inc(v_type_2556_);
lean_dec(v_c_2352_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2567_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
lean_object* v___y_2560_; uint8_t v___y_2561_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_2556_, v_a_2356_, v_a_2357_);
v___y_2560_ = _res.v0;
v___y_2561_ = _res.v1;
}
if (v___y_2561_ == 0)
{
lean_object* v___x_2563_; 
if (v_isShared_2559_ == 0)
{
lean_ctor_set(v___x_2558_, 0, v___y_2560_);
v___x_2563_ = v___x_2558_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v___y_2560_);
v___x_2563_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
uint8_t v_tag_2564_; 
v_tag_2564_ = 0;
struct lean_results_1 _res = {v___x_2563_, v_tag_2564_};
return _res;
}
}
else
{
uint8_t v_tag_2566_; 
lean_del_object(v___x_2558_);
v_tag_2566_ = 1;
struct lean_results_1 _res = {v___y_2560_, v_tag_2566_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(lean_object* v_decl_2568_, lean_object* v_k_2569_, lean_object* v_ctorInfo_2570_, lean_object* v_fields_2571_, lean_object* v_irArgs_2572_, lean_object* v_i_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_){
_start:
{
lean_object* v___x_2580_; uint8_t v___x_2581_; 
v___x_2580_ = lean_array_get_size(v_irArgs_2572_);
v___x_2581_ = lean_nat_dec_lt(v_i_2573_, v___x_2580_);
if (v___x_2581_ == 0)
{
lean_dec(v_i_2573_);
lean_dec_ref(v_decl_2568_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_2569_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
}
else
{
lean_object* v___x_2584_; 
v___x_2584_ = lean_array_fget_borrowed(v_irArgs_2572_, v_i_2573_);
if (!lean_is_scalar(v___x_2584_))
{
lean_object* v_fvarId_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
v_fvarId_2589_ = lean_ctor_get(v___x_2584_, 0);
v___x_2590_ = lean_box(0);
v___x_2591_ = lean_array_get_borrowed(v___x_2590_, v_fields_2571_, v_i_2573_);
switch(lean_obj_tag(v___x_2591_))
{
case 2:
{
lean_object* v_i_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___y_2595_; uint8_t v___y_2596_; 
v_i_2592_ = lean_ctor_get(v___x_2591_, 0);
v___x_2593_ = lean_unsigned_to_nat(1u);
v___x_2594_ = lean_nat_add(v_i_2573_, v___x_2593_);
lean_dec(v_i_2573_);
lean_inc_ref(v_decl_2568_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2568_, v_k_2569_, v_ctorInfo_2570_, v_fields_2571_, v_irArgs_2572_, v___x_2594_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v___y_2595_ = _res.v0;
v___y_2596_ = _res.v1;
}
if (v___y_2596_ == 0)
{
lean_object* v_fvarId_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2605_; 
v_fvarId_2597_ = lean_ctor_get(v_decl_2568_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v_decl_2568_);
if (v_isSharedCheck_2605_ == 0)
{
lean_object* v_unused_2606_; lean_object* v_unused_2607_; lean_object* v_unused_2608_; 
v_unused_2606_ = lean_ctor_get(v_decl_2568_, 3);
lean_dec(v_unused_2606_);
v_unused_2607_ = lean_ctor_get(v_decl_2568_, 2);
lean_dec(v_unused_2607_);
v_unused_2608_ = lean_ctor_get(v_decl_2568_, 1);
lean_dec(v_unused_2608_);
v___x_2599_ = v_decl_2568_;
v_isShared_2600_ = v_isSharedCheck_2605_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_fvarId_2597_);
lean_dec(v_decl_2568_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2605_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
lean_inc(v_fvarId_2589_);
lean_inc(v_i_2592_);
if (v_isShared_2600_ == 0)
{
lean_ctor_set_tag(v___x_2599_, 8);
lean_ctor_set(v___x_2599_, 3, v___y_2595_);
lean_ctor_set(v___x_2599_, 2, v_fvarId_2589_);
lean_ctor_set(v___x_2599_, 1, v_i_2592_);
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v_fvarId_2597_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_i_2592_);
lean_ctor_set(v_reuseFailAlloc_2604_, 2, v_fvarId_2589_);
lean_ctor_set(v_reuseFailAlloc_2604_, 3, v___y_2595_);
v___x_2602_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
uint8_t v_tag_2603_; 
v_tag_2603_ = 0;
struct lean_results_1 _res = {v___x_2602_, v_tag_2603_};
return _res;
}
}
}
else
{
lean_dec_ref(v_decl_2568_);
struct lean_results_1 _res = {v___y_2595_, v___y_2596_};
return _res;
}
}
case 3:
{
lean_object* v_offset_2609_; lean_object* v_type_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___y_2613_; uint8_t v___y_2614_; 
v_offset_2609_ = lean_ctor_get(v___x_2591_, 1);
v_type_2610_ = lean_ctor_get(v___x_2591_, 2);
v___x_2611_ = lean_unsigned_to_nat(1u);
v___x_2612_ = lean_nat_add(v_i_2573_, v___x_2611_);
lean_dec(v_i_2573_);
lean_inc_ref(v_decl_2568_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2568_, v_k_2569_, v_ctorInfo_2570_, v_fields_2571_, v_irArgs_2572_, v___x_2612_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v___y_2613_ = _res.v0;
v___y_2614_ = _res.v1;
}
if (v___y_2614_ == 0)
{
lean_object* v_fvarId_2615_; lean_object* v_size_2616_; lean_object* v_usize_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; uint8_t v_tag_2620_; 
v_fvarId_2615_ = lean_ctor_get(v_decl_2568_, 0);
lean_inc(v_fvarId_2615_);
lean_dec_ref(v_decl_2568_);
v_size_2616_ = lean_ctor_get(v_ctorInfo_2570_, 2);
v_usize_2617_ = lean_ctor_get(v_ctorInfo_2570_, 3);
v___x_2618_ = lean_nat_add(v_size_2616_, v_usize_2617_);
lean_inc_ref(v_type_2610_);
lean_inc(v_fvarId_2589_);
lean_inc(v_offset_2609_);
v___x_2619_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_2619_, 0, v_fvarId_2615_);
lean_ctor_set(v___x_2619_, 1, v___x_2618_);
lean_ctor_set(v___x_2619_, 2, v_offset_2609_);
lean_ctor_set(v___x_2619_, 3, v_fvarId_2589_);
lean_ctor_set(v___x_2619_, 4, v_type_2610_);
lean_ctor_set(v___x_2619_, 5, v___y_2613_);
v_tag_2620_ = 0;
struct lean_results_1 _res = {v___x_2619_, v_tag_2620_};
return _res;
}
else
{
lean_dec_ref(v_decl_2568_);
struct lean_results_1 _res = {v___y_2613_, v___y_2614_};
return _res;
}
}
default: 
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2621_ = lean_unsigned_to_nat(1u);
v___x_2622_ = lean_nat_add(v_i_2573_, v___x_2621_);
lean_dec(v_i_2573_);
v_i_2573_ = v___x_2622_;
goto _start;
}
}
}
else
{
lean_object* v___x_2585_; lean_object* v___x_2586_; 
v___x_2585_ = lean_unsigned_to_nat(1u);
v___x_2586_ = lean_nat_add(v_i_2573_, v___x_2585_);
lean_dec(v_i_2573_);
v_i_2573_ = v___x_2586_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(lean_object* v_decl_2625_, lean_object* v_k_2626_, lean_object* v_ctorInfo_2627_, lean_object* v_fields_2628_, lean_object* v_irArgs_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_){
_start:
{
lean_object* v___x_2636_; 
v___x_2636_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2625_, v_k_2626_, v_ctorInfo_2627_, v_fields_2628_, v_irArgs_2629_, v___x_2636_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields___boxed(lean_object* v_decl_2639_, lean_object* v_k_2640_, lean_object* v_ctorInfo_2641_, lean_object* v_fields_2642_, lean_object* v_irArgs_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_){
_start:
{
lean_object* v_res_2650_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(v_decl_2639_, v_k_2640_, v_ctorInfo_2641_, v_fields_2642_, v_irArgs_2643_, v_a_2644_, v_a_2645_, v_a_2646_, v_a_2647_, v_a_2648_);
v_res_2650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2650_, 0, _res.v0);
}
lean_dec(v_a_2648_);
lean_dec_ref(v_a_2647_);
lean_dec(v_a_2646_);
lean_dec_ref(v_a_2645_);
lean_dec(v_a_2644_);
lean_dec_ref(v_irArgs_2643_);
lean_dec_ref(v_fields_2642_);
lean_dec_ref(v_ctorInfo_2641_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap___boxed(lean_object* v_decl_2651_, lean_object* v_k_2652_, lean_object* v_name_2653_, lean_object* v_args_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_){
_start:
{
lean_object* v_res_2661_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(v_decl_2651_, v_k_2652_, v_name_2653_, v_args_2654_, v_a_2655_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
v_res_2661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2661_, 0, _res.v0);
}
lean_dec(v_a_2659_);
lean_dec_ref(v_a_2658_);
lean_dec(v_a_2657_);
lean_dec_ref(v_a_2656_);
lean_dec(v_a_2655_);
return v_res_2661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap___boxed(lean_object* v_decl_2662_, lean_object* v_k_2663_, lean_object* v_name_2664_, lean_object* v_args_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_res_2672_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(v_decl_2662_, v_k_2663_, v_name_2664_, v_args_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_);
v_res_2672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2672_, 0, _res.v0);
}
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec(v_a_2666_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased___boxed(lean_object* v_k_2673_, lean_object* v_fvarId_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_){
_start:
{
lean_object* v_res_2681_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(v_k_2673_, v_fvarId_2674_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_, v_a_2679_);
v_res_2681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2681_, 0, _res.v0);
}
lean_dec(v_a_2679_);
lean_dec_ref(v_a_2678_);
lean_dec(v_a_2677_);
lean_dec_ref(v_a_2676_);
lean_dec(v_a_2675_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication___boxed(lean_object* v_decl_2682_, lean_object* v_k_2683_, lean_object* v_name_2684_, lean_object* v_numParams_2685_, lean_object* v_args_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_){
_start:
{
lean_object* v_res_2693_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(v_decl_2682_, v_k_2683_, v_name_2684_, v_numParams_2685_, v_args_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_, v_a_2691_);
v_res_2693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2693_, 0, _res.v0);
}
lean_dec(v_a_2691_);
lean_dec_ref(v_a_2690_);
lean_dec(v_a_2689_);
lean_dec_ref(v_a_2688_);
lean_dec(v_a_2687_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8___boxed(lean_object* v_fvarId_2694_, lean_object* v_sz_2695_, lean_object* v_i_2696_, lean_object* v_bs_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
size_t v_sz_boxed_2704_; size_t v_i_boxed_2705_; lean_object* v_res_2706_; 
v_sz_boxed_2704_ = lean_unbox_usize(v_sz_2695_);
lean_dec(v_sz_2695_);
v_i_boxed_2705_ = lean_unbox_usize(v_i_2696_);
lean_dec(v_i_2696_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(v_fvarId_2694_, v_sz_boxed_2704_, v_i_boxed_2705_, v_bs_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_);
v_res_2706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2706_, 0, _res.v0);
}
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
lean_dec(v___y_2698_);
return v_res_2706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet___boxed(lean_object* v_k_2707_, lean_object* v_decl_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v_res_2715_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_2707_, v_decl_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
v_res_2715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2715_, 0, _res.v0);
}
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
lean_dec(v_a_2709_);
return v_res_2715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure___boxed(lean_object* v_discr_2716_, lean_object* v_alt_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_){
_start:
{
lean_object* v_res_2724_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(v_discr_2716_, v_alt_2717_, v_a_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
v_res_2724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2724_, 0, _res.v0);
}
lean_dec(v_a_2722_);
lean_dec_ref(v_a_2721_);
lean_dec(v_a_2720_);
lean_dec_ref(v_a_2719_);
lean_dec(v_a_2718_);
return v_res_2724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop___boxed(lean_object* v_decl_2725_, lean_object* v_k_2726_, lean_object* v_ctorInfo_2727_, lean_object* v_fields_2728_, lean_object* v_irArgs_2729_, lean_object* v_i_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v_res_2737_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2725_, v_k_2726_, v_ctorInfo_2727_, v_fields_2728_, v_irArgs_2729_, v_i_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_);
v_res_2737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2737_, 0, _res.v0);
}
lean_dec(v_a_2735_);
lean_dec_ref(v_a_2734_);
lean_dec(v_a_2733_);
lean_dec_ref(v_a_2732_);
lean_dec(v_a_2731_);
lean_dec_ref(v_irArgs_2729_);
lean_dec_ref(v_fields_2728_);
lean_dec_ref(v_ctorInfo_2727_);
return v_res_2737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___boxed(lean_object* v_decl_2738_, lean_object* v_k_2739_, lean_object* v_name_2740_, lean_object* v_numParams_2741_, lean_object* v_args_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_){
_start:
{
lean_object* v_res_2749_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(v_decl_2738_, v_k_2739_, v_name_2740_, v_numParams_2741_, v_args_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_, v_a_2747_);
v_res_2749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2749_, 0, _res.v0);
}
lean_dec(v_a_2747_);
lean_dec_ref(v_a_2746_);
lean_dec(v_a_2745_);
lean_dec_ref(v_a_2744_);
lean_dec(v_a_2743_);
lean_dec_ref(v_args_2742_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___boxed(lean_object* v_discr_2750_, lean_object* v_k_2751_, lean_object* v_ctorInfo_2752_, lean_object* v_spills_2753_, lean_object* v_params_2754_, lean_object* v_fields_2755_, lean_object* v_i_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_){
_start:
{
lean_object* v_res_2763_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(v_discr_2750_, v_k_2751_, v_ctorInfo_2752_, v_spills_2753_, v_params_2754_, v_fields_2755_, v_i_2756_, v_a_2757_, v_a_2758_, v_a_2759_, v_a_2760_, v_a_2761_);
v_res_2763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2763_, 0, _res.v0);
}
lean_dec(v_a_2761_);
lean_dec_ref(v_a_2760_);
lean_dec(v_a_2759_);
lean_dec_ref(v_a_2758_);
lean_dec(v_a_2757_);
lean_dec_ref(v_fields_2755_);
lean_dec_ref(v_params_2754_);
lean_dec_ref(v_spills_2753_);
lean_dec_ref(v_ctorInfo_2752_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___boxed(lean_object* v_c_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_){
_start:
{
lean_object* v_res_2771_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_c_2764_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_);
v_res_2771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2771_, 0, _res.v0);
}
lean_dec(v_a_2769_);
lean_dec_ref(v_a_2768_);
lean_dec(v_a_2767_);
lean_dec_ref(v_a_2766_);
lean_dec(v_a_2765_);
return v_res_2771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___boxed(lean_object* v_decl_2772_, lean_object* v_k_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_){
_start:
{
lean_object* v_res_2780_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(v_decl_2772_, v_k_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_);
v_res_2780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2780_, 0, _res.v0);
}
lean_dec(v_a_2778_);
lean_dec_ref(v_a_2777_);
lean_dec(v_a_2776_);
lean_dec_ref(v_a_2775_);
lean_dec(v_a_2774_);
return v_res_2780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13(lean_object* v_00_u03b1_2781_, lean_object* v_msg_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v_msg_2782_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___boxed(lean_object* v_00_u03b1_2791_, lean_object* v_msg_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v_res_2799_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13(v_00_u03b1_2791_, v_msg_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___y_2793_);
return v_res_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2(size_t v_sz_2800_, size_t v_i_2801_, lean_object* v_bs_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_2800_, v_i_2801_, v_bs_2802_, v___y_2803_, v___y_2805_, v___y_2806_, v___y_2807_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___boxed(lean_object* v_sz_2811_, lean_object* v_i_2812_, lean_object* v_bs_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
size_t v_sz_boxed_2820_; size_t v_i_boxed_2821_; lean_object* v_res_2822_; 
v_sz_boxed_2820_ = lean_unbox_usize(v_sz_2811_);
lean_dec(v_sz_2811_);
v_i_boxed_2821_ = lean_unbox_usize(v_i_2812_);
lean_dec(v_i_2812_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2(v_sz_boxed_2820_, v_i_boxed_2821_, v_bs_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
lean_dec(v___y_2814_);
return v_res_2822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6(lean_object* v_as_2823_, size_t v_i_2824_, size_t v_stop_2825_, lean_object* v_b_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(v_as_2823_, v_i_2824_, v_stop_2825_, v_b_2826_, v___y_2827_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___boxed(lean_object* v_as_2835_, lean_object* v_i_2836_, lean_object* v_stop_2837_, lean_object* v_b_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_){
_start:
{
size_t v_i_boxed_2845_; size_t v_stop_boxed_2846_; lean_object* v_res_2847_; 
v_i_boxed_2845_ = lean_unbox_usize(v_i_2836_);
lean_dec(v_i_2836_);
v_stop_boxed_2846_ = lean_unbox_usize(v_stop_2837_);
lean_dec(v_stop_2837_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6(v_as_2835_, v_i_boxed_2845_, v_stop_boxed_2846_, v_b_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_);
v_res_2847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2847_, 0, _res.v0);
}
lean_dec(v___y_2843_);
lean_dec_ref(v___y_2842_);
lean_dec(v___y_2841_);
lean_dec_ref(v___y_2840_);
lean_dec(v___y_2839_);
lean_dec_ref(v_as_2835_);
return v_res_2847_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7(lean_object* v_upperBound_2848_, lean_object* v_params_2849_, lean_object* v___x_2850_, lean_object* v_discr_2851_, lean_object* v_inst_2852_, lean_object* v_R_2853_, lean_object* v_a_2854_, lean_object* v_b_2855_, lean_object* v_c_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(v_upperBound_2848_, v_params_2849_, v___x_2850_, v_discr_2851_, v_a_2854_, v_b_2855_, v___y_2857_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___boxed(lean_object* v_upperBound_2865_, lean_object* v_params_2866_, lean_object* v___x_2867_, lean_object* v_discr_2868_, lean_object* v_inst_2869_, lean_object* v_R_2870_, lean_object* v_a_2871_, lean_object* v_b_2872_, lean_object* v_c_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
lean_object* v_res_2880_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7(v_upperBound_2865_, v_params_2866_, v___x_2867_, v_discr_2868_, v_inst_2869_, v_R_2870_, v_a_2871_, v_b_2872_, v_c_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_);
v_res_2880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2880_, 0, _res.v0);
}
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec(v___x_2867_);
lean_dec_ref(v_params_2866_);
lean_dec(v_upperBound_2865_);
return v_res_2880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12(size_t v_sz_2881_, size_t v_i_2882_, lean_object* v_bs_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_2881_, v_i_2882_, v_bs_2883_, v___y_2884_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___boxed(lean_object* v_sz_2892_, lean_object* v_i_2893_, lean_object* v_bs_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
size_t v_sz_boxed_2901_; size_t v_i_boxed_2902_; lean_object* v_res_2903_; 
v_sz_boxed_2901_ = lean_unbox_usize(v_sz_2892_);
lean_dec(v_sz_2892_);
v_i_boxed_2902_ = lean_unbox_usize(v_i_2893_);
lean_dec(v_i_2893_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12(v_sz_boxed_2901_, v_i_boxed_2902_, v_bs_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v_res_2903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2903_, 0, _res.v0);
}
lean_dec(v___y_2899_);
lean_dec_ref(v___y_2898_);
lean_dec(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec(v___y_2895_);
return v_res_2903_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14(lean_object* v_upperBound_2904_, lean_object* v_fieldInfo_2905_, lean_object* v___x_2906_, lean_object* v_inst_2907_, lean_object* v_R_2908_, lean_object* v_a_2909_, lean_object* v_b_2910_, lean_object* v_c_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(v_upperBound_2904_, v_fieldInfo_2905_, v___x_2906_, v_a_2909_, v_b_2910_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___boxed(lean_object* v_upperBound_2920_, lean_object* v_fieldInfo_2921_, lean_object* v___x_2922_, lean_object* v_inst_2923_, lean_object* v_R_2924_, lean_object* v_a_2925_, lean_object* v_b_2926_, lean_object* v_c_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_){
_start:
{
lean_object* v_res_2934_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14(v_upperBound_2920_, v_fieldInfo_2921_, v___x_2922_, v_inst_2923_, v_R_2924_, v_a_2925_, v_b_2926_, v_c_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v_res_2934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2934_, 0, _res.v0);
}
lean_dec(v___y_2932_);
lean_dec_ref(v___y_2931_);
lean_dec(v___y_2930_);
lean_dec_ref(v___y_2929_);
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2922_);
lean_dec_ref(v_fieldInfo_2921_);
lean_dec(v_upperBound_2920_);
return v_res_2934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___lam__0(lean_object* v_addEntryFn_2935_, lean_object* v___x_2936_, lean_object* v_s_2937_){
_start:
{
lean_object* v_importedEntries_2938_; lean_object* v_state_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2947_; 
v_importedEntries_2938_ = lean_ctor_get(v_s_2937_, 0);
v_state_2939_ = lean_ctor_get(v_s_2937_, 1);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_s_2937_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2941_ = v_s_2937_;
v_isShared_2942_ = v_isSharedCheck_2947_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_state_2939_);
lean_inc(v_importedEntries_2938_);
lean_dec(v_s_2937_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2947_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v_state_2943_; lean_object* v___x_2945_; 
v_state_2943_ = lean_apply_2(v_addEntryFn_2935_, v_state_2939_, v___x_2936_);
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 1, v_state_2943_);
v___x_2945_ = v___x_2941_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_importedEntries_2938_);
lean_ctor_set(v_reuseFailAlloc_2946_, 1, v_state_2943_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0(void){
_start:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2948_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0);
v___x_2949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
return v___x_2949_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1(void){
_start:
{
lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2950_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0);
v___x_2951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
lean_ctor_set(v___x_2951_, 1, v___x_2950_);
return v___x_2951_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3(void){
_start:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2953_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__2));
v___x_2954_ = l_Lean_stringToMessageData(v___x_2953_);
return v___x_2954_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5(void){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; 
v___x_2956_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__4));
v___x_2957_ = l_Lean_stringToMessageData(v___x_2956_);
return v___x_2957_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7(void){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2959_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__6));
v___x_2960_ = l_Lean_stringToMessageData(v___x_2959_);
return v___x_2960_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9(void){
_start:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; 
v___x_2962_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__8));
v___x_2963_ = l_Lean_stringToMessageData(v___x_2962_);
return v___x_2963_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(lean_object* v_decl_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_){
_start:
{
lean_object* v_toSignature_2971_; lean_object* v_value_2972_; uint8_t v_recursive_2973_; lean_object* v_inlineAttr_x3f_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_3136_; 
v_toSignature_2971_ = lean_ctor_get(v_decl_2964_, 0);
v_value_2972_ = lean_ctor_get(v_decl_2964_, 1);
v_recursive_2973_ = lean_ctor_get_uint8(v_decl_2964_, sizeof(void*)*3);
v_inlineAttr_x3f_2974_ = lean_ctor_get(v_decl_2964_, 2);
v_isSharedCheck_3136_ = !lean_is_exclusive(v_decl_2964_);
if (v_isSharedCheck_3136_ == 0)
{
v___x_2976_ = v_decl_2964_;
v_isShared_2977_ = v_isSharedCheck_3136_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_inlineAttr_x3f_2974_);
lean_inc(v_value_2972_);
lean_inc(v_toSignature_2971_);
lean_dec(v_decl_2964_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_3136_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v_name_2978_; lean_object* v_levelParams_2979_; lean_object* v_type_2980_; lean_object* v_params_2981_; uint8_t v_safe_2982_; lean_object* v___x_2984_; uint8_t v_isShared_2985_; uint8_t v_isSharedCheck_3135_; 
v_name_2978_ = lean_ctor_get(v_toSignature_2971_, 0);
v_levelParams_2979_ = lean_ctor_get(v_toSignature_2971_, 1);
v_type_2980_ = lean_ctor_get(v_toSignature_2971_, 2);
v_params_2981_ = lean_ctor_get(v_toSignature_2971_, 3);
v_safe_2982_ = lean_ctor_get_uint8(v_toSignature_2971_, sizeof(void*)*4);
v_isSharedCheck_3135_ = !lean_is_exclusive(v_toSignature_2971_);
if (v_isSharedCheck_3135_ == 0)
{
v___x_2984_ = v_toSignature_2971_;
v_isShared_2985_ = v_isSharedCheck_3135_;
goto v_resetjp_2983_;
}
else
{
lean_inc(v_params_2981_);
lean_inc(v_type_2980_);
lean_inc(v_levelParams_2979_);
lean_inc(v_name_2978_);
lean_dec(v_toSignature_2971_);
v___x_2984_ = lean_box(0);
v_isShared_2985_ = v_isSharedCheck_3135_;
goto v_resetjp_2983_;
}
v_resetjp_2983_:
{
size_t v_sz_2986_; size_t v___x_2987_; lean_object* v___y_2988_; uint8_t v___y_2989_; 
v_sz_2986_ = lean_array_size(v_params_2981_);
v___x_2987_ = ((size_t)0ULL);
lean_inc_ref(v_params_2981_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_2986_, v___x_2987_, v_params_2981_, v_a_2965_, v_a_2967_, v_a_2968_, v_a_2969_);
v___y_2988_ = _res.v0;
v___y_2989_ = _res.v1;
}
if (v___y_2989_ == 0)
{
lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___y_2992_; uint8_t v___y_2993_; 
v___x_2990_ = lean_array_get_size(v_params_2981_);
lean_dec_ref(v_params_2981_);
v___x_2991_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(v_type_2980_, v___x_2990_);
lean_dec_ref(v_type_2980_);
lean_inc_ref(v___x_2991_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v___x_2991_, v_a_2968_, v_a_2969_);
v___y_2992_ = _res.v0;
v___y_2993_ = _res.v1;
}
if (v___y_2993_ == 0)
{
lean_object* v___x_2994_; lean_object* v_env_2995_; lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3123_; 
v___x_2994_ = lean_st_ref_get(v_a_2969_);
v_env_2995_ = lean_ctor_get(v___x_2994_, 0);
v_isSharedCheck_3123_ = !lean_is_exclusive(v___x_2994_);
if (v_isSharedCheck_3123_ == 0)
{
lean_object* v_unused_3124_; lean_object* v_unused_3125_; lean_object* v_unused_3126_; lean_object* v_unused_3127_; lean_object* v_unused_3128_; lean_object* v_unused_3129_; lean_object* v_unused_3130_; lean_object* v_unused_3131_; lean_object* v_unused_3132_; 
v_unused_3124_ = lean_ctor_get(v___x_2994_, 9);
lean_dec(v_unused_3124_);
v_unused_3125_ = lean_ctor_get(v___x_2994_, 8);
lean_dec(v_unused_3125_);
v_unused_3126_ = lean_ctor_get(v___x_2994_, 7);
lean_dec(v_unused_3126_);
v_unused_3127_ = lean_ctor_get(v___x_2994_, 6);
lean_dec(v_unused_3127_);
v_unused_3128_ = lean_ctor_get(v___x_2994_, 5);
lean_dec(v_unused_3128_);
v_unused_3129_ = lean_ctor_get(v___x_2994_, 4);
lean_dec(v_unused_3129_);
v_unused_3130_ = lean_ctor_get(v___x_2994_, 3);
lean_dec(v_unused_3130_);
v_unused_3131_ = lean_ctor_get(v___x_2994_, 2);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v___x_2994_, 1);
lean_dec(v_unused_3132_);
v___x_2997_ = v___x_2994_;
v_isShared_2998_ = v_isSharedCheck_3123_;
goto v_resetjp_2996_;
}
else
{
lean_inc(v_env_2995_);
lean_dec(v___x_2994_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3123_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
lean_object* v___x_2999_; uint8_t v___x_3000_; 
v___x_2999_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr;
lean_inc(v_name_2978_);
v___x_3000_ = l_Lean_TagAttribute_hasTag(v___x_2999_, v_env_2995_, v_name_2978_);
lean_dec_ref(v_env_2995_);
if (lean_ptr_tag(v_value_2972_) == 0)
{
lean_object* v_code_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3093_; 
v_code_3001_ = lean_ctor_get(v_value_2972_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v_value_2972_);
if (v_isSharedCheck_3093_ == 0)
{
v___x_3003_ = v_value_2972_;
v_isShared_3004_ = v_isSharedCheck_3093_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_code_3001_);
lean_dec(v_value_2972_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3093_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3025_; lean_object* v_nextMacroScope_3026_; lean_object* v_ngen_3027_; lean_object* v_auxDeclNGen_3028_; lean_object* v_traceState_3029_; lean_object* v_recordedDeps_3030_; lean_object* v_messages_3031_; lean_object* v_infoState_3032_; lean_object* v_snapshotTasks_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___y_3049_; 
if (v___x_3000_ == 0)
{
v___y_3045_ = v_a_2965_;
v___y_3046_ = v_a_2966_;
v___y_3047_ = v_a_2967_;
v___y_3048_ = v_a_2968_;
v___y_3049_ = v_a_2969_;
goto v___jp_3044_;
}
else
{
lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___y_3090_; uint8_t v___y_3091_; uint8_t v_tag_3092_; 
lean_del_object(v___x_3003_);
lean_dec_ref(v_code_3001_);
lean_del_object(v___x_2997_);
lean_dec(v___y_2992_);
lean_dec_ref(v___x_2991_);
lean_dec(v___y_2988_);
lean_del_object(v___x_2984_);
lean_dec(v_levelParams_2979_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
v___x_3085_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3);
v___x_3086_ = l_Lean_MessageData_ofName(v_name_2978_);
v___x_3087_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3087_, 0, v___x_3085_);
lean_ctor_set(v___x_3087_, 1, v___x_3086_);
v___x_3088_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5);
v___x_3089_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3089_, 0, v___x_3087_);
lean_ctor_set(v___x_3089_, 1, v___x_3088_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_3089_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_);
v___y_3090_ = _res.v0;
v___y_3091_ = _res.v1;
}
v_tag_3092_ = 1;
struct lean_results_1 _res = {v___y_3090_, v_tag_3092_};
return _res;
}
v___jp_3005_:
{
lean_object* v___y_3011_; uint8_t v___y_3012_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_code_3001_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_);
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
if (v___y_3012_ == 0)
{
lean_object* v___x_3014_; 
if (v_isShared_2985_ == 0)
{
lean_ctor_set(v___x_2984_, 3, v___y_2988_);
lean_ctor_set(v___x_2984_, 2, v___y_2992_);
v___x_3014_ = v___x_2984_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_name_2978_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v_levelParams_2979_);
lean_ctor_set(v_reuseFailAlloc_3022_, 2, v___y_2992_);
lean_ctor_set(v_reuseFailAlloc_3022_, 3, v___y_2988_);
lean_ctor_set_uint8(v_reuseFailAlloc_3022_, sizeof(void*)*4, v_safe_2982_);
v___x_3014_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
lean_object* v___x_3016_; 
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 0, v___y_3011_);
v___x_3016_ = v___x_3003_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v___y_3011_);
v___x_3016_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
lean_object* v___x_3018_; 
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_3016_);
lean_ctor_set(v___x_2976_, 0, v___x_3014_);
v___x_3018_ = v___x_2976_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3020_; 
v_reuseFailAlloc_3020_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3020_, 0, v___x_3014_);
lean_ctor_set(v_reuseFailAlloc_3020_, 1, v___x_3016_);
lean_ctor_set(v_reuseFailAlloc_3020_, 2, v_inlineAttr_x3f_2974_);
lean_ctor_set_uint8(v_reuseFailAlloc_3020_, sizeof(void*)*3, v_recursive_2973_);
v___x_3018_ = v_reuseFailAlloc_3020_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
uint8_t v_tag_3019_; 
v_tag_3019_ = 0;
struct lean_results_1 _res = {v___x_3018_, v_tag_3019_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3023_; 
lean_del_object(v___x_3003_);
lean_dec(v___y_2992_);
lean_dec(v___y_2988_);
lean_del_object(v___x_2984_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
v_tag_3023_ = 1;
struct lean_results_1 _res = {v___y_3011_, v_tag_3023_};
return _res;
}
}
v___jp_3024_:
{
lean_object* v___x_3039_; lean_object* v___x_3041_; 
v___x_3039_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1);
if (v_isShared_2998_ == 0)
{
lean_ctor_set(v___x_2997_, 9, v_snapshotTasks_3033_);
lean_ctor_set(v___x_2997_, 8, v_infoState_3032_);
lean_ctor_set(v___x_2997_, 7, v_messages_3031_);
lean_ctor_set(v___x_2997_, 6, v_recordedDeps_3030_);
lean_ctor_set(v___x_2997_, 5, v___x_3039_);
lean_ctor_set(v___x_2997_, 4, v_traceState_3029_);
lean_ctor_set(v___x_2997_, 3, v_auxDeclNGen_3028_);
lean_ctor_set(v___x_2997_, 2, v_ngen_3027_);
lean_ctor_set(v___x_2997_, 1, v_nextMacroScope_3026_);
lean_ctor_set(v___x_2997_, 0, v___y_3038_);
v___x_3041_ = v___x_2997_;
goto v_reusejp_3040_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___y_3038_);
lean_ctor_set(v_reuseFailAlloc_3043_, 1, v_nextMacroScope_3026_);
lean_ctor_set(v_reuseFailAlloc_3043_, 2, v_ngen_3027_);
lean_ctor_set(v_reuseFailAlloc_3043_, 3, v_auxDeclNGen_3028_);
lean_ctor_set(v_reuseFailAlloc_3043_, 4, v_traceState_3029_);
lean_ctor_set(v_reuseFailAlloc_3043_, 5, v___x_3039_);
lean_ctor_set(v_reuseFailAlloc_3043_, 6, v_recordedDeps_3030_);
lean_ctor_set(v_reuseFailAlloc_3043_, 7, v_messages_3031_);
lean_ctor_set(v_reuseFailAlloc_3043_, 8, v_infoState_3032_);
lean_ctor_set(v_reuseFailAlloc_3043_, 9, v_snapshotTasks_3033_);
v___x_3041_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3040_;
}
v_reusejp_3040_:
{
lean_object* v___x_3042_; 
v___x_3042_ = lean_st_ref_put(v___y_3034_, v___x_3041_);
v___y_3006_ = v___y_3037_;
v___y_3007_ = v___y_3025_;
v___y_3008_ = v___y_3036_;
v___y_3009_ = v___y_3035_;
v___y_3010_ = v___y_3034_;
goto v___jp_3005_;
}
}
v___jp_3044_:
{
lean_object* v___y_3050_; uint8_t v___y_3051_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v___y_3046_);
v___y_3050_ = _res.v0;
v___y_3051_ = _res.v1;
}
if (v___y_3051_ == 0)
{
uint32_t v_idx_3052_; lean_object* v_env_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; uint8_t v___x_3056_; 
v_idx_3052_ = 0;
v_env_3053_ = lean_st_ref_get_field(v___y_3049_, v_idx_3052_);
v___x_3054_ = lean_array_get_size(v___y_2988_);
v___x_3055_ = lean_unsigned_to_nat(0u);
v___x_3056_ = lean_nat_dec_eq(v___x_3054_, v___x_3055_);
if (v___x_3056_ == 0)
{
uint8_t v_unboxResults_3057_; 
v_unboxResults_3057_ = lean_ctor_get_uint8(v___y_3050_, sizeof(void*)*4 + 3);
lean_dec(v___y_3050_);
if (v_unboxResults_3057_ == 0)
{
lean_dec_ref(v_env_3053_);
lean_del_object(v___x_2997_);
lean_dec_ref(v___x_2991_);
v___y_3006_ = v___y_3045_;
v___y_3007_ = v___y_3046_;
v___y_3008_ = v___y_3047_;
v___y_3009_ = v___y_3048_;
v___y_3010_ = v___y_3049_;
goto v___jp_3005_;
}
else
{
uint8_t v___x_3058_; 
lean_inc(v_name_2978_);
v___x_3058_ = l_Lean_isExport(v_env_3053_, v_name_2978_);
lean_dec_ref(v_env_3053_);
if (v___x_3058_ == 0)
{
lean_object* v___y_3059_; uint8_t v___y_3060_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(v___x_2991_, v___y_3048_, v___y_3049_);
v___y_3059_ = _res.v0;
v___y_3060_ = _res.v1;
}
lean_dec_ref(v___x_2991_);
if (v___y_3060_ == 0)
{
if (lean_obj_tag(v___y_3059_) == 1)
{
lean_object* v_val_3061_; lean_object* v___x_3062_; lean_object* v_env_3063_; lean_object* v_nextMacroScope_3064_; lean_object* v_ngen_3065_; lean_object* v_auxDeclNGen_3066_; lean_object* v_traceState_3067_; lean_object* v_recordedDeps_3068_; lean_object* v_messages_3069_; lean_object* v_infoState_3070_; lean_object* v_snapshotTasks_3071_; lean_object* v___x_3072_; lean_object* v_toEnvExtension_3073_; lean_object* v_addEntryFn_3074_; lean_object* v_asyncMode_3075_; uint8_t v_logWrites_3076_; lean_object* v___x_3077_; lean_object* v___f_3078_; lean_object* v___x_3079_; 
v_val_3061_ = lean_ctor_get(v___y_3059_, 0);
lean_inc(v_val_3061_);
lean_dec_ref_known(v___y_3059_, 1);
v___x_3062_ = lean_st_ref_take(v___y_3049_);
v_env_3063_ = lean_ctor_get(v___x_3062_, 0);
lean_inc_ref(v_env_3063_);
v_nextMacroScope_3064_ = lean_ctor_get(v___x_3062_, 1);
lean_inc(v_nextMacroScope_3064_);
v_ngen_3065_ = lean_ctor_get(v___x_3062_, 2);
lean_inc_ref(v_ngen_3065_);
v_auxDeclNGen_3066_ = lean_ctor_get(v___x_3062_, 3);
lean_inc_ref(v_auxDeclNGen_3066_);
v_traceState_3067_ = lean_ctor_get(v___x_3062_, 4);
lean_inc_ref(v_traceState_3067_);
v_recordedDeps_3068_ = lean_ctor_get(v___x_3062_, 6);
lean_inc_ref(v_recordedDeps_3068_);
v_messages_3069_ = lean_ctor_get(v___x_3062_, 7);
lean_inc_ref(v_messages_3069_);
v_infoState_3070_ = lean_ctor_get(v___x_3062_, 8);
lean_inc_ref(v_infoState_3070_);
v_snapshotTasks_3071_ = lean_ctor_get(v___x_3062_, 9);
lean_inc_ref(v_snapshotTasks_3071_);
lean_dec(v___x_3062_);
v___x_3072_ = l_Lean_Compiler_LCNF_resultLayoutExt;
v_toEnvExtension_3073_ = lean_ctor_get(v___x_3072_, 0);
v_addEntryFn_3074_ = lean_ctor_get(v___x_3072_, 3);
v_asyncMode_3075_ = lean_ctor_get(v_toEnvExtension_3073_, 2);
v_logWrites_3076_ = lean_ctor_get_uint8(v_toEnvExtension_3073_, sizeof(void*)*6);
lean_inc(v_name_2978_);
v___x_3077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3077_, 0, v_name_2978_);
lean_ctor_set(v___x_3077_, 1, v_val_3061_);
lean_inc(v_addEntryFn_3074_);
v___f_3078_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___lam__0), 3, 2);
lean_closure_set(v___f_3078_, 0, v_addEntryFn_3074_);
lean_closure_set(v___f_3078_, 1, v___x_3077_);
v___x_3079_ = lean_box(0);
if (v_logWrites_3076_ == 0)
{
lean_object* v___x_3080_; 
lean_inc_ref(v_toEnvExtension_3073_);
v___x_3080_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3073_, v_env_3063_, v___f_3078_, v_asyncMode_3075_, v___x_3079_, v_unboxResults_3057_);
v___y_3025_ = v___y_3046_;
v_nextMacroScope_3026_ = v_nextMacroScope_3064_;
v_ngen_3027_ = v_ngen_3065_;
v_auxDeclNGen_3028_ = v_auxDeclNGen_3066_;
v_traceState_3029_ = v_traceState_3067_;
v_recordedDeps_3030_ = v_recordedDeps_3068_;
v_messages_3031_ = v_messages_3069_;
v_infoState_3032_ = v_infoState_3070_;
v_snapshotTasks_3033_ = v_snapshotTasks_3071_;
v___y_3034_ = v___y_3049_;
v___y_3035_ = v___y_3048_;
v___y_3036_ = v___y_3047_;
v___y_3037_ = v___y_3045_;
v___y_3038_ = v___x_3080_;
goto v___jp_3024_;
}
else
{
lean_object* v___x_3081_; lean_object* v___x_3082_; 
lean_inc_ref_n(v_toEnvExtension_3073_, 2);
v___x_3081_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3073_, v_env_3063_);
lean_dec_ref(v_env_3063_);
v___x_3082_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3073_, v___x_3081_, v___f_3078_, v_asyncMode_3075_, v___x_3079_, v_unboxResults_3057_);
v___y_3025_ = v___y_3046_;
v_nextMacroScope_3026_ = v_nextMacroScope_3064_;
v_ngen_3027_ = v_ngen_3065_;
v_auxDeclNGen_3028_ = v_auxDeclNGen_3066_;
v_traceState_3029_ = v_traceState_3067_;
v_recordedDeps_3030_ = v_recordedDeps_3068_;
v_messages_3031_ = v_messages_3069_;
v_infoState_3032_ = v_infoState_3070_;
v_snapshotTasks_3033_ = v_snapshotTasks_3071_;
v___y_3034_ = v___y_3049_;
v___y_3035_ = v___y_3048_;
v___y_3036_ = v___y_3047_;
v___y_3037_ = v___y_3045_;
v___y_3038_ = v___x_3082_;
goto v___jp_3024_;
}
}
else
{
lean_dec(v___y_3059_);
lean_del_object(v___x_2997_);
v___y_3006_ = v___y_3045_;
v___y_3007_ = v___y_3046_;
v___y_3008_ = v___y_3047_;
v___y_3009_ = v___y_3048_;
v___y_3010_ = v___y_3049_;
goto v___jp_3005_;
}
}
else
{
uint8_t v_tag_3083_; 
lean_del_object(v___x_3003_);
lean_dec_ref(v_code_3001_);
lean_del_object(v___x_2997_);
lean_dec(v___y_2992_);
lean_dec(v___y_2988_);
lean_del_object(v___x_2984_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
v_tag_3083_ = 1;
struct lean_results_1 _res = {v___y_3059_, v_tag_3083_};
return _res;
}
}
else
{
lean_del_object(v___x_2997_);
lean_dec_ref(v___x_2991_);
v___y_3006_ = v___y_3045_;
v___y_3007_ = v___y_3046_;
v___y_3008_ = v___y_3047_;
v___y_3009_ = v___y_3048_;
v___y_3010_ = v___y_3049_;
goto v___jp_3005_;
}
}
}
else
{
lean_dec_ref(v_env_3053_);
lean_dec(v___y_3050_);
lean_del_object(v___x_2997_);
lean_dec_ref(v___x_2991_);
v___y_3006_ = v___y_3045_;
v___y_3007_ = v___y_3046_;
v___y_3008_ = v___y_3047_;
v___y_3009_ = v___y_3048_;
v___y_3010_ = v___y_3049_;
goto v___jp_3005_;
}
}
else
{
uint8_t v_tag_3084_; 
lean_del_object(v___x_3003_);
lean_dec_ref(v_code_3001_);
lean_del_object(v___x_2997_);
lean_dec(v___y_2992_);
lean_dec_ref(v___x_2991_);
lean_dec(v___y_2988_);
lean_del_object(v___x_2984_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
v_tag_3084_ = 1;
struct lean_results_1 _res = {v___y_3050_, v_tag_3084_};
return _res;
}
}
}
}
else
{
lean_object* v_externAttrData_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3122_; 
lean_del_object(v___x_2997_);
lean_dec_ref(v___x_2991_);
v_externAttrData_3094_ = lean_ctor_get(v_value_2972_, 0);
v_isSharedCheck_3122_ = !lean_is_exclusive(v_value_2972_);
if (v_isSharedCheck_3122_ == 0)
{
v___x_3096_ = v_value_2972_;
v_isShared_3097_ = v_isSharedCheck_3122_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_externAttrData_3094_);
lean_dec(v_value_2972_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3122_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v_resultType_3099_; 
if (v___x_3000_ == 0)
{
v_resultType_3099_ = v___y_2992_;
goto v___jp_3098_;
}
else
{
uint8_t v___x_3110_; 
v___x_3110_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v___y_2992_);
if (v___x_3110_ == 0)
{
lean_object* v___x_3111_; 
lean_dec(v___y_2992_);
v___x_3111_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_specializeProjType___closed__5);
v_resultType_3099_ = v___x_3111_;
goto v___jp_3098_;
}
else
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___y_3119_; uint8_t v___y_3120_; uint8_t v_tag_3121_; 
lean_del_object(v___x_3096_);
lean_dec(v_externAttrData_3094_);
lean_dec(v___y_2988_);
lean_del_object(v___x_2984_);
lean_dec(v_levelParams_2979_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
v___x_3112_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7);
v___x_3113_ = l_Lean_MessageData_ofName(v_name_2978_);
v___x_3114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3114_, 0, v___x_3112_);
lean_ctor_set(v___x_3114_, 1, v___x_3113_);
v___x_3115_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9);
v___x_3116_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3116_, 0, v___x_3114_);
lean_ctor_set(v___x_3116_, 1, v___x_3115_);
v___x_3117_ = l_Lean_MessageData_ofExpr(v___y_2992_);
v___x_3118_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3118_, 0, v___x_3116_);
lean_ctor_set(v___x_3118_, 1, v___x_3117_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_3118_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_);
v___y_3119_ = _res.v0;
v___y_3120_ = _res.v1;
}
v_tag_3121_ = 1;
struct lean_results_1 _res = {v___y_3119_, v_tag_3121_};
return _res;
}
}
v___jp_3098_:
{
lean_object* v___x_3101_; 
if (v_isShared_2985_ == 0)
{
lean_ctor_set(v___x_2984_, 3, v___y_2988_);
lean_ctor_set(v___x_2984_, 2, v_resultType_3099_);
v___x_3101_ = v___x_2984_;
goto v_reusejp_3100_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v_name_2978_);
lean_ctor_set(v_reuseFailAlloc_3109_, 1, v_levelParams_2979_);
lean_ctor_set(v_reuseFailAlloc_3109_, 2, v_resultType_3099_);
lean_ctor_set(v_reuseFailAlloc_3109_, 3, v___y_2988_);
lean_ctor_set_uint8(v_reuseFailAlloc_3109_, sizeof(void*)*4, v_safe_2982_);
v___x_3101_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3100_;
}
v_reusejp_3100_:
{
lean_object* v___x_3103_; 
if (v_isShared_3097_ == 0)
{
v___x_3103_ = v___x_3096_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_externAttrData_3094_);
v___x_3103_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
lean_object* v___x_3105_; 
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_3103_);
lean_ctor_set(v___x_2976_, 0, v___x_3101_);
v___x_3105_ = v___x_2976_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v___x_3101_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v___x_3103_);
lean_ctor_set(v_reuseFailAlloc_3107_, 2, v_inlineAttr_x3f_2974_);
lean_ctor_set_uint8(v_reuseFailAlloc_3107_, sizeof(void*)*3, v_recursive_2973_);
v___x_3105_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
uint8_t v_tag_3106_; 
v_tag_3106_ = 0;
struct lean_results_1 _res = {v___x_3105_, v_tag_3106_};
return _res;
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
uint8_t v_tag_3133_; 
lean_dec_ref(v___x_2991_);
lean_dec(v___y_2988_);
lean_del_object(v___x_2984_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
lean_dec_ref(v_value_2972_);
v_tag_3133_ = 1;
struct lean_results_1 _res = {v___y_2992_, v_tag_3133_};
return _res;
}
}
else
{
uint8_t v_tag_3134_; 
lean_del_object(v___x_2984_);
lean_dec_ref(v_params_2981_);
lean_dec_ref(v_type_2980_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_del_object(v___x_2976_);
lean_dec(v_inlineAttr_x3f_2974_);
lean_dec_ref(v_value_2972_);
v_tag_3134_ = 1;
struct lean_results_1 _res = {v___y_2988_, v_tag_3134_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___boxed(lean_object* v_decl_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_){
_start:
{
lean_object* v_res_3144_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(v_decl_3137_, v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_, v_a_3142_);
v_res_3144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3144_, 0, _res.v0);
}
lean_dec(v_a_3142_);
lean_dec_ref(v_a_3141_);
lean_dec(v_a_3140_);
lean_dec_ref(v_a_3139_);
lean_dec(v_a_3138_);
return v_res_3144_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(lean_object* v_decl_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_){
_start:
{
lean_object* v___y_3152_; uint8_t v___y_3153_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(v_decl_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_);
v___y_3152_ = _res.v0;
v___y_3153_ = _res.v1;
}
if (v___y_3153_ == 0)
{
lean_object* v___y_3154_; uint8_t v___y_3155_; 
lean_inc(v___y_3152_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___y_3152_, v_a_3150_);
v___y_3154_ = _res.v0;
v___y_3155_ = _res.v1;
}
if (v___y_3155_ == 0)
{
uint8_t v_tag_3156_; 
lean_dec(v___y_3154_);
v_tag_3156_ = 0;
struct lean_results_1 _res = {v___y_3152_, v_tag_3156_};
return _res;
}
else
{
uint8_t v_tag_3157_; 
lean_dec(v___y_3152_);
v_tag_3157_ = 1;
struct lean_results_1 _res = {v___y_3154_, v_tag_3157_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3152_, v___y_3153_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go___boxed(lean_object* v_decl_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v_res_3165_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(v_decl_3158_, v_a_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_);
v_res_3165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3165_, 0, _res.v0);
}
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
lean_dec(v_a_3161_);
lean_dec_ref(v_a_3160_);
lean_dec(v_a_3159_);
return v_res_3165_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0(void){
_start:
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; 
v___x_3166_ = lean_box(0);
v___x_3167_ = lean_unsigned_to_nat(16u);
v___x_3168_ = lean_mk_array(v___x_3167_, v___x_3166_);
return v___x_3168_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1(void){
_start:
{
lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3169_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0);
v___x_3170_ = lean_unsigned_to_nat(0u);
v___x_3171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3171_, 0, v___x_3170_);
lean_ctor_set(v___x_3171_, 1, v___x_3169_);
return v___x_3171_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2(void){
_start:
{
lean_object* v___x_3172_; lean_object* v___x_3173_; 
v___x_3172_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1);
v___x_3173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3172_);
lean_ctor_set(v___x_3173_, 1, v___x_3172_);
return v___x_3173_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(lean_object* v_decl_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_){
_start:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___y_3182_; uint8_t v___y_3183_; 
v___x_3180_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2);
v___x_3181_ = lean_st_mk_ref(v___x_3180_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(v_decl_3174_, v___x_3181_, v_a_3175_, v_a_3176_, v_a_3177_, v_a_3178_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
if (v___y_3183_ == 0)
{
lean_object* v___x_3184_; uint8_t v_tag_3185_; 
v___x_3184_ = lean_st_ref_get(v___x_3181_);
lean_dec(v___x_3181_);
lean_dec(v___x_3184_);
v_tag_3185_ = 0;
struct lean_results_1 _res = {v___y_3182_, v_tag_3185_};
return _res;
}
else
{
lean_dec(v___x_3181_);
struct lean_results_1 _res = {v___y_3182_, v___y_3183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___boxed(lean_object* v_decl_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_){
_start:
{
lean_object* v_res_3192_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(v_decl_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_);
v_res_3192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3192_, 0, _res.v0);
}
lean_dec(v_a_3190_);
lean_dec_ref(v_a_3189_);
lean_dec(v_a_3188_);
lean_dec_ref(v_a_3187_);
return v_res_3192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(size_t v_sz_3193_, size_t v_i_3194_, lean_object* v_bs_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_){
_start:
{
uint8_t v___x_3201_; 
v___x_3201_ = lean_usize_dec_lt(v_i_3194_, v_sz_3193_);
if (v___x_3201_ == 0)
{
uint8_t v_tag_3202_; 
v_tag_3202_ = 0;
struct lean_results_1 _res = {v_bs_3195_, v_tag_3202_};
return _res;
}
else
{
lean_object* v_v_3203_; lean_object* v___x_3204_; lean_object* v_bs_x27_3205_; lean_object* v___y_3206_; uint8_t v___y_3207_; 
v_v_3203_ = lean_array_uget(v_bs_3195_, v_i_3194_);
v___x_3204_ = lean_unsigned_to_nat(0u);
v_bs_x27_3205_ = lean_array_uset(v_bs_3195_, v_i_3194_, v___x_3204_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(v_v_3203_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_);
v___y_3206_ = _res.v0;
v___y_3207_ = _res.v1;
}
if (v___y_3207_ == 0)
{
size_t v___x_3208_; size_t v___x_3209_; lean_object* v___x_3210_; 
v___x_3208_ = ((size_t)1ULL);
v___x_3209_ = lean_usize_add(v_i_3194_, v___x_3208_);
v___x_3210_ = lean_array_uset(v_bs_x27_3205_, v_i_3194_, v___y_3206_);
v_i_3194_ = v___x_3209_;
v_bs_3195_ = v___x_3210_;
goto _start;
}
else
{
uint8_t v_tag_3213_; 
lean_dec_ref(v_bs_x27_3205_);
v_tag_3213_ = 1;
struct lean_results_1 _res = {v___y_3206_, v_tag_3213_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0___boxed(lean_object* v_sz_3214_, lean_object* v_i_3215_, lean_object* v_bs_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_){
_start:
{
size_t v_sz_boxed_3222_; size_t v_i_boxed_3223_; lean_object* v_res_3224_; 
v_sz_boxed_3222_ = lean_unbox_usize(v_sz_3214_);
lean_dec(v_sz_3214_);
v_i_boxed_3223_ = lean_unbox_usize(v_i_3215_);
lean_dec(v_i_3215_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(v_sz_boxed_3222_, v_i_boxed_3223_, v_bs_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v_res_3224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3224_, 0, _res.v0);
}
lean_dec(v___y_3220_);
lean_dec_ref(v___y_3219_);
lean_dec(v___y_3218_);
lean_dec_ref(v___y_3217_);
return v_res_3224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpure___lam__0(lean_object* v_x_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_){
_start:
{
size_t v_sz_3231_; size_t v___x_3232_; 
v_sz_3231_ = lean_array_size(v_x_3225_);
v___x_3232_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(v_sz_3231_, v___x_3232_, v_x_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toImpure___lam__0___boxed(lean_object* v_x_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_){
_start:
{
lean_object* v_res_3241_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpure___lam__0(v_x_3235_, v___y_3236_, v___y_3237_, v___y_3238_, v___y_3239_);
v_res_3241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3241_, 0, _res.v0);
}
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3237_);
lean_dec_ref(v___y_3236_);
return v_res_3241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3292_; uint8_t v___x_3293_; lean_object* v___x_3294_; 
v___x_3292_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_));
v___x_3293_ = 1;
v___x_3294_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_3292_, v___x_3293_, v___x_3294_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2____boxed(lean_object* v_a_3297_){
_start:
{
lean_object* v_res_3298_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_();
v_res_3298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3298_, 0, _res.v0);
}
return v_res_3298_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_IR_UnboxResult(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ExportAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ToImpure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_UnboxResult(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr);
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr___regBuiltin___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue = _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue();
lean_mark_persistent(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue);
res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ToImpure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_IR_UnboxResult(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ExportAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ToImpure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_IR_UnboxResult(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToImpure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ToImpure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ToImpure(builtin);
}
#ifdef __cplusplus
}
#endif
