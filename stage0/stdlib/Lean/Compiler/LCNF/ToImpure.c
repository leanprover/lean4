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
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t, lean_object*, lean_object*, uint8_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(lean_object*);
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
lean_object* l_Lean_Expr_getAppFn(lean_object*);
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
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tagged"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 57, 252, 162, 142, 133, 51, 193)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__3_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__6_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__9_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__12_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__15_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__18 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__18_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__18_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__19 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__19_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__20;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__21 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__21_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__21_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__22 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__22_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__23;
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(lean_object* v_arg_784_, lean_object* v_a_785_){
_start:
{
uint8_t v___x_787_; uint8_t v___x_788_; lean_object* v___x_789_; lean_object* v_subst_790_; lean_object* v___x_791_; 
v___x_787_ = 0;
v___x_788_ = 1;
v___x_789_ = lean_st_ref_get(v_a_785_);
v_subst_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc_ref(v_subst_790_);
lean_dec(v___x_789_);
v___x_791_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v___x_787_, v_subst_790_, v_arg_784_, v___x_788_);
lean_dec_ref(v_subst_790_);
if (lean_obj_tag(v___x_791_) == 1)
{
lean_object* v_fvarId_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_800_; 
v_fvarId_792_ = lean_ctor_get(v___x_791_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_791_);
if (v_isSharedCheck_800_ == 0)
{
v___x_794_ = v___x_791_;
v_isShared_795_ = v_isSharedCheck_800_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_fvarId_792_);
lean_dec(v___x_791_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_800_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_797_; 
if (v_isShared_795_ == 0)
{
v___x_797_ = v___x_794_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_fvarId_792_);
v___x_797_ = v_reuseFailAlloc_799_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
uint8_t v_tag_798_; 
v_tag_798_ = 0;
struct lean_results_1 _res = {v___x_797_, v_tag_798_};
return _res;
}
}
}
else
{
lean_object* v___x_801_; uint8_t v_tag_802_; 
lean_dec(v___x_791_);
v___x_801_ = lean_box(0);
v_tag_802_ = 0;
struct lean_results_1 _res = {v___x_801_, v_tag_802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg___boxed(lean_object* v_arg_803_, lean_object* v_a_804_, lean_object* v_a_805_){
_start:
{
lean_object* v_res_806_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_arg_803_, v_a_804_);
v_res_806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_806_, 0, _res.v0);
}
lean_dec(v_a_804_);
return v_res_806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure(lean_object* v_arg_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_){
_start:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_arg_807_, v_a_808_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___boxed(lean_object* v_arg_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure(v_arg_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
lean_dec(v_a_817_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity_spec__0(lean_object* v_msg_824_){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_825_ = l_Lean_instInhabitedExpr;
v___x_826_ = lean_panic_fn_borrowed(v___x_825_, v_msg_824_);
return v___x_826_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3(void){
_start:
{
lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_830_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__2));
v___x_831_ = lean_unsigned_to_nat(11u);
v___x_832_ = lean_unsigned_to_nat(116u);
v___x_833_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__1));
v___x_834_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_835_ = l_mkPanicMessageWithDecl(v___x_834_, v___x_833_, v___x_832_, v___x_831_, v___x_830_);
return v___x_835_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = lean_box(0);
v___x_837_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__1));
v___x_838_ = l_Lean_mkConst(v___x_837_, v___x_836_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(lean_object* v_type_839_, lean_object* v_arity_840_){
_start:
{
lean_object* v___x_844_; uint8_t v___x_845_; 
v___x_844_ = lean_unsigned_to_nat(0u);
v___x_845_ = lean_nat_dec_eq(v_arity_840_, v___x_844_);
if (v___x_845_ == 0)
{
switch(lean_ptr_tag(v_type_839_))
{
case 7:
{
lean_object* v_body_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v_body_846_ = lean_ctor_get(v_type_839_, 2);
v___x_847_ = lean_unsigned_to_nat(1u);
v___x_848_ = lean_nat_sub(v_arity_840_, v___x_847_);
lean_dec(v_arity_840_);
v_type_839_ = v_body_846_;
v_arity_840_ = v___x_848_;
goto _start;
}
case 4:
{
lean_object* v_declName_850_; 
lean_dec(v_arity_840_);
v_declName_850_ = lean_ctor_get(v_type_839_, 0);
if (lean_obj_tag(v_declName_850_) == 1)
{
lean_object* v_pre_851_; 
v_pre_851_ = lean_ctor_get(v_declName_850_, 0);
if (lean_obj_tag(v_pre_851_) == 0)
{
lean_object* v_str_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v_str_852_ = lean_ctor_get(v_declName_850_, 1);
v___x_853_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__0));
v___x_854_ = lean_string_dec_eq(v_str_852_, v___x_853_);
if (v___x_854_ == 0)
{
goto v___jp_841_;
}
else
{
lean_object* v___x_855_; 
v___x_855_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__4);
return v___x_855_;
}
}
else
{
goto v___jp_841_;
}
}
else
{
goto v___jp_841_;
}
}
default: 
{
lean_dec(v_arity_840_);
goto v___jp_841_;
}
}
}
else
{
lean_dec(v_arity_840_);
lean_inc_ref(v_type_839_);
return v_type_839_;
}
v___jp_841_:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__3);
v___x_843_ = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity_spec__0(v___x_842_);
return v___x_843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___boxed(lean_object* v_type_856_, lean_object* v_arity_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(v_type_856_, v_arity_857_);
lean_dec_ref(v_type_856_);
return v_res_858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_lowerResultType(lean_object* v_type_859_, lean_object* v_arity_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(v_type_859_, v_arity_860_);
return l_Lean_Compiler_LCNF_toImpureType(v___x_864_, v_a_861_, v_a_862_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_lowerResultType___boxed(lean_object* v_type_867_, lean_object* v_arity_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_){
_start:
{
lean_object* v_res_872_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_lowerResultType(v_type_867_, v_arity_868_, v_a_869_, v_a_870_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
lean_dec_ref(v_type_867_);
return v_res_872_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(lean_object* v___x_886_, lean_object* v___x_887_, lean_object* v_as_888_, size_t v_sz_889_, size_t v_i_890_, lean_object* v_b_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
uint8_t v___x_895_; 
v___x_895_ = lean_usize_dec_lt(v_i_890_, v_sz_889_);
if (v___x_895_ == 0)
{
uint8_t v_tag_896_; 
v_tag_896_ = 0;
struct lean_results_1 _res = {v_b_891_, v_tag_896_};
return _res;
}
else
{
lean_object* v_a_900_; lean_object* v___x_901_; 
lean_dec_ref(v_b_891_);
v_a_900_ = lean_array_uget_borrowed(v_as_888_, v_i_890_);
lean_inc(v_a_900_);
v___x_901_ = l_Lean_Compiler_getImplementedBy_x3f(v___x_886_, v_a_900_);
if (!lean_is_scalar(v___x_901_))
{
lean_dec_ref_known(v___x_901_, 1);
goto v___jp_897_;
}
else
{
uint8_t v___x_902_; 
lean_inc(v_a_900_);
v___x_902_ = l_Lean_isExtern(v___x_886_, v_a_900_);
if (v___x_902_ == 0)
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___y_905_; uint8_t v___y_906_; 
v___x_903_ = lean_unsigned_to_nat(0u);
v___x_904_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2));
lean_inc(v_a_900_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_a_900_, v___y_892_, v___y_893_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
if (v___y_906_ == 0)
{
lean_object* v_ctorInfo_910_; lean_object* v_size_911_; lean_object* v_usize_912_; lean_object* v_ssize_913_; uint8_t v___x_914_; 
v_ctorInfo_910_ = lean_ctor_get(v___y_905_, 0);
lean_inc_ref(v_ctorInfo_910_);
lean_dec(v___y_905_);
v_size_911_ = lean_ctor_get(v_ctorInfo_910_, 2);
lean_inc(v_size_911_);
v_usize_912_ = lean_ctor_get(v_ctorInfo_910_, 3);
lean_inc(v_usize_912_);
v_ssize_913_ = lean_ctor_get(v_ctorInfo_910_, 4);
lean_inc(v_ssize_913_);
lean_dec_ref(v_ctorInfo_910_);
v___x_914_ = lean_nat_dec_eq(v_size_911_, v___x_887_);
lean_dec(v_size_911_);
if (v___x_914_ == 0)
{
lean_dec(v_ssize_913_);
lean_dec(v_usize_912_);
goto v___jp_907_;
}
else
{
uint8_t v___x_915_; 
v___x_915_ = lean_nat_dec_eq(v_usize_912_, v___x_903_);
lean_dec(v_usize_912_);
if (v___x_915_ == 0)
{
lean_dec(v_ssize_913_);
goto v___jp_907_;
}
else
{
uint8_t v___x_916_; 
v___x_916_ = lean_nat_dec_eq(v_ssize_913_, v___x_903_);
lean_dec(v_ssize_913_);
if (v___x_916_ == 0)
{
goto v___jp_907_;
}
else
{
size_t v___x_917_; size_t v___x_918_; 
v___x_917_ = ((size_t)1ULL);
v___x_918_ = lean_usize_add(v_i_890_, v___x_917_);
v_i_890_ = v___x_918_;
v_b_891_ = v___x_904_;
goto _start;
}
}
}
v___jp_907_:
{
lean_object* v___x_908_; uint8_t v_tag_909_; 
v___x_908_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__4));
v_tag_909_ = 0;
struct lean_results_1 _res = {v___x_908_, v_tag_909_};
return _res;
}
}
else
{
uint8_t v_tag_921_; 
v_tag_921_ = 1;
struct lean_results_1 _res = {v___y_905_, v_tag_921_};
return _res;
}
}
else
{
goto v___jp_897_;
}
}
v___jp_897_:
{
lean_object* v___x_898_; uint8_t v_tag_899_; 
v___x_898_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__1));
v_tag_899_ = 0;
struct lean_results_1 _res = {v___x_898_, v_tag_899_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___boxed(lean_object* v___x_922_, lean_object* v___x_923_, lean_object* v_as_924_, lean_object* v_sz_925_, lean_object* v_i_926_, lean_object* v_b_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
size_t v_sz_boxed_931_; size_t v_i_boxed_932_; lean_object* v_res_933_; 
v_sz_boxed_931_ = lean_unbox_usize(v_sz_925_);
lean_dec(v_sz_925_);
v_i_boxed_932_ = lean_unbox_usize(v_i_926_);
lean_dec(v_i_926_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(v___x_922_, v___x_923_, v_as_924_, v_sz_boxed_931_, v_i_boxed_932_, v_b_927_, v___y_928_, v___y_929_);
v_res_933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_933_, 0, _res.v0);
}
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec_ref(v_as_924_);
lean_dec(v___x_923_);
lean_dec_ref(v___x_922_);
return v_res_933_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(lean_object* v_type_934_, lean_object* v_a_935_, lean_object* v_a_936_){
_start:
{
lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_941_ = l_Lean_Expr_getAppFn(v_type_934_);
v___x_942_ = l_Lean_Expr_constName_x3f(v___x_941_);
lean_dec_ref(v___x_941_);
if (lean_obj_tag(v___x_942_) == 1)
{
lean_object* v_val_943_; lean_object* v___x_944_; lean_object* v_env_948_; uint8_t v___x_949_; 
v_val_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc_n(v_val_943_, 2);
lean_dec_ref_known(v___x_942_, 1);
v___x_944_ = lean_st_ref_get(v_a_936_);
v_env_948_ = lean_ctor_get(v___x_944_, 0);
lean_inc_ref(v_env_948_);
lean_dec(v___x_944_);
v___x_949_ = l_Lean_IR_UnboxResult_hasUnboxAttr(v_env_948_, v_val_943_);
if (v___x_949_ == 0)
{
lean_object* v___x_950_; uint8_t v_tag_951_; 
lean_dec_ref(v_env_948_);
lean_dec(v_val_943_);
v___x_950_ = lean_box(0);
v_tag_951_ = 0;
struct lean_results_1 _res = {v___x_950_, v_tag_951_};
return _res;
}
else
{
uint8_t v___x_952_; lean_object* v___x_953_; 
v___x_952_ = 0;
v___x_953_ = l_Lean_Environment_find_x3f(v_env_948_, v_val_943_, v___x_952_);
if (lean_obj_tag(v___x_953_) == 1)
{
lean_object* v_val_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_1004_; 
v_val_954_ = lean_ctor_get(v___x_953_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_953_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_956_ = v___x_953_;
v_isShared_957_ = v_isSharedCheck_1004_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_val_954_);
lean_dec(v___x_953_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_1004_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
if (lean_obj_tag(v_val_954_) == 5)
{
lean_object* v_val_958_; lean_object* v_ctors_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; uint8_t v___x_963_; 
v_val_958_ = lean_ctor_get(v_val_954_, 0);
lean_inc_ref(v_val_958_);
lean_dec_ref_known(v_val_954_, 1);
v_ctors_959_ = lean_ctor_get(v_val_958_, 4);
lean_inc(v_ctors_959_);
lean_dec_ref(v_val_958_);
v___x_960_ = lean_array_mk(v_ctors_959_);
v___x_961_ = lean_array_get_size(v___x_960_);
v___x_962_ = lean_unsigned_to_nat(2u);
v___x_963_ = lean_nat_dec_lt(v___x_961_, v___x_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_964_ = lean_unsigned_to_nat(256u);
v___x_965_ = lean_nat_dec_lt(v___x_964_, v___x_961_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = l_Lean_mkCasesOnName(v_val_943_);
v___x_967_ = l_Lean_Compiler_getImplementedBy_x3f(v_env_948_, v___x_966_);
if (!lean_is_scalar(v___x_967_))
{
lean_object* v___x_1002_; uint8_t v_tag_1003_; 
lean_dec_ref_known(v___x_967_, 1);
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_env_948_);
v___x_1002_ = lean_box(0);
v_tag_1003_ = 0;
struct lean_results_1 _res = {v___x_1002_, v_tag_1003_};
return _res;
}
else
{
lean_object* v___x_968_; uint8_t v___x_969_; 
v___x_968_ = lean_unsigned_to_nat(0u);
v___x_969_ = lean_nat_dec_lt(v___x_968_, v___x_961_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v_tag_971_; 
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_env_948_);
v___x_970_ = lean_box(0);
v_tag_971_ = 0;
struct lean_results_1 _res = {v___x_970_, v_tag_971_};
return _res;
}
else
{
lean_object* v___x_972_; lean_object* v___y_973_; uint8_t v___y_974_; 
v___x_972_ = lean_array_fget_borrowed(v___x_960_, v___x_968_);
lean_inc(v___x_972_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v___x_972_, v_a_935_, v_a_936_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
if (v___y_974_ == 0)
{
lean_object* v_ctorInfo_975_; lean_object* v_size_976_; uint8_t v___x_977_; 
v_ctorInfo_975_ = lean_ctor_get(v___y_973_, 0);
lean_inc_ref(v_ctorInfo_975_);
lean_dec(v___y_973_);
v_size_976_ = lean_ctor_get(v_ctorInfo_975_, 2);
lean_inc(v_size_976_);
lean_dec_ref(v_ctorInfo_975_);
v___x_977_ = lean_nat_dec_eq(v_size_976_, v___x_968_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; size_t v_sz_979_; size_t v___x_980_; lean_object* v___y_981_; uint8_t v___y_982_; 
v___x_978_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0___closed__2));
v_sz_979_ = lean_array_size(v___x_960_);
v___x_980_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f_spec__0(v_env_948_, v_size_976_, v___x_960_, v_sz_979_, v___x_980_, v___x_978_, v_a_935_, v_a_936_);
v___y_981_ = _res.v0;
v___y_982_ = _res.v1;
}
lean_dec_ref(v_env_948_);
if (v___y_982_ == 0)
{
lean_object* v_fst_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_996_; 
v_fst_983_ = lean_ctor_get(v___y_981_, 0);
v_isSharedCheck_996_ = !lean_is_exclusive(v___y_981_);
if (v_isSharedCheck_996_ == 0)
{
lean_object* v_unused_997_; 
v_unused_997_ = lean_ctor_get(v___y_981_, 1);
lean_dec(v_unused_997_);
v___x_985_ = v___y_981_;
v_isShared_986_ = v_isSharedCheck_996_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_fst_983_);
lean_dec(v___y_981_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_996_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
if (!lean_is_scalar(v_fst_983_))
{
lean_object* v_val_994_; uint8_t v_tag_995_; 
lean_del_object(v___x_985_);
lean_dec(v_size_976_);
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
v_val_994_ = lean_ctor_get(v_fst_983_, 0);
lean_inc(v_val_994_);
lean_dec_ref_known(v_fst_983_, 1);
v_tag_995_ = 0;
struct lean_results_1 _res = {v_val_994_, v_tag_995_};
return _res;
}
else
{
lean_object* v___x_988_; 
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 1, v_size_976_);
lean_ctor_set(v___x_985_, 0, v___x_960_);
v___x_988_ = v___x_985_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v_size_976_);
v___x_988_ = v_reuseFailAlloc_993_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v___x_990_; 
if (v_isShared_957_ == 0)
{
lean_ctor_set(v___x_956_, 0, v___x_988_);
v___x_990_ = v___x_956_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_988_);
v___x_990_ = v_reuseFailAlloc_992_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
uint8_t v_tag_991_; 
v_tag_991_ = 0;
struct lean_results_1 _res = {v___x_990_, v_tag_991_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_998_; 
lean_dec(v_size_976_);
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_981_, v_tag_998_};
return _res;
}
}
else
{
lean_object* v___x_999_; uint8_t v_tag_1000_; 
lean_dec(v_size_976_);
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_env_948_);
v___x_999_ = lean_box(0);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___x_999_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1001_; 
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_env_948_);
v_tag_1001_ = 1;
struct lean_results_1 _res = {v___y_973_, v_tag_1001_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_env_948_);
lean_dec(v_val_943_);
goto v___jp_945_;
}
}
else
{
lean_dec_ref(v___x_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_env_948_);
lean_dec(v_val_943_);
goto v___jp_945_;
}
}
else
{
lean_del_object(v___x_956_);
lean_dec(v_val_954_);
lean_dec_ref(v_env_948_);
lean_dec(v_val_943_);
goto v___jp_938_;
}
}
}
else
{
lean_dec(v___x_953_);
lean_dec_ref(v_env_948_);
lean_dec(v_val_943_);
goto v___jp_938_;
}
}
v___jp_945_:
{
lean_object* v___x_946_; uint8_t v_tag_947_; 
v___x_946_ = lean_box(0);
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
}
else
{
lean_object* v___x_1005_; uint8_t v_tag_1006_; 
lean_dec(v___x_942_);
v___x_1005_ = lean_box(0);
v_tag_1006_ = 0;
struct lean_results_1 _res = {v___x_1005_, v_tag_1006_};
return _res;
}
v___jp_938_:
{
lean_object* v___x_939_; uint8_t v_tag_940_; 
v___x_939_ = lean_box(0);
v_tag_940_ = 0;
struct lean_results_1 _res = {v___x_939_, v_tag_940_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f___boxed(lean_object* v_type_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_){
_start:
{
lean_object* v_res_1011_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(v_type_1007_, v_a_1008_, v_a_1009_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v_a_1009_);
lean_dec_ref(v_a_1008_);
lean_dec_ref(v_type_1007_);
return v_res_1011_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2(void){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1015_ = lean_box(0);
v___x_1016_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__1));
v___x_1017_ = l_Lean_Expr_const___override(v___x_1016_, v___x_1015_);
return v___x_1017_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5(void){
_start:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1021_ = lean_box(0);
v___x_1022_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__4));
v___x_1023_ = l_Lean_Expr_const___override(v___x_1022_, v___x_1021_);
return v___x_1023_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8(void){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1027_ = lean_box(0);
v___x_1028_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__7));
v___x_1029_ = l_Lean_Expr_const___override(v___x_1028_, v___x_1027_);
return v___x_1029_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1033_ = lean_box(0);
v___x_1034_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__10));
v___x_1035_ = l_Lean_Expr_const___override(v___x_1034_, v___x_1033_);
return v___x_1035_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14(void){
_start:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1039_ = lean_box(0);
v___x_1040_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__13));
v___x_1041_ = l_Lean_Expr_const___override(v___x_1040_, v___x_1039_);
return v___x_1041_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17(void){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1045_ = lean_box(0);
v___x_1046_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__16));
v___x_1047_ = l_Lean_Expr_const___override(v___x_1046_, v___x_1045_);
return v___x_1047_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__20(void){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1051_ = lean_box(0);
v___x_1052_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__19));
v___x_1053_ = l_Lean_Expr_const___override(v___x_1052_, v___x_1051_);
return v___x_1053_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__23(void){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1057_ = lean_box(0);
v___x_1058_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__22));
v___x_1059_ = l_Lean_Expr_const___override(v___x_1058_, v___x_1057_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(lean_object* v_v_1060_){
_start:
{
switch(lean_ptr_tag(v_v_1060_))
{
case 0:
{
lean_object* v_val_1061_; uint8_t v___x_1062_; 
v_val_1061_ = lean_ctor_get(v_v_1060_, 0);
v___x_1062_ = l_Lean_Compiler_LCNF_Nat_isPossibleRef(v_val_1061_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; 
v___x_1063_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2);
return v___x_1063_;
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5);
return v___x_1064_;
}
}
case 2:
{
lean_object* v___x_1065_; 
v___x_1065_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__8);
return v___x_1065_;
}
case 3:
{
lean_object* v___x_1066_; 
v___x_1066_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__11);
return v___x_1066_;
}
case 4:
{
lean_object* v___x_1067_; 
v___x_1067_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__14);
return v___x_1067_;
}
case 5:
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__17);
return v___x_1068_;
}
case 6:
{
lean_object* v___x_1069_; 
v___x_1069_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj___closed__6);
return v___x_1069_;
}
case 8:
{
lean_object* v___x_1070_; 
v___x_1070_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__20, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__20_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__20);
return v___x_1070_;
}
case 9:
{
lean_object* v___x_1071_; 
v___x_1071_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__23, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__23_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__23);
return v___x_1071_;
}
default: 
{
lean_object* v___x_1072_; 
v___x_1072_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
return v___x_1072_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___boxed(lean_object* v_v_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(v_v_1073_);
lean_dec_ref(v_v_1073_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(lean_object* v_as_1075_, size_t v_i_1076_, size_t v_stop_1077_, lean_object* v_b_1078_){
_start:
{
lean_object* v___y_1080_; uint8_t v___x_1084_; 
v___x_1084_ = lean_usize_dec_eq(v_i_1076_, v_stop_1077_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v_snd_1086_; uint8_t v___x_1087_; 
v___x_1085_ = lean_array_uget_borrowed(v_as_1075_, v_i_1076_);
v_snd_1086_ = lean_ctor_get(v___x_1085_, 1);
v___x_1087_ = lean_unbox(v_snd_1086_);
if (v___x_1087_ == 0)
{
v___y_1080_ = v_b_1078_;
goto v___jp_1079_;
}
else
{
lean_object* v_fst_1088_; lean_object* v___x_1089_; 
v_fst_1088_ = lean_ctor_get(v___x_1085_, 0);
lean_inc(v_fst_1088_);
v___x_1089_ = lean_array_push(v_b_1078_, v_fst_1088_);
v___y_1080_ = v___x_1089_;
goto v___jp_1079_;
}
}
else
{
return v_b_1078_;
}
v___jp_1079_:
{
size_t v___x_1081_; size_t v___x_1082_; 
v___x_1081_ = ((size_t)1ULL);
v___x_1082_ = lean_usize_add(v_i_1076_, v___x_1081_);
v_i_1076_ = v___x_1082_;
v_b_1078_ = v___y_1080_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4___boxed(lean_object* v_as_1090_, lean_object* v_i_1091_, lean_object* v_stop_1092_, lean_object* v_b_1093_){
_start:
{
size_t v_i_boxed_1094_; size_t v_stop_boxed_1095_; lean_object* v_res_1096_; 
v_i_boxed_1094_ = lean_unbox_usize(v_i_1091_);
lean_dec(v_i_1091_);
v_stop_boxed_1095_ = lean_unbox_usize(v_stop_1092_);
lean_dec(v_stop_1092_);
v_res_1096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(v_as_1090_, v_i_boxed_1094_, v_stop_boxed_1095_, v_b_1093_);
lean_dec_ref(v_as_1090_);
return v_res_1096_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1097_; 
v___x_1097_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(lean_object* v_msg_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v___x_1105_; lean_object* v_toApplicative_1106_; lean_object* v_toFunctor_1107_; lean_object* v_toSeq_1108_; lean_object* v_toSeqLeft_1109_; lean_object* v_toSeqRight_1110_; lean_object* v___f_1111_; lean_object* v___f_1112_; lean_object* v___f_1113_; lean_object* v___f_1114_; lean_object* v___x_1115_; lean_object* v___f_1116_; lean_object* v___f_1117_; lean_object* v___f_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v_toApplicative_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1154_; 
v___x_1105_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__1);
v_toApplicative_1106_ = lean_ctor_get(v___x_1105_, 0);
v_toFunctor_1107_ = lean_ctor_get(v_toApplicative_1106_, 0);
v_toSeq_1108_ = lean_ctor_get(v_toApplicative_1106_, 2);
v_toSeqLeft_1109_ = lean_ctor_get(v_toApplicative_1106_, 3);
v_toSeqRight_1110_ = lean_ctor_get(v_toApplicative_1106_, 4);
v___f_1111_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__2));
v___f_1112_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__3));
lean_inc_ref_n(v_toFunctor_1107_, 2);
v___f_1113_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1113_, 0, v_toFunctor_1107_);
v___f_1114_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1114_, 0, v_toFunctor_1107_);
v___x_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___f_1113_);
lean_ctor_set(v___x_1115_, 1, v___f_1114_);
lean_inc(v_toSeqRight_1110_);
v___f_1116_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1116_, 0, v_toSeqRight_1110_);
lean_inc(v_toSeqLeft_1109_);
v___f_1117_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1117_, 0, v_toSeqLeft_1109_);
lean_inc(v_toSeq_1108_);
v___f_1118_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1118_, 0, v_toSeq_1108_);
v___x_1119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1115_);
lean_ctor_set(v___x_1119_, 1, v___f_1111_);
lean_ctor_set(v___x_1119_, 2, v___f_1118_);
lean_ctor_set(v___x_1119_, 3, v___f_1117_);
lean_ctor_set(v___x_1119_, 4, v___f_1116_);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
lean_ctor_set(v___x_1120_, 1, v___f_1112_);
v___x_1121_ = l_StateRefT_x27_instMonad___redArg(v___x_1120_);
v_toApplicative_1122_ = lean_ctor_get(v___x_1121_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1121_);
if (v_isSharedCheck_1154_ == 0)
{
lean_object* v_unused_1155_; 
v_unused_1155_ = lean_ctor_get(v___x_1121_, 1);
lean_dec(v_unused_1155_);
v___x_1124_ = v___x_1121_;
v_isShared_1125_ = v_isSharedCheck_1154_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_toApplicative_1122_);
lean_dec(v___x_1121_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1154_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v_toFunctor_1126_; lean_object* v_toSeq_1127_; lean_object* v_toSeqLeft_1128_; lean_object* v_toSeqRight_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1152_; 
v_toFunctor_1126_ = lean_ctor_get(v_toApplicative_1122_, 0);
v_toSeq_1127_ = lean_ctor_get(v_toApplicative_1122_, 2);
v_toSeqLeft_1128_ = lean_ctor_get(v_toApplicative_1122_, 3);
v_toSeqRight_1129_ = lean_ctor_get(v_toApplicative_1122_, 4);
v_isSharedCheck_1152_ = !lean_is_exclusive(v_toApplicative_1122_);
if (v_isSharedCheck_1152_ == 0)
{
lean_object* v_unused_1153_; 
v_unused_1153_ = lean_ctor_get(v_toApplicative_1122_, 1);
lean_dec(v_unused_1153_);
v___x_1131_ = v_toApplicative_1122_;
v_isShared_1132_ = v_isSharedCheck_1152_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_toSeqRight_1129_);
lean_inc(v_toSeqLeft_1128_);
lean_inc(v_toSeq_1127_);
lean_inc(v_toFunctor_1126_);
lean_dec(v_toApplicative_1122_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1152_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___f_1133_; lean_object* v___f_1134_; lean_object* v___f_1135_; lean_object* v___f_1136_; lean_object* v___x_1137_; lean_object* v___f_1138_; lean_object* v___f_1139_; lean_object* v___f_1140_; lean_object* v___x_1142_; 
v___f_1133_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__5));
v___f_1134_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___closed__6));
lean_inc_ref(v_toFunctor_1126_);
v___f_1135_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1135_, 0, v_toFunctor_1126_);
v___f_1136_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1136_, 0, v_toFunctor_1126_);
v___x_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1137_, 0, v___f_1135_);
lean_ctor_set(v___x_1137_, 1, v___f_1136_);
v___f_1138_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1138_, 0, v_toSeqRight_1129_);
v___f_1139_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1139_, 0, v_toSeqLeft_1128_);
v___f_1140_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1140_, 0, v_toSeq_1127_);
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 4, v___f_1138_);
lean_ctor_set(v___x_1131_, 3, v___f_1139_);
lean_ctor_set(v___x_1131_, 2, v___f_1140_);
lean_ctor_set(v___x_1131_, 1, v___f_1133_);
lean_ctor_set(v___x_1131_, 0, v___x_1137_);
v___x_1142_ = v___x_1131_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1137_);
lean_ctor_set(v_reuseFailAlloc_1151_, 1, v___f_1133_);
lean_ctor_set(v_reuseFailAlloc_1151_, 2, v___f_1140_);
lean_ctor_set(v_reuseFailAlloc_1151_, 3, v___f_1139_);
lean_ctor_set(v_reuseFailAlloc_1151_, 4, v___f_1138_);
v___x_1142_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1144_; 
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 1, v___f_1134_);
lean_ctor_set(v___x_1124_, 0, v___x_1142_);
v___x_1144_ = v___x_1124_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v___f_1134_);
v___x_1144_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_34443__overap_1148_; lean_object* v___x_1149_; 
v___x_1145_ = l_StateRefT_x27_instMonad___redArg(v___x_1144_);
v___x_1146_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___closed__0);
v___x_1147_ = l_instInhabitedOfMonad___redArg(v___x_1145_, v___x_1146_);
v___x_34443__overap_1148_ = lean_panic_fn_borrowed(v___x_1147_, v_msg_1098_);
lean_dec(v___x_1147_);
lean_inc(v___y_1103_);
lean_inc_ref(v___y_1102_);
lean_inc(v___y_1101_);
lean_inc_ref(v___y_1100_);
lean_inc(v___y_1099_);
v___x_1149_ = lean_apply_6(v___x_34443__overap_1148_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1149_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1149_);
lean_dec_ref(v___x_1149_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0___boxed(lean_object* v_msg_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v_res_1163_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v_msg_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_);
v_res_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1163_, 0, _res.v0);
}
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(lean_object* v_as_1164_, size_t v_i_1165_, size_t v_stop_1166_, lean_object* v_b_1167_){
_start:
{
lean_object* v___y_1169_; uint8_t v___x_1173_; 
v___x_1173_ = lean_usize_dec_eq(v_i_1165_, v_stop_1166_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1174_ = lean_array_uget_borrowed(v_as_1164_, v_i_1165_);
v___x_1175_ = l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(v___x_1174_);
v___x_1176_ = lean_nat_dec_le(v_b_1167_, v___x_1175_);
if (v___x_1176_ == 0)
{
lean_dec(v___x_1175_);
v___y_1169_ = v_b_1167_;
goto v___jp_1168_;
}
else
{
lean_dec(v_b_1167_);
v___y_1169_ = v___x_1175_;
goto v___jp_1168_;
}
}
else
{
return v_b_1167_;
}
v___jp_1168_:
{
size_t v___x_1170_; size_t v___x_1171_; 
v___x_1170_ = ((size_t)1ULL);
v___x_1171_ = lean_usize_add(v_i_1165_, v___x_1170_);
v_i_1165_ = v___x_1171_;
v_b_1167_ = v___y_1169_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10___boxed(lean_object* v_as_1177_, lean_object* v_i_1178_, lean_object* v_stop_1179_, lean_object* v_b_1180_){
_start:
{
size_t v_i_boxed_1181_; size_t v_stop_boxed_1182_; lean_object* v_res_1183_; 
v_i_boxed_1181_ = lean_unbox_usize(v_i_1178_);
lean_dec(v_i_1178_);
v_stop_boxed_1182_ = lean_unbox_usize(v_stop_1179_);
lean_dec(v_stop_1179_);
v_res_1183_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(v_as_1177_, v_i_boxed_1181_, v_stop_boxed_1182_, v_b_1180_);
lean_dec_ref(v_as_1177_);
return v_res_1183_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_1184_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(lean_object* v_upperBound_1185_, lean_object* v_params_1186_, lean_object* v___x_1187_, lean_object* v_discr_1188_, lean_object* v_a_1189_, lean_object* v_b_1190_, lean_object* v___y_1191_){
_start:
{
lean_object* v_a_1194_; uint8_t v___x_1199_; 
v___x_1199_ = lean_nat_dec_lt(v_a_1189_, v_upperBound_1185_);
if (v___x_1199_ == 0)
{
uint8_t v_tag_1200_; 
lean_dec(v_a_1189_);
lean_dec(v_discr_1188_);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v_b_1190_, v_tag_1200_};
return _res;
}
else
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; uint8_t v___x_1204_; 
v___x_1201_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___closed__0);
v___x_1202_ = lean_box(0);
v___x_1203_ = lean_array_get_borrowed(v___x_1201_, v_params_1186_, v_a_1189_);
v___x_1204_ = lean_nat_dec_eq(v_a_1189_, v___x_1187_);
if (v___x_1204_ == 0)
{
lean_object* v_fvarId_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v_subst_1208_; lean_object* v_jpParamMask_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1218_; 
v_fvarId_1205_ = lean_ctor_get(v___x_1203_, 0);
v___x_1206_ = lean_box(0);
v___x_1207_ = lean_st_ref_take(v___y_1191_);
v_subst_1208_ = lean_ctor_get(v___x_1207_, 0);
v_jpParamMask_1209_ = lean_ctor_get(v___x_1207_, 1);
v_isSharedCheck_1218_ = !lean_is_exclusive(v___x_1207_);
if (v_isSharedCheck_1218_ == 0)
{
v___x_1211_ = v___x_1207_;
v_isShared_1212_ = v_isSharedCheck_1218_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_jpParamMask_1209_);
lean_inc(v_subst_1208_);
lean_dec(v___x_1207_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1218_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1213_; lean_object* v___x_1215_; 
lean_inc(v_fvarId_1205_);
v___x_1213_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1208_, v_fvarId_1205_, v___x_1206_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 0, v___x_1213_);
v___x_1215_ = v___x_1211_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v_jpParamMask_1209_);
v___x_1215_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1216_; 
v___x_1216_ = lean_st_ref_put(v___y_1191_, v___x_1215_);
v_a_1194_ = v___x_1202_;
goto v___jp_1193_;
}
}
}
else
{
lean_object* v_fvarId_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v_subst_1222_; lean_object* v_jpParamMask_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1232_; 
v_fvarId_1219_ = lean_ctor_get(v___x_1203_, 0);
lean_inc(v_discr_1188_);
v___x_1220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1220_, 0, v_discr_1188_);
v___x_1221_ = lean_st_ref_take(v___y_1191_);
v_subst_1222_ = lean_ctor_get(v___x_1221_, 0);
v_jpParamMask_1223_ = lean_ctor_get(v___x_1221_, 1);
v_isSharedCheck_1232_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1225_ = v___x_1221_;
v_isShared_1226_ = v_isSharedCheck_1232_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_jpParamMask_1223_);
lean_inc(v_subst_1222_);
lean_dec(v___x_1221_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1232_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1227_; lean_object* v___x_1229_; 
lean_inc(v_fvarId_1219_);
v___x_1227_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1222_, v_fvarId_1219_, v___x_1220_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v___x_1227_);
v___x_1229_ = v___x_1225_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_jpParamMask_1223_);
v___x_1229_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
lean_object* v___x_1230_; 
v___x_1230_ = lean_st_ref_put(v___y_1191_, v___x_1229_);
v_a_1194_ = v___x_1202_;
goto v___jp_1193_;
}
}
}
}
v___jp_1193_:
{
lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_add(v_a_1189_, v___x_1195_);
lean_dec(v_a_1189_);
v_a_1189_ = v___x_1196_;
v_b_1190_ = v_a_1194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg___boxed(lean_object* v_upperBound_1233_, lean_object* v_params_1234_, lean_object* v___x_1235_, lean_object* v_discr_1236_, lean_object* v_a_1237_, lean_object* v_b_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(v_upperBound_1233_, v_params_1234_, v___x_1235_, v_discr_1236_, v_a_1237_, v_b_1238_, v___y_1239_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec(v___y_1239_);
lean_dec(v___x_1235_);
lean_dec_ref(v_params_1234_);
lean_dec(v_upperBound_1233_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(size_t v_sz_1242_, size_t v_i_1243_, lean_object* v_bs_1244_){
_start:
{
uint8_t v___x_1245_; 
v___x_1245_ = lean_usize_dec_lt(v_i_1243_, v_sz_1242_);
if (v___x_1245_ == 0)
{
return v_bs_1244_;
}
else
{
lean_object* v_v_1246_; lean_object* v_type_1247_; lean_object* v___x_1248_; lean_object* v_bs_x27_1249_; uint8_t v___y_1251_; uint8_t v___x_1257_; 
v_v_1246_ = lean_array_uget_borrowed(v_bs_1244_, v_i_1243_);
v_type_1247_ = lean_ctor_get(v_v_1246_, 2);
lean_inc_ref(v_type_1247_);
v___x_1248_ = lean_unsigned_to_nat(0u);
v_bs_x27_1249_ = lean_array_uset(v_bs_1244_, v_i_1243_, v___x_1248_);
v___x_1257_ = l_Lean_Expr_isVoid(v_type_1247_);
if (v___x_1257_ == 0)
{
uint8_t v___x_1258_; 
v___x_1258_ = l_Lean_Expr_isErased(v_type_1247_);
lean_dec_ref(v_type_1247_);
if (v___x_1258_ == 0)
{
v___y_1251_ = v___x_1245_;
goto v___jp_1250_;
}
else
{
v___y_1251_ = v___x_1257_;
goto v___jp_1250_;
}
}
else
{
uint8_t v___x_1259_; 
lean_dec_ref(v_type_1247_);
v___x_1259_ = 0;
v___y_1251_ = v___x_1259_;
goto v___jp_1250_;
}
v___jp_1250_:
{
size_t v___x_1252_; size_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1243_, v___x_1252_);
v___x_1254_ = lean_box(v___y_1251_);
v___x_1255_ = lean_array_uset(v_bs_x27_1249_, v_i_1243_, v___x_1254_);
v_i_1243_ = v___x_1253_;
v_bs_1244_ = v___x_1255_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3___boxed(lean_object* v_sz_1260_, lean_object* v_i_1261_, lean_object* v_bs_1262_){
_start:
{
size_t v_sz_boxed_1263_; size_t v_i_boxed_1264_; lean_object* v_res_1265_; 
v_sz_boxed_1263_ = lean_unbox_usize(v_sz_1260_);
lean_dec(v_sz_1260_);
v_i_boxed_1264_ = lean_unbox_usize(v_i_1261_);
lean_dec(v_i_1261_);
v_res_1265_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(v_sz_boxed_1263_, v_i_boxed_1264_, v_bs_1262_);
return v_res_1265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(size_t v_sz_1266_, size_t v_i_1267_, lean_object* v_bs_1268_, lean_object* v___y_1269_){
_start:
{
uint8_t v___x_1271_; 
v___x_1271_ = lean_usize_dec_lt(v_i_1267_, v_sz_1266_);
if (v___x_1271_ == 0)
{
uint8_t v_tag_1272_; 
v_tag_1272_ = 0;
struct lean_results_1 _res = {v_bs_1268_, v_tag_1272_};
return _res;
}
else
{
lean_object* v_v_1273_; lean_object* v___x_1274_; lean_object* v_bs_x27_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v_v_1273_ = lean_array_uget(v_bs_1268_, v_i_1267_);
v___x_1274_ = lean_unsigned_to_nat(0u);
v_bs_x27_1275_ = lean_array_uset(v_bs_1268_, v_i_1267_, v___x_1274_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_v_1273_, v___y_1269_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
size_t v___x_1278_; size_t v___x_1279_; lean_object* v___x_1280_; 
v___x_1278_ = ((size_t)1ULL);
v___x_1279_ = lean_usize_add(v_i_1267_, v___x_1278_);
v___x_1280_ = lean_array_uset(v_bs_x27_1275_, v_i_1267_, v___y_1276_);
v_i_1267_ = v___x_1279_;
v_bs_1268_ = v___x_1280_;
goto _start;
}
else
{
uint8_t v_tag_1283_; 
lean_dec_ref(v_bs_x27_1275_);
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1283_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg___boxed(lean_object* v_sz_1284_, lean_object* v_i_1285_, lean_object* v_bs_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_){
_start:
{
size_t v_sz_boxed_1289_; size_t v_i_boxed_1290_; lean_object* v_res_1291_; 
v_sz_boxed_1289_ = lean_unbox_usize(v_sz_1284_);
lean_dec(v_sz_1284_);
v_i_boxed_1290_ = lean_unbox_usize(v_i_1285_);
lean_dec(v_i_1285_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_boxed_1289_, v_i_boxed_1290_, v_bs_1286_, v___y_1287_);
v_res_1291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1291_, 0, _res.v0);
}
lean_dec(v___y_1287_);
return v_res_1291_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(lean_object* v_upperBound_1292_, lean_object* v_fieldInfo_1293_, lean_object* v___x_1294_, lean_object* v_a_1295_, lean_object* v_b_1296_){
_start:
{
lean_object* v_a_1299_; uint8_t v___x_1304_; 
v___x_1304_ = lean_nat_dec_lt(v_a_1295_, v_upperBound_1292_);
if (v___x_1304_ == 0)
{
uint8_t v_tag_1305_; 
lean_dec(v_a_1295_);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v_b_1296_, v_tag_1305_};
return _res;
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_array_fget_borrowed(v_fieldInfo_1293_, v_a_1295_);
switch(lean_obj_tag(v___x_1306_))
{
case 1:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1307_ = lean_box(0);
v___x_1308_ = lean_array_get_borrowed(v___x_1307_, v___x_1294_, v_a_1295_);
lean_inc(v___x_1308_);
v___x_1309_ = lean_array_push(v_b_1296_, v___x_1308_);
v_a_1299_ = v___x_1309_;
goto v___jp_1298_;
}
case 5:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1310_ = lean_box(0);
v___x_1311_ = lean_array_get_borrowed(v___x_1310_, v___x_1294_, v_a_1295_);
lean_inc(v___x_1311_);
v___x_1312_ = lean_array_push(v_b_1296_, v___x_1311_);
v_a_1299_ = v___x_1312_;
goto v___jp_1298_;
}
default: 
{
v_a_1299_ = v_b_1296_;
goto v___jp_1298_;
}
}
}
v___jp_1298_:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1300_ = lean_unsigned_to_nat(1u);
v___x_1301_ = lean_nat_add(v_a_1295_, v___x_1300_);
lean_dec(v_a_1295_);
v_a_1295_ = v___x_1301_;
v_b_1296_ = v_a_1299_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg___boxed(lean_object* v_upperBound_1313_, lean_object* v_fieldInfo_1314_, lean_object* v___x_1315_, lean_object* v_a_1316_, lean_object* v_b_1317_, lean_object* v___y_1318_){
_start:
{
lean_object* v_res_1319_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(v_upperBound_1313_, v_fieldInfo_1314_, v___x_1315_, v_a_1316_, v_b_1317_);
v_res_1319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1319_, 0, _res.v0);
}
lean_dec_ref(v___x_1315_);
lean_dec_ref(v_fieldInfo_1314_);
lean_dec(v_upperBound_1313_);
return v_res_1319_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_1320_; 
v___x_1320_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1320_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0);
v___x_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
return v___x_1322_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1323_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__1);
v___x_1324_ = lean_unsigned_to_nat(0u);
v___x_1325_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
lean_ctor_set(v___x_1325_, 1, v___x_1324_);
lean_ctor_set(v___x_1325_, 2, v___x_1324_);
lean_ctor_set(v___x_1325_, 3, v___x_1324_);
lean_ctor_set(v___x_1325_, 4, v___x_1323_);
lean_ctor_set(v___x_1325_, 5, v___x_1323_);
lean_ctor_set(v___x_1325_, 6, v___x_1323_);
lean_ctor_set(v___x_1325_, 7, v___x_1323_);
lean_ctor_set(v___x_1325_, 8, v___x_1323_);
lean_ctor_set(v___x_1325_, 9, v___x_1323_);
lean_ctor_set(v___x_1325_, 10, v___x_1323_);
return v___x_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(lean_object* v_msg_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_ref_1332_; lean_object* v___x_1333_; lean_object* v_env_1334_; lean_object* v___x_1335_; lean_object* v___y_1336_; uint8_t v___y_1337_; 
v_ref_1332_ = lean_ctor_get(v___y_1329_, 2);
v___x_1333_ = lean_st_ref_get(v___y_1330_);
v_env_1334_ = lean_ctor_get(v___x_1333_, 0);
lean_inc_ref(v_env_1334_);
lean_dec(v___x_1333_);
v___x_1335_ = lean_st_ref_get(v___y_1328_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_1327_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v_lctx_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1352_; 
v_lctx_1338_ = lean_ctor_get(v___x_1335_, 0);
v_isSharedCheck_1352_ = !lean_is_exclusive(v___x_1335_);
if (v_isSharedCheck_1352_ == 0)
{
lean_object* v_unused_1353_; 
v_unused_1353_ = lean_ctor_get(v___x_1335_, 1);
lean_dec(v_unused_1353_);
v___x_1340_ = v___x_1335_;
v_isShared_1341_ = v_isSharedCheck_1352_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_lctx_1338_);
lean_dec(v___x_1335_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1352_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
uint8_t v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1348_; 
v___x_1342_ = lean_unbox(v___y_1336_);
lean_dec(v___y_1336_);
v___x_1343_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1338_, v___x_1342_);
lean_dec_ref(v_lctx_1338_);
v___x_1344_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1329_);
v___x_1345_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__2);
v___x_1346_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1346_, 0, v_env_1334_);
lean_ctor_set(v___x_1346_, 1, v___x_1345_);
lean_ctor_set(v___x_1346_, 2, v___x_1343_);
lean_ctor_set(v___x_1346_, 3, v___x_1344_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set_tag(v___x_1340_, 4);
lean_ctor_set(v___x_1340_, 1, v_msg_1326_);
lean_ctor_set(v___x_1340_, 0, v___x_1346_);
v___x_1348_ = v___x_1340_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v___x_1346_);
lean_ctor_set(v_reuseFailAlloc_1351_, 1, v_msg_1326_);
v___x_1348_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; uint8_t v_tag_1350_; 
lean_inc(v_ref_1332_);
v___x_1349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1349_, 0, v_ref_1332_);
lean_ctor_set(v___x_1349_, 1, v___x_1348_);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___x_1349_, v_tag_1350_};
return _res;
}
}
}
else
{
uint8_t v_tag_1354_; 
lean_dec(v___x_1335_);
lean_dec_ref(v_env_1334_);
lean_dec_ref(v_msg_1326_);
v_tag_1354_ = 1;
struct lean_results_1 _res = {v___y_1336_, v_tag_1354_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___boxed(lean_object* v_msg_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
lean_object* v_res_1361_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v_msg_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(lean_object* v_as_1362_, size_t v_i_1363_, size_t v_stop_1364_, lean_object* v_b_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_a_1369_; uint8_t v___x_1374_; 
v___x_1374_ = lean_usize_dec_eq(v_i_1363_, v_stop_1364_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; lean_object* v_snd_1376_; uint8_t v___x_1377_; 
v___x_1375_ = lean_array_uget_borrowed(v_as_1362_, v_i_1363_);
v_snd_1376_ = lean_ctor_get(v___x_1375_, 1);
v___x_1377_ = lean_unbox(v_snd_1376_);
if (v___x_1377_ == 0)
{
v_a_1369_ = v_b_1365_;
goto v___jp_1368_;
}
else
{
lean_object* v_fst_1378_; lean_object* v___y_1379_; uint8_t v___y_1380_; 
v_fst_1378_ = lean_ctor_get(v___x_1375_, 0);
lean_inc(v_fst_1378_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Arg_toImpure___redArg(v_fst_1378_, v___y_1366_);
v___y_1379_ = _res.v0;
v___y_1380_ = _res.v1;
}
if (v___y_1380_ == 0)
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_array_push(v_b_1365_, v___y_1379_);
v_a_1369_ = v___x_1381_;
goto v___jp_1368_;
}
else
{
uint8_t v_tag_1382_; 
lean_dec_ref(v_b_1365_);
v_tag_1382_ = 1;
struct lean_results_1 _res = {v___y_1379_, v_tag_1382_};
return _res;
}
}
}
else
{
uint8_t v_tag_1383_; 
v_tag_1383_ = 0;
struct lean_results_1 _res = {v_b_1365_, v_tag_1383_};
return _res;
}
v___jp_1368_:
{
size_t v___x_1370_; size_t v___x_1371_; 
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1363_, v___x_1370_);
v_i_1363_ = v___x_1371_;
v_b_1365_ = v_a_1369_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg___boxed(lean_object* v_as_1384_, lean_object* v_i_1385_, lean_object* v_stop_1386_, lean_object* v_b_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
size_t v_i_boxed_1390_; size_t v_stop_boxed_1391_; lean_object* v_res_1392_; 
v_i_boxed_1390_ = lean_unbox_usize(v_i_1385_);
lean_dec(v_i_1385_);
v_stop_boxed_1391_ = lean_unbox_usize(v_stop_1386_);
lean_dec(v_stop_1386_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(v_as_1384_, v_i_boxed_1390_, v_stop_boxed_1391_, v_b_1387_, v___y_1388_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1388_);
lean_dec_ref(v_as_1384_);
return v_res_1392_;
}
}
static lean_object* _init_l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0(void){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Array_instInhabited___redArg();
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17(lean_object* v_msg_1394_){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; 
v___x_1395_ = lean_obj_once(&l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0, &l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0_once, _init_l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17___closed__0);
v___x_1396_ = lean_panic_fn_borrowed(v___x_1395_, v_msg_1394_);
return v___x_1396_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3(void){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1400_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__2));
v___x_1401_ = lean_unsigned_to_nat(11u);
v___x_1402_ = lean_unsigned_to_nat(163u);
v___x_1403_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__1));
v___x_1404_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__0));
v___x_1405_ = l_mkPanicMessageWithDecl(v___x_1404_, v___x_1403_, v___x_1402_, v___x_1401_, v___x_1400_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(lean_object* v_a_1406_, lean_object* v_x_1407_){
_start:
{
if (!lean_is_scalar(v_x_1407_))
{
lean_object* v_key_1410_; lean_object* v_value_1411_; lean_object* v_tail_1412_; uint8_t v___x_1413_; 
v_key_1410_ = lean_ctor_get(v_x_1407_, 0);
v_value_1411_ = lean_ctor_get(v_x_1407_, 1);
v_tail_1412_ = lean_ctor_get(v_x_1407_, 2);
v___x_1413_ = l_Lean_instBEqFVarId_beq(v_key_1410_, v_a_1406_);
if (v___x_1413_ == 0)
{
v_x_1407_ = v_tail_1412_;
goto _start;
}
else
{
lean_inc(v_value_1411_);
return v_value_1411_;
}
}
else
{
lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1408_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___closed__3);
v___x_1409_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12_spec__17(v___x_1408_);
return v___x_1409_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12___boxed(lean_object* v_a_1415_, lean_object* v_x_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(v_a_1415_, v_x_1416_);
lean_dec(v_x_1416_);
lean_dec(v_a_1415_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(lean_object* v_m_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v_buckets_1420_; lean_object* v___x_1421_; uint64_t v___x_1422_; uint64_t v___x_1423_; uint64_t v___x_1424_; uint64_t v_fold_1425_; uint64_t v___x_1426_; uint64_t v___x_1427_; uint64_t v___x_1428_; size_t v___x_1429_; size_t v___x_1430_; size_t v___x_1431_; size_t v___x_1432_; size_t v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v_buckets_1420_ = lean_ctor_get(v_m_1418_, 1);
v___x_1421_ = lean_array_get_size(v_buckets_1420_);
v___x_1422_ = l_Lean_instHashableFVarId_hash(v_a_1419_);
v___x_1423_ = 32ULL;
v___x_1424_ = lean_uint64_shift_right(v___x_1422_, v___x_1423_);
v_fold_1425_ = lean_uint64_xor(v___x_1422_, v___x_1424_);
v___x_1426_ = 16ULL;
v___x_1427_ = lean_uint64_shift_right(v_fold_1425_, v___x_1426_);
v___x_1428_ = lean_uint64_xor(v_fold_1425_, v___x_1427_);
v___x_1429_ = lean_uint64_to_usize(v___x_1428_);
v___x_1430_ = lean_usize_of_nat(v___x_1421_);
v___x_1431_ = ((size_t)1ULL);
v___x_1432_ = lean_usize_sub(v___x_1430_, v___x_1431_);
v___x_1433_ = lean_usize_land(v___x_1429_, v___x_1432_);
v___x_1434_ = lean_array_uget_borrowed(v_buckets_1420_, v___x_1433_);
v___x_1435_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5_spec__12(v_a_1419_, v___x_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5___boxed(lean_object* v_m_1436_, lean_object* v_a_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(v_m_1436_, v_a_1437_);
lean_dec(v_a_1437_);
lean_dec_ref(v_m_1436_);
return v_res_1438_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(size_t v_sz_1439_, size_t v_i_1440_, lean_object* v_bs_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
uint8_t v___x_1447_; 
v___x_1447_ = lean_usize_dec_lt(v_i_1440_, v_sz_1439_);
if (v___x_1447_ == 0)
{
uint8_t v_tag_1448_; 
v_tag_1448_ = 0;
struct lean_results_1 _res = {v_bs_1441_, v_tag_1448_};
return _res;
}
else
{
lean_object* v_v_1449_; lean_object* v___x_1450_; lean_object* v_bs_x27_1451_; lean_object* v___y_1452_; uint8_t v___y_1453_; 
v_v_1449_ = lean_array_uget(v_bs_1441_, v_i_1440_);
v___x_1450_ = lean_unsigned_to_nat(0u);
v_bs_x27_1451_ = lean_array_uset(v_bs_1441_, v_i_1440_, v___x_1450_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure___redArg(v_v_1449_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
size_t v___x_1454_; size_t v___x_1455_; lean_object* v___x_1456_; 
v___x_1454_ = ((size_t)1ULL);
v___x_1455_ = lean_usize_add(v_i_1440_, v___x_1454_);
v___x_1456_ = lean_array_uset(v_bs_x27_1451_, v_i_1440_, v___y_1452_);
v_i_1440_ = v___x_1455_;
v_bs_1441_ = v___x_1456_;
goto _start;
}
else
{
uint8_t v_tag_1459_; 
lean_dec_ref(v_bs_x27_1451_);
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1459_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg___boxed(lean_object* v_sz_1460_, lean_object* v_i_1461_, lean_object* v_bs_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
size_t v_sz_boxed_1468_; size_t v_i_boxed_1469_; lean_object* v_res_1470_; 
v_sz_boxed_1468_ = lean_unbox_usize(v_sz_1460_);
lean_dec(v_sz_1460_);
v_i_boxed_1469_ = lean_unbox_usize(v_i_1461_);
lean_dec(v_i_1461_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_boxed_1468_, v_i_boxed_1469_, v_bs_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v_res_1470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1470_, 0, _res.v0);
}
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec(v___y_1463_);
return v_res_1470_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2(void){
_start:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1473_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__1));
v___x_1474_ = lean_unsigned_to_nat(12u);
v___x_1475_ = lean_unsigned_to_nat(178u);
v___x_1476_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0));
v___x_1477_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_1478_ = l_mkPanicMessageWithDecl(v___x_1477_, v___x_1476_, v___x_1475_, v___x_1474_, v___x_1473_);
return v___x_1478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(lean_object* v_k_1479_, lean_object* v_decl_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_){
_start:
{
lean_object* v___x_1487_; lean_object* v_lctx_1488_; lean_object* v_nextIdx_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1503_; 
v___x_1487_ = lean_st_ref_take(v_a_1483_);
v_lctx_1488_ = lean_ctor_get(v___x_1487_, 0);
v_nextIdx_1489_ = lean_ctor_get(v___x_1487_, 1);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1487_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1491_ = v___x_1487_;
v_isShared_1492_ = v_isSharedCheck_1503_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_nextIdx_1489_);
lean_inc(v_lctx_1488_);
lean_dec(v___x_1487_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1503_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
uint8_t v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1496_; 
v___x_1493_ = 1;
lean_inc_ref(v_decl_1480_);
v___x_1494_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1493_, v_lctx_1488_, v_decl_1480_);
if (v_isShared_1492_ == 0)
{
lean_ctor_set(v___x_1491_, 0, v___x_1494_);
v___x_1496_ = v___x_1491_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v___x_1494_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_nextIdx_1489_);
v___x_1496_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___x_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
v___x_1497_ = lean_st_ref_put(v_a_1483_, v___x_1496_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1479_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
lean_object* v___x_1500_; uint8_t v_tag_1501_; 
v___x_1500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1500_, 0, v_decl_1480_);
lean_ctor_set(v___x_1500_, 1, v___y_1498_);
v_tag_1501_ = 0;
struct lean_results_1 _res = {v___x_1500_, v_tag_1501_};
return _res;
}
else
{
lean_dec_ref(v_decl_1480_);
struct lean_results_1 _res = {v___y_1498_, v___y_1499_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(lean_object* v_k_1504_, lean_object* v_fvarId_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v_subst_1514_; lean_object* v_jpParamMask_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1526_; 
v___x_1512_ = lean_box(0);
v___x_1513_ = lean_st_ref_take(v_a_1506_);
v_subst_1514_ = lean_ctor_get(v___x_1513_, 0);
v_jpParamMask_1515_ = lean_ctor_get(v___x_1513_, 1);
v_isSharedCheck_1526_ = !lean_is_exclusive(v___x_1513_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1517_ = v___x_1513_;
v_isShared_1518_ = v_isSharedCheck_1526_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_jpParamMask_1515_);
lean_inc(v_subst_1514_);
lean_dec(v___x_1513_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1526_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___x_1519_; lean_object* v___x_1521_; 
v___x_1519_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1514_, v_fvarId_1505_, v___x_1512_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 0, v___x_1519_);
v___x_1521_ = v___x_1517_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v___x_1519_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v_jpParamMask_1515_);
v___x_1521_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
lean_object* v___x_1522_; 
v___x_1522_ = lean_st_ref_put(v_a_1506_, v___x_1521_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1504_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(lean_object* v_decl_1528_, lean_object* v_k_1529_, lean_object* v_name_1530_, lean_object* v_numParams_1531_, lean_object* v_args_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v_fvarId_1539_; lean_object* v_binderName_1540_; lean_object* v_type_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1583_; 
v_fvarId_1539_ = lean_ctor_get(v_decl_1528_, 0);
v_binderName_1540_ = lean_ctor_get(v_decl_1528_, 1);
v_type_1541_ = lean_ctor_get(v_decl_1528_, 2);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_decl_1528_);
if (v_isSharedCheck_1583_ == 0)
{
lean_object* v_unused_1584_; 
v_unused_1584_ = lean_ctor_get(v_decl_1528_, 3);
lean_dec(v_unused_1584_);
v___x_1543_ = v_decl_1528_;
v_isShared_1544_ = v_isSharedCheck_1583_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_type_1541_);
lean_inc(v_binderName_1540_);
lean_inc(v_fvarId_1539_);
lean_dec(v_decl_1528_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1583_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___y_1545_; uint8_t v___y_1546_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1541_, v_a_1536_, v_a_1537_);
v___y_1545_ = _res.v0;
v___y_1546_ = _res.v1;
}
if (v___y_1546_ == 0)
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___y_1557_; uint8_t v___y_1558_; 
v___x_1547_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v___y_1545_);
lean_dec(v___y_1545_);
v___x_1548_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1531_);
v___x_1549_ = l_Array_extract___redArg(v_args_1532_, v___x_1548_, v_numParams_1531_);
v___x_1550_ = lean_array_get_size(v_args_1532_);
v___x_1551_ = l_Array_extract___redArg(v_args_1532_, v_numParams_1531_, v___x_1550_);
v___x_1552_ = 1;
v___x_1553_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___closed__0));
lean_inc(v_binderName_1540_);
v___x_1554_ = l_Lean_Name_str___override(v_binderName_1540_, v___x_1553_);
v___x_1555_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_1556_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1556_, 0, v_name_1530_);
lean_ctor_set(v___x_1556_, 1, v___x_1549_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1552_, v___x_1554_, v___x_1555_, v___x_1556_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_);
v___y_1557_ = _res.v0;
v___y_1558_ = _res.v1;
}
if (v___y_1558_ == 0)
{
lean_object* v_fvarId_1559_; lean_object* v___x_1560_; lean_object* v___x_1562_; 
v_fvarId_1559_ = lean_ctor_get(v___y_1557_, 0);
lean_inc(v_fvarId_1559_);
v___x_1560_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1560_, 0, v_fvarId_1559_);
lean_ctor_set(v___x_1560_, 1, v___x_1551_);
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 3, v___x_1560_);
lean_ctor_set(v___x_1543_, 2, v___x_1547_);
v___x_1562_ = v___x_1543_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_fvarId_1539_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_binderName_1540_);
lean_ctor_set(v_reuseFailAlloc_1580_, 2, v___x_1547_);
lean_ctor_set(v_reuseFailAlloc_1580_, 3, v___x_1560_);
v___x_1562_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
lean_object* v___x_1563_; lean_object* v_lctx_1564_; lean_object* v_nextIdx_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1579_; 
v___x_1563_ = lean_st_ref_take(v_a_1535_);
v_lctx_1564_ = lean_ctor_get(v___x_1563_, 0);
v_nextIdx_1565_ = lean_ctor_get(v___x_1563_, 1);
v_isSharedCheck_1579_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1567_ = v___x_1563_;
v_isShared_1568_ = v_isSharedCheck_1579_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_nextIdx_1565_);
lean_inc(v_lctx_1564_);
lean_dec(v___x_1563_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1579_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1569_; lean_object* v___x_1571_; 
lean_inc_ref(v___x_1562_);
v___x_1569_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1552_, v_lctx_1564_, v___x_1562_);
if (v_isShared_1568_ == 0)
{
lean_ctor_set(v___x_1567_, 0, v___x_1569_);
v___x_1571_ = v___x_1567_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_nextIdx_1565_);
v___x_1571_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; lean_object* v___y_1573_; uint8_t v___y_1574_; 
v___x_1572_ = lean_st_ref_put(v_a_1535_, v___x_1571_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1529_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_);
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
if (v___y_1574_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; uint8_t v_tag_1577_; 
v___x_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1562_);
lean_ctor_set(v___x_1575_, 1, v___y_1573_);
v___x_1576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___y_1557_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v_tag_1577_ = 0;
struct lean_results_1 _res = {v___x_1576_, v_tag_1577_};
return _res;
}
else
{
lean_dec_ref(v___x_1562_);
lean_dec(v___y_1557_);
struct lean_results_1 _res = {v___y_1573_, v___y_1574_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1581_; 
lean_dec_ref(v___x_1551_);
lean_dec_ref(v___x_1547_);
lean_del_object(v___x_1543_);
lean_dec(v_binderName_1540_);
lean_dec(v_fvarId_1539_);
lean_dec_ref(v_k_1529_);
v_tag_1581_ = 1;
struct lean_results_1 _res = {v___y_1557_, v_tag_1581_};
return _res;
}
}
else
{
uint8_t v_tag_1582_; 
lean_del_object(v___x_1543_);
lean_dec(v_binderName_1540_);
lean_dec(v_fvarId_1539_);
lean_dec(v_numParams_1531_);
lean_dec(v_name_1530_);
lean_dec_ref(v_k_1529_);
v_tag_1582_ = 1;
struct lean_results_1 _res = {v___y_1545_, v_tag_1582_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(lean_object* v_decl_1585_, lean_object* v_k_1586_, lean_object* v_name_1587_, lean_object* v_args_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_){
_start:
{
lean_object* v_fvarId_1595_; lean_object* v_binderName_1596_; lean_object* v_type_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1610_; 
v_fvarId_1595_ = lean_ctor_get(v_decl_1585_, 0);
v_binderName_1596_ = lean_ctor_get(v_decl_1585_, 1);
v_type_1597_ = lean_ctor_get(v_decl_1585_, 2);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_decl_1585_);
if (v_isSharedCheck_1610_ == 0)
{
lean_object* v_unused_1611_; 
v_unused_1611_ = lean_ctor_get(v_decl_1585_, 3);
lean_dec(v_unused_1611_);
v___x_1599_ = v_decl_1585_;
v_isShared_1600_ = v_isSharedCheck_1610_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_type_1597_);
lean_inc(v_binderName_1596_);
lean_inc(v_fvarId_1595_);
lean_dec(v_decl_1585_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1610_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___y_1601_; uint8_t v___y_1602_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1597_, v_a_1592_, v_a_1593_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
lean_object* v___x_1603_; lean_object* v___x_1605_; 
v___x_1603_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1603_, 0, v_name_1587_);
lean_ctor_set(v___x_1603_, 1, v_args_1588_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 3, v___x_1603_);
lean_ctor_set(v___x_1599_, 2, v___y_1601_);
v___x_1605_ = v___x_1599_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_fvarId_1595_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v_binderName_1596_);
lean_ctor_set(v_reuseFailAlloc_1608_, 2, v___y_1601_);
lean_ctor_set(v_reuseFailAlloc_1608_, 3, v___x_1603_);
v___x_1605_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1586_, v___x_1605_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
}
}
else
{
uint8_t v_tag_1609_; 
lean_del_object(v___x_1599_);
lean_dec(v_binderName_1596_);
lean_dec(v_fvarId_1595_);
lean_dec_ref(v_args_1588_);
lean_dec(v_name_1587_);
lean_dec_ref(v_k_1586_);
v_tag_1609_ = 1;
struct lean_results_1 _res = {v___y_1601_, v_tag_1609_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(lean_object* v_decl_1612_, lean_object* v_k_1613_, lean_object* v_name_1614_, lean_object* v_args_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_){
_start:
{
lean_object* v_fvarId_1622_; lean_object* v_binderName_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1634_; 
v_fvarId_1622_ = lean_ctor_get(v_decl_1612_, 0);
v_binderName_1623_ = lean_ctor_get(v_decl_1612_, 1);
v_isSharedCheck_1634_ = !lean_is_exclusive(v_decl_1612_);
if (v_isSharedCheck_1634_ == 0)
{
lean_object* v_unused_1635_; lean_object* v_unused_1636_; 
v_unused_1635_ = lean_ctor_get(v_decl_1612_, 3);
lean_dec(v_unused_1635_);
v_unused_1636_ = lean_ctor_get(v_decl_1612_, 2);
lean_dec(v_unused_1636_);
v___x_1625_ = v_decl_1612_;
v_isShared_1626_ = v_isSharedCheck_1634_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_binderName_1623_);
lean_inc(v_fvarId_1622_);
lean_dec(v_decl_1612_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1634_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
v___x_1627_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs_spec__0___redArg___closed__4);
v___x_1628_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v___x_1628_, 0, v_name_1614_);
lean_ctor_set(v___x_1628_, 1, v_args_1615_);
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 3, v___x_1628_);
lean_ctor_set(v___x_1625_, 2, v___x_1627_);
v___x_1630_ = v___x_1625_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_fvarId_1622_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v_binderName_1623_);
lean_ctor_set(v_reuseFailAlloc_1633_, 2, v___x_1627_);
lean_ctor_set(v_reuseFailAlloc_1633_, 3, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1613_, v___x_1630_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(lean_object* v_decl_1637_, lean_object* v_k_1638_, lean_object* v_name_1639_, lean_object* v_numParams_1640_, lean_object* v_args_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v_numArgs_1648_; uint8_t v___x_1649_; 
v_numArgs_1648_ = lean_array_get_size(v_args_1641_);
v___x_1649_ = lean_nat_dec_lt(v_numArgs_1648_, v_numParams_1640_);
if (v___x_1649_ == 0)
{
uint8_t v___x_1650_; 
v___x_1650_ = lean_nat_dec_eq(v_numArgs_1648_, v_numParams_1640_);
if (v___x_1650_ == 0)
{
lean_object* v___y_1651_; uint8_t v___y_1652_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(v_decl_1637_, v_k_1638_, v_name_1639_, v_numParams_1640_, v_args_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
v___y_1651_ = _res.v0;
v___y_1652_ = _res.v1;
}
lean_dec_ref(v_args_1641_);
struct lean_results_1 _res = {v___y_1651_, v___y_1652_};
return _res;
}
else
{
lean_dec(v_numParams_1640_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(v_decl_1637_, v_k_1638_, v_name_1639_, v_args_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
}
}
else
{
lean_dec(v_numParams_1640_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(v_decl_1637_, v_k_1638_, v_name_1639_, v_args_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1658_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__3));
v___x_1659_ = lean_unsigned_to_nat(14u);
v___x_1660_ = lean_unsigned_to_nat(249u);
v___x_1661_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__0));
v___x_1662_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_1663_ = l_mkPanicMessageWithDecl(v___x_1662_, v___x_1661_, v___x_1660_, v___x_1659_, v___x_1658_);
return v___x_1663_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9(void){
_start:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1670_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__5);
v___x_1671_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(lean_object* v_decl_1680_, lean_object* v_k_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_){
_start:
{
lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v_fvarId_1697_; lean_object* v_binderName_1698_; lean_object* v_type_1699_; lean_object* v_value_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; uint8_t v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v_subst_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_2111_; 
v_fvarId_1697_ = lean_ctor_get(v_decl_1680_, 0);
v_binderName_1698_ = lean_ctor_get(v_decl_1680_, 1);
v_type_1699_ = lean_ctor_get(v_decl_1680_, 2);
v_value_1700_ = lean_ctor_get(v_decl_1680_, 3);
v___x_1701_ = lean_box(0);
v___x_1702_ = 0;
v___x_1703_ = 1;
v___x_1704_ = lean_box(0);
v___x_1705_ = lean_st_ref_get(v_a_1682_);
v_subst_1706_ = lean_ctor_get(v___x_1705_, 0);
v_isSharedCheck_2111_ = !lean_is_exclusive(v___x_1705_);
if (v_isSharedCheck_2111_ == 0)
{
lean_object* v_unused_2112_; 
v_unused_2112_ = lean_ctor_get(v___x_1705_, 1);
lean_dec(v_unused_2112_);
v___x_1708_ = v___x_1705_;
v_isShared_1709_ = v_isSharedCheck_2111_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_subst_1706_);
lean_dec(v___x_1705_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_2111_;
goto v_resetjp_1707_;
}
v___jp_1688_:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_1694_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
}
v_resetjp_1707_:
{
lean_object* v___x_1710_; 
lean_inc(v_value_1700_);
v___x_1710_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v___x_1702_, v_subst_1706_, v_value_1700_, v___x_1703_);
lean_dec_ref(v_subst_1706_);
switch(lean_obj_tag(v___x_1710_))
{
case 0:
{
lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1728_; 
lean_inc(v_binderName_1698_);
lean_inc(v_fvarId_1697_);
lean_del_object(v___x_1708_);
v_isSharedCheck_1728_ = !lean_is_exclusive(v_decl_1680_);
if (v_isSharedCheck_1728_ == 0)
{
lean_object* v_unused_1729_; lean_object* v_unused_1730_; lean_object* v_unused_1731_; lean_object* v_unused_1732_; 
v_unused_1729_ = lean_ctor_get(v_decl_1680_, 3);
lean_dec(v_unused_1729_);
v_unused_1730_ = lean_ctor_get(v_decl_1680_, 2);
lean_dec(v_unused_1730_);
v_unused_1731_ = lean_ctor_get(v_decl_1680_, 1);
lean_dec(v_unused_1731_);
v_unused_1732_ = lean_ctor_get(v_decl_1680_, 0);
lean_dec(v_unused_1732_);
v___x_1712_ = v_decl_1680_;
v_isShared_1713_ = v_isSharedCheck_1728_;
goto v_resetjp_1711_;
}
else
{
lean_dec(v_decl_1680_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1728_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v_value_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1727_; 
v_value_1714_ = lean_ctor_get(v___x_1710_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1716_ = v___x_1710_;
v_isShared_1717_ = v_isSharedCheck_1727_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_value_1714_);
lean_dec(v___x_1710_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1727_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1718_; lean_object* v___x_1720_; 
v___x_1718_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType(v_value_1714_);
if (v_isShared_1717_ == 0)
{
v___x_1720_ = v___x_1716_;
goto v_reusejp_1719_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v_value_1714_);
v___x_1720_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1719_;
}
v_reusejp_1719_:
{
lean_object* v___x_1722_; 
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 3, v___x_1720_);
lean_ctor_set(v___x_1712_, 2, v___x_1718_);
v___x_1722_ = v___x_1712_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_fvarId_1697_);
lean_ctor_set(v_reuseFailAlloc_1725_, 1, v_binderName_1698_);
lean_ctor_set(v_reuseFailAlloc_1725_, 2, v___x_1718_);
lean_ctor_set(v_reuseFailAlloc_1725_, 3, v___x_1720_);
v___x_1722_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1681_, v___x_1722_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
case 1:
{
lean_inc(v_fvarId_1697_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_decl_1680_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(v_k_1681_, v_fvarId_1697_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
case 2:
{
lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1831_; 
lean_inc(v_binderName_1698_);
lean_inc(v_fvarId_1697_);
lean_del_object(v___x_1708_);
v_isSharedCheck_1831_ = !lean_is_exclusive(v_decl_1680_);
if (v_isSharedCheck_1831_ == 0)
{
lean_object* v_unused_1832_; lean_object* v_unused_1833_; lean_object* v_unused_1834_; lean_object* v_unused_1835_; 
v_unused_1832_ = lean_ctor_get(v_decl_1680_, 3);
lean_dec(v_unused_1832_);
v_unused_1833_ = lean_ctor_get(v_decl_1680_, 2);
lean_dec(v_unused_1833_);
v_unused_1834_ = lean_ctor_get(v_decl_1680_, 1);
lean_dec(v_unused_1834_);
v_unused_1835_ = lean_ctor_get(v_decl_1680_, 0);
lean_dec(v_unused_1835_);
v___x_1736_ = v_decl_1680_;
v_isShared_1737_ = v_isSharedCheck_1831_;
goto v_resetjp_1735_;
}
else
{
lean_dec(v_decl_1680_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1831_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v_typeName_1738_; lean_object* v_idx_1739_; lean_object* v_struct_1740_; lean_object* v___y_1741_; uint8_t v___y_1742_; 
v_typeName_1738_ = lean_ctor_get(v___x_1710_, 0);
lean_inc_n(v_typeName_1738_, 2);
v_idx_1739_ = lean_ctor_get(v___x_1710_, 1);
lean_inc(v_idx_1739_);
v_struct_1740_ = lean_ctor_get(v___x_1710_, 2);
lean_inc(v_struct_1740_);
lean_dec_ref_known(v___x_1710_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_typeName_1738_, v_a_1685_, v_a_1686_);
v___y_1741_ = _res.v0;
v___y_1742_ = _res.v1;
}
if (v___y_1742_ == 0)
{
if (lean_obj_tag(v___y_1741_) == 1)
{
lean_object* v_val_1743_; lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1780_; 
lean_dec(v_typeName_1738_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
v_val_1743_ = lean_ctor_get(v___y_1741_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___y_1741_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1745_ = v___y_1741_;
v_isShared_1746_ = v_isSharedCheck_1780_;
goto v_resetjp_1744_;
}
else
{
lean_inc(v_val_1743_);
lean_dec(v___y_1741_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1780_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v_fieldIdx_1747_; uint8_t v___x_1748_; 
v_fieldIdx_1747_ = lean_ctor_get(v_val_1743_, 2);
lean_inc(v_fieldIdx_1747_);
lean_dec(v_val_1743_);
v___x_1748_ = lean_nat_dec_eq(v_fieldIdx_1747_, v_idx_1739_);
lean_dec(v_idx_1739_);
lean_dec(v_fieldIdx_1747_);
if (v___x_1748_ == 0)
{
lean_object* v___x_1749_; lean_object* v_subst_1750_; lean_object* v_jpParamMask_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1762_; 
lean_del_object(v___x_1745_);
lean_dec(v_struct_1740_);
v___x_1749_ = lean_st_ref_take(v_a_1682_);
v_subst_1750_ = lean_ctor_get(v___x_1749_, 0);
v_jpParamMask_1751_ = lean_ctor_get(v___x_1749_, 1);
v_isSharedCheck_1762_ = !lean_is_exclusive(v___x_1749_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1753_ = v___x_1749_;
v_isShared_1754_ = v_isSharedCheck_1762_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_jpParamMask_1751_);
lean_inc(v_subst_1750_);
lean_dec(v___x_1749_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1762_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1755_; lean_object* v___x_1757_; 
v___x_1755_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1750_, v_fvarId_1697_, v___x_1704_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 0, v___x_1755_);
v___x_1757_ = v___x_1753_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1755_);
lean_ctor_set(v_reuseFailAlloc_1761_, 1, v_jpParamMask_1751_);
v___x_1757_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_st_ref_put(v_a_1682_, v___x_1757_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
else
{
lean_object* v___x_1764_; 
if (v_isShared_1746_ == 0)
{
lean_ctor_set(v___x_1745_, 0, v_struct_1740_);
v___x_1764_ = v___x_1745_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_struct_1740_);
v___x_1764_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
lean_object* v___x_1765_; lean_object* v_subst_1766_; lean_object* v_jpParamMask_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1778_; 
v___x_1765_ = lean_st_ref_take(v_a_1682_);
v_subst_1766_ = lean_ctor_get(v___x_1765_, 0);
v_jpParamMask_1767_ = lean_ctor_get(v___x_1765_, 1);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1765_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1769_ = v___x_1765_;
v_isShared_1770_ = v_isSharedCheck_1778_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_jpParamMask_1767_);
lean_inc(v_subst_1766_);
lean_dec(v___x_1765_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1778_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; lean_object* v___x_1773_; 
v___x_1771_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1766_, v_fvarId_1697_, v___x_1764_);
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 0, v___x_1771_);
v___x_1773_ = v___x_1769_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v___x_1771_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_jpParamMask_1767_);
v___x_1773_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___x_1774_; 
v___x_1774_ = lean_st_ref_put(v_a_1682_, v___x_1773_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
}
else
{
lean_object* v___x_1781_; lean_object* v_subst_1782_; lean_object* v___x_1783_; 
lean_dec(v___y_1741_);
v___x_1781_ = lean_st_ref_get(v_a_1682_);
v_subst_1782_ = lean_ctor_get(v___x_1781_, 0);
lean_inc_ref(v_subst_1782_);
lean_dec(v___x_1781_);
v___x_1783_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1782_, v_struct_1740_, v___x_1703_);
lean_dec_ref(v_subst_1782_);
if (!lean_is_scalar(v___x_1783_))
{
lean_object* v_fvarId_1784_; lean_object* v___x_1785_; lean_object* v_env_1786_; uint8_t v___x_1787_; lean_object* v___x_1788_; 
v_fvarId_1784_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_fvarId_1784_);
lean_dec_ref_known(v___x_1783_, 1);
v___x_1785_ = lean_st_ref_get(v_a_1686_);
v_env_1786_ = lean_ctor_get(v___x_1785_, 0);
lean_inc_ref(v_env_1786_);
lean_dec(v___x_1785_);
v___x_1787_ = 0;
v___x_1788_ = l_Lean_Environment_find_x3f(v_env_1786_, v_typeName_1738_, v___x_1787_);
lean_dec(v_typeName_1738_);
lean_dec_ref(v_env_1786_);
if (lean_obj_tag(v___x_1788_) == 1)
{
lean_object* v_val_1789_; 
v_val_1789_ = lean_ctor_get(v___x_1788_, 0);
lean_inc(v_val_1789_);
lean_dec_ref_known(v___x_1788_, 1);
if (lean_obj_tag(v_val_1789_) == 5)
{
lean_object* v_val_1790_; lean_object* v_ctors_1791_; 
v_val_1790_ = lean_ctor_get(v_val_1789_, 0);
lean_inc_ref(v_val_1790_);
lean_dec_ref_known(v_val_1789_, 1);
v_ctors_1791_ = lean_ctor_get(v_val_1790_, 4);
lean_inc(v_ctors_1791_);
lean_dec_ref(v_val_1790_);
if (lean_obj_tag(v_ctors_1791_) == 1)
{
lean_object* v_tail_1792_; 
v_tail_1792_ = lean_ctor_get(v_ctors_1791_, 1);
if (lean_obj_tag(v_tail_1792_) == 0)
{
lean_object* v_head_1793_; lean_object* v___y_1794_; uint8_t v___y_1795_; 
v_head_1793_ = lean_ctor_get(v_ctors_1791_, 0);
lean_inc(v_head_1793_);
lean_dec_ref_known(v_ctors_1791_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_head_1793_, v_a_1685_, v_a_1686_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
lean_object* v_ctorInfo_1796_; lean_object* v_fieldInfo_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___y_1800_; uint8_t v___y_1801_; 
v_ctorInfo_1796_ = lean_ctor_get(v___y_1794_, 0);
lean_inc_ref(v_ctorInfo_1796_);
v_fieldInfo_1797_ = lean_ctor_get(v___y_1794_, 1);
lean_inc_ref(v_fieldInfo_1797_);
lean_dec(v___y_1794_);
v___x_1798_ = lean_array_get(v___x_1701_, v_fieldInfo_1797_, v_idx_1739_);
lean_dec(v_idx_1739_);
lean_dec_ref(v_fieldInfo_1797_);
v___x_1799_ = l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(v___x_1798_);
lean_inc(v_fvarId_1784_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(v_fvarId_1784_, v___x_1799_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
lean_dec(v___x_1799_);
if (v___y_1801_ == 0)
{
lean_object* v___x_1802_; lean_object* v_fst_1803_; 
v___x_1802_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(v_fvarId_1784_, v___y_1800_, v_ctorInfo_1796_, v___x_1798_);
lean_dec_ref(v_ctorInfo_1796_);
v_fst_1803_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_fst_1803_);
if (lean_obj_tag(v_fst_1803_) == 1)
{
lean_dec_ref(v___x_1802_);
lean_dec(v___y_1800_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(v_k_1681_, v_fvarId_1697_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
else
{
lean_object* v_snd_1806_; lean_object* v___x_1808_; 
v_snd_1806_ = lean_ctor_get(v___x_1802_, 1);
lean_inc(v_snd_1806_);
lean_dec_ref(v___x_1802_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 3, v_fst_1803_);
lean_ctor_set(v___x_1736_, 2, v_snd_1806_);
v___x_1808_ = v___x_1736_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v_fvarId_1697_);
lean_ctor_set(v_reuseFailAlloc_1813_, 1, v_binderName_1698_);
lean_ctor_set(v_reuseFailAlloc_1813_, 2, v_snd_1806_);
lean_ctor_set(v_reuseFailAlloc_1813_, 3, v_fst_1803_);
v___x_1808_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
lean_object* v___y_1809_; uint8_t v___y_1810_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1681_, v___x_1808_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
lean_object* v___x_1811_; uint8_t v_tag_1812_; 
v___x_1811_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v___y_1800_, v___y_1809_);
lean_dec(v___y_1800_);
v_tag_1812_ = 0;
struct lean_results_1 _res = {v___x_1811_, v_tag_1812_};
return _res;
}
else
{
lean_dec(v___y_1800_);
struct lean_results_1 _res = {v___y_1809_, v___y_1810_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1814_; 
lean_dec(v___x_1798_);
lean_dec_ref(v_ctorInfo_1796_);
lean_dec(v_fvarId_1784_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v_tag_1814_ = 1;
struct lean_results_1 _res = {v___y_1800_, v_tag_1814_};
return _res;
}
}
else
{
uint8_t v_tag_1815_; 
lean_dec(v_fvarId_1784_);
lean_dec(v_idx_1739_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v_tag_1815_ = 1;
struct lean_results_1 _res = {v___y_1794_, v_tag_1815_};
return _res;
}
}
else
{
lean_dec_ref_known(v_ctors_1791_, 2);
lean_dec(v_fvarId_1784_);
lean_dec(v_idx_1739_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v___y_1689_ = v_a_1682_;
v___y_1690_ = v_a_1683_;
v___y_1691_ = v_a_1684_;
v___y_1692_ = v_a_1685_;
v___y_1693_ = v_a_1686_;
goto v___jp_1688_;
}
}
else
{
lean_dec(v_ctors_1791_);
lean_dec(v_fvarId_1784_);
lean_dec(v_idx_1739_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v___y_1689_ = v_a_1682_;
v___y_1690_ = v_a_1683_;
v___y_1691_ = v_a_1684_;
v___y_1692_ = v_a_1685_;
v___y_1693_ = v_a_1686_;
goto v___jp_1688_;
}
}
else
{
lean_dec(v_val_1789_);
lean_dec(v_fvarId_1784_);
lean_dec(v_idx_1739_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v___y_1689_ = v_a_1682_;
v___y_1690_ = v_a_1683_;
v___y_1691_ = v_a_1684_;
v___y_1692_ = v_a_1685_;
v___y_1693_ = v_a_1686_;
goto v___jp_1688_;
}
}
else
{
lean_dec(v___x_1788_);
lean_dec(v_fvarId_1784_);
lean_dec(v_idx_1739_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v___y_1689_ = v_a_1682_;
v___y_1690_ = v_a_1683_;
v___y_1691_ = v_a_1684_;
v___y_1692_ = v_a_1685_;
v___y_1693_ = v_a_1686_;
goto v___jp_1688_;
}
}
else
{
lean_object* v___x_1816_; lean_object* v_subst_1817_; lean_object* v_jpParamMask_1818_; lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1829_; 
lean_dec(v_idx_1739_);
lean_dec(v_typeName_1738_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
v___x_1816_ = lean_st_ref_take(v_a_1682_);
v_subst_1817_ = lean_ctor_get(v___x_1816_, 0);
v_jpParamMask_1818_ = lean_ctor_get(v___x_1816_, 1);
v_isSharedCheck_1829_ = !lean_is_exclusive(v___x_1816_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1820_ = v___x_1816_;
v_isShared_1821_ = v_isSharedCheck_1829_;
goto v_resetjp_1819_;
}
else
{
lean_inc(v_jpParamMask_1818_);
lean_inc(v_subst_1817_);
lean_dec(v___x_1816_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1829_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v___x_1822_; lean_object* v___x_1824_; 
v___x_1822_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1817_, v_fvarId_1697_, v___x_1704_);
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 0, v___x_1822_);
v___x_1824_ = v___x_1820_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v_jpParamMask_1818_);
v___x_1824_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_st_ref_put(v_a_1682_, v___x_1824_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
else
{
uint8_t v_tag_1830_; 
lean_dec(v_struct_1740_);
lean_dec(v_idx_1739_);
lean_dec(v_typeName_1738_);
lean_del_object(v___x_1736_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v_tag_1830_ = 1;
struct lean_results_1 _res = {v___y_1741_, v_tag_1830_};
return _res;
}
}
}
case 3:
{
lean_object* v_declName_1836_; lean_object* v_args_1837_; size_t v_sz_1838_; size_t v___x_1839_; lean_object* v___y_1840_; uint8_t v___y_1841_; 
v_declName_1836_ = lean_ctor_get(v___x_1710_, 0);
lean_inc(v_declName_1836_);
v_args_1837_ = lean_ctor_get(v___x_1710_, 2);
lean_inc_ref_n(v_args_1837_, 2);
lean_dec_ref_known(v___x_1710_, 3);
v_sz_1838_ = lean_array_size(v_args_1837_);
v___x_1839_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_1838_, v___x_1839_, v_args_1837_, v_a_1682_);
v___y_1840_ = _res.v0;
v___y_1841_ = _res.v1;
}
if (v___y_1841_ == 0)
{
lean_object* v___y_1842_; uint8_t v___y_1843_; 
lean_inc(v_declName_1836_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_declName_1836_, v_a_1686_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
if (v___y_1843_ == 0)
{
if (lean_obj_tag(v___y_1842_) == 1)
{
lean_object* v_val_1844_; lean_object* v_params_1845_; lean_object* v___x_1846_; 
lean_dec_ref(v_args_1837_);
lean_del_object(v___x_1708_);
v_val_1844_ = lean_ctor_get(v___y_1842_, 0);
lean_inc(v_val_1844_);
lean_dec_ref_known(v___y_1842_, 1);
v_params_1845_ = lean_ctor_get(v_val_1844_, 3);
lean_inc_ref(v_params_1845_);
lean_dec(v_val_1844_);
v___x_1846_ = lean_array_get_size(v_params_1845_);
lean_dec_ref(v_params_1845_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(v_decl_1680_, v_k_1681_, v_declName_1836_, v___x_1846_, v___y_1840_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
else
{
lean_object* v___y_1849_; uint8_t v___y_1850_; 
lean_dec(v___y_1842_);
lean_inc(v_declName_1836_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(v_declName_1836_, v_a_1686_);
v___y_1849_ = _res.v0;
v___y_1850_ = _res.v1;
}
if (v___y_1850_ == 0)
{
if (lean_obj_tag(v___y_1849_) == 1)
{
lean_object* v_val_1851_; lean_object* v_toSignature_1852_; lean_object* v_params_1853_; lean_object* v___x_1854_; 
lean_dec_ref(v_args_1837_);
lean_del_object(v___x_1708_);
v_val_1851_ = lean_ctor_get(v___y_1849_, 0);
lean_inc(v_val_1851_);
lean_dec_ref_known(v___y_1849_, 1);
v_toSignature_1852_ = lean_ctor_get(v_val_1851_, 0);
lean_inc_ref(v_toSignature_1852_);
lean_dec(v_val_1851_);
v_params_1853_ = lean_ctor_get(v_toSignature_1852_, 3);
lean_inc_ref(v_params_1853_);
lean_dec_ref(v_toSignature_1852_);
v___x_1854_ = lean_array_get_size(v_params_1853_);
lean_dec_ref(v_params_1853_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(v_decl_1680_, v_k_1681_, v_declName_1836_, v___x_1854_, v___y_1840_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
else
{
lean_object* v___x_1857_; lean_object* v_env_1858_; uint8_t v___x_1859_; lean_object* v___x_1860_; 
lean_dec(v___y_1849_);
v___x_1857_ = lean_st_ref_get(v_a_1686_);
v_env_1858_ = lean_ctor_get(v___x_1857_, 0);
lean_inc_ref(v_env_1858_);
lean_dec(v___x_1857_);
v___x_1859_ = 0;
v___x_1860_ = l_Lean_Environment_find_x3f(v_env_1858_, v_declName_1836_, v___x_1859_);
lean_dec_ref(v_env_1858_);
if (!lean_is_scalar(v___x_1860_))
{
lean_object* v_val_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_2076_; 
v_val_1864_ = lean_ctor_get(v___x_1860_, 0);
v_isSharedCheck_2076_ = !lean_is_exclusive(v___x_1860_);
if (v_isSharedCheck_2076_ == 0)
{
v___x_1866_ = v___x_1860_;
v_isShared_1867_ = v_isSharedCheck_2076_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_val_1864_);
lean_dec(v___x_1860_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_2076_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
switch(lean_obj_tag(v_val_1864_))
{
case 0:
{
lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1886_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_isSharedCheck_1886_ = !lean_is_exclusive(v_val_1864_);
if (v_isSharedCheck_1886_ == 0)
{
lean_object* v_unused_1887_; 
v_unused_1887_ = lean_ctor_get(v_val_1864_, 0);
lean_dec(v_unused_1887_);
v___x_1869_ = v_val_1864_;
v_isShared_1870_ = v_isSharedCheck_1886_;
goto v_resetjp_1868_;
}
else
{
lean_dec(v_val_1864_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1886_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
v___x_1871_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1872_ = l_Lean_Name_toString(v_declName_1836_, v___x_1703_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set_tag(v___x_1869_, 3);
lean_ctor_set(v___x_1869_, 0, v___x_1872_);
v___x_1874_ = v___x_1869_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v___x_1872_);
v___x_1874_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
lean_object* v___x_1876_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 5);
lean_ctor_set(v___x_1708_, 1, v___x_1874_);
lean_ctor_set(v___x_1708_, 0, v___x_1871_);
v___x_1876_ = v___x_1708_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v___x_1874_);
v___x_1876_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1880_; 
v___x_1877_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1878_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1876_);
lean_ctor_set(v___x_1878_, 1, v___x_1877_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1878_);
v___x_1880_ = v___x_1866_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v___x_1878_);
v___x_1880_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1880_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
case 2:
{
lean_object* v___x_1889_; uint8_t v_isShared_1890_; uint8_t v_isSharedCheck_1906_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_isSharedCheck_1906_ = !lean_is_exclusive(v_val_1864_);
if (v_isSharedCheck_1906_ == 0)
{
lean_object* v_unused_1907_; 
v_unused_1907_ = lean_ctor_get(v_val_1864_, 0);
lean_dec(v_unused_1907_);
v___x_1889_ = v_val_1864_;
v_isShared_1890_ = v_isSharedCheck_1906_;
goto v_resetjp_1888_;
}
else
{
lean_dec(v_val_1864_);
v___x_1889_ = lean_box(0);
v_isShared_1890_ = v_isSharedCheck_1906_;
goto v_resetjp_1888_;
}
v_resetjp_1888_:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1894_; 
v___x_1891_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1892_ = l_Lean_Name_toString(v_declName_1836_, v___x_1703_);
if (v_isShared_1890_ == 0)
{
lean_ctor_set_tag(v___x_1889_, 3);
lean_ctor_set(v___x_1889_, 0, v___x_1892_);
v___x_1894_ = v___x_1889_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v___x_1892_);
v___x_1894_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
lean_object* v___x_1896_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 5);
lean_ctor_set(v___x_1708_, 1, v___x_1894_);
lean_ctor_set(v___x_1708_, 0, v___x_1891_);
v___x_1896_ = v___x_1708_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v___x_1891_);
lean_ctor_set(v_reuseFailAlloc_1904_, 1, v___x_1894_);
v___x_1896_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1900_; 
v___x_1897_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1898_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1896_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1898_);
v___x_1900_ = v___x_1866_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v___x_1898_);
v___x_1900_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1900_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
case 4:
{
lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1926_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_val_1864_);
if (v_isSharedCheck_1926_ == 0)
{
lean_object* v_unused_1927_; 
v_unused_1927_ = lean_ctor_get(v_val_1864_, 0);
lean_dec(v_unused_1927_);
v___x_1909_ = v_val_1864_;
v_isShared_1910_ = v_isSharedCheck_1926_;
goto v_resetjp_1908_;
}
else
{
lean_dec(v_val_1864_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1926_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1911_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1912_ = l_Lean_Name_toString(v_declName_1836_, v___x_1703_);
if (v_isShared_1910_ == 0)
{
lean_ctor_set_tag(v___x_1909_, 3);
lean_ctor_set(v___x_1909_, 0, v___x_1912_);
v___x_1914_ = v___x_1909_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v___x_1912_);
v___x_1914_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
lean_object* v___x_1916_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 5);
lean_ctor_set(v___x_1708_, 1, v___x_1914_);
lean_ctor_set(v___x_1708_, 0, v___x_1911_);
v___x_1916_ = v___x_1708_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1911_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v___x_1914_);
v___x_1916_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1920_; 
v___x_1917_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1918_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1916_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1918_);
v___x_1920_ = v___x_1866_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v___x_1918_);
v___x_1920_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1920_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
case 5:
{
lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1946_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_isSharedCheck_1946_ = !lean_is_exclusive(v_val_1864_);
if (v_isSharedCheck_1946_ == 0)
{
lean_object* v_unused_1947_; 
v_unused_1947_ = lean_ctor_get(v_val_1864_, 0);
lean_dec(v_unused_1947_);
v___x_1929_ = v_val_1864_;
v_isShared_1930_ = v_isSharedCheck_1946_;
goto v_resetjp_1928_;
}
else
{
lean_dec(v_val_1864_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1946_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1931_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__6));
v___x_1932_ = l_Lean_Name_toString(v_declName_1836_, v___x_1703_);
if (v_isShared_1930_ == 0)
{
lean_ctor_set_tag(v___x_1929_, 3);
lean_ctor_set(v___x_1929_, 0, v___x_1932_);
v___x_1934_ = v___x_1929_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1936_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 5);
lean_ctor_set(v___x_1708_, 1, v___x_1934_);
lean_ctor_set(v___x_1708_, 0, v___x_1931_);
v___x_1936_ = v___x_1708_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1931_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v___x_1934_);
v___x_1936_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1940_; 
v___x_1937_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__8));
v___x_1938_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1936_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1938_);
v___x_1940_ = v___x_1866_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_1940_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
case 6:
{
lean_object* v_val_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_2053_; 
lean_del_object(v___x_1866_);
lean_del_object(v___x_1708_);
v_val_1948_ = lean_ctor_get(v_val_1864_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v_val_1864_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_1950_ = v_val_1864_;
v_isShared_1951_ = v_isSharedCheck_2053_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_val_1948_);
lean_dec(v_val_1864_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_2053_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v_induct_1952_; lean_object* v_cidx_1953_; lean_object* v_numParams_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
v_induct_1952_ = lean_ctor_get(v_val_1948_, 1);
lean_inc_n(v_induct_1952_, 2);
v_cidx_1953_ = lean_ctor_get(v_val_1948_, 2);
lean_inc(v_cidx_1953_);
v_numParams_1954_ = lean_ctor_get(v_val_1948_, 3);
lean_inc(v_numParams_1954_);
lean_dec_ref(v_val_1948_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_induct_1952_, v_a_1685_, v_a_1686_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
if (v___y_1956_ == 0)
{
if (lean_obj_tag(v___y_1955_) == 1)
{
lean_object* v_val_1957_; lean_object* v_numParams_1958_; lean_object* v_fieldIdx_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v_subst_1963_; lean_object* v_jpParamMask_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1975_; 
lean_inc(v_fvarId_1697_);
lean_dec(v_numParams_1954_);
lean_dec(v_cidx_1953_);
lean_dec(v_induct_1952_);
lean_del_object(v___x_1950_);
lean_dec(v___y_1840_);
lean_dec(v_declName_1836_);
lean_dec_ref(v_decl_1680_);
v_val_1957_ = lean_ctor_get(v___y_1955_, 0);
lean_inc(v_val_1957_);
lean_dec_ref_known(v___y_1955_, 1);
v_numParams_1958_ = lean_ctor_get(v_val_1957_, 1);
lean_inc(v_numParams_1958_);
v_fieldIdx_1959_ = lean_ctor_get(v_val_1957_, 2);
lean_inc(v_fieldIdx_1959_);
lean_dec(v_val_1957_);
v___x_1960_ = lean_nat_add(v_numParams_1958_, v_fieldIdx_1959_);
lean_dec(v_fieldIdx_1959_);
lean_dec(v_numParams_1958_);
v___x_1961_ = lean_array_get(v___x_1704_, v_args_1837_, v___x_1960_);
lean_dec(v___x_1960_);
lean_dec_ref(v_args_1837_);
v___x_1962_ = lean_st_ref_take(v_a_1682_);
v_subst_1963_ = lean_ctor_get(v___x_1962_, 0);
v_jpParamMask_1964_ = lean_ctor_get(v___x_1962_, 1);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1962_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1966_ = v___x_1962_;
v_isShared_1967_ = v_isSharedCheck_1975_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_jpParamMask_1964_);
lean_inc(v_subst_1963_);
lean_dec(v___x_1962_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1975_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1968_; lean_object* v___x_1970_; 
v___x_1968_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_1963_, v_fvarId_1697_, v___x_1961_);
if (v_isShared_1967_ == 0)
{
lean_ctor_set(v___x_1966_, 0, v___x_1968_);
v___x_1970_ = v___x_1966_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1968_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_jpParamMask_1964_);
v___x_1970_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
lean_object* v___x_1971_; 
v___x_1971_ = lean_st_ref_put(v_a_1682_, v___x_1970_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
else
{
lean_object* v___y_1976_; uint8_t v___y_1977_; 
lean_dec(v___y_1955_);
lean_dec_ref(v_args_1837_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_nameToImpureType(v_induct_1952_, v_a_1685_, v_a_1686_);
v___y_1976_ = _res.v0;
v___y_1977_ = _res.v1;
}
if (v___y_1977_ == 0)
{
uint8_t v___x_1978_; 
v___x_1978_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v___y_1976_);
if (v___x_1978_ == 0)
{
lean_object* v___y_1979_; uint8_t v___y_1980_; 
lean_dec(v___y_1976_);
lean_dec(v_cidx_1953_);
lean_del_object(v___x_1950_);
lean_inc(v_declName_1836_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_declName_1836_, v_a_1685_, v_a_1686_);
v___y_1979_ = _res.v0;
v___y_1980_ = _res.v1;
}
if (v___y_1980_ == 0)
{
lean_object* v_ctorInfo_1981_; lean_object* v_fieldInfo_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_2032_; 
v_ctorInfo_1981_ = lean_ctor_get(v___y_1979_, 0);
v_fieldInfo_1982_ = lean_ctor_get(v___y_1979_, 1);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___y_1979_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_1984_ = v___y_1979_;
v_isShared_1985_ = v_isSharedCheck_2032_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_fieldInfo_1982_);
lean_inc(v_ctorInfo_1981_);
lean_dec(v___y_1979_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_2032_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; 
v___x_1986_ = lean_array_get_size(v___y_1840_);
v___x_1987_ = l_Array_extract___redArg(v___y_1840_, v_numParams_1954_, v___x_1986_);
lean_dec(v___y_1840_);
v___x_1988_ = lean_array_get_size(v___x_1987_);
v___x_1989_ = lean_array_get_size(v_fieldInfo_1982_);
v___x_1990_ = lean_nat_dec_eq(v___x_1988_, v___x_1989_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; uint8_t v_tag_1992_; 
lean_dec_ref(v___x_1987_);
lean_del_object(v___x_1984_);
lean_dec_ref(v_fieldInfo_1982_);
lean_dec_ref(v_ctorInfo_1981_);
lean_dec(v_declName_1836_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v___x_1991_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__9);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1991_, v_tag_1992_};
return _res;
}
else
{
lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___y_1995_; uint8_t v___y_1996_; 
v___x_1993_ = lean_unsigned_to_nat(0u);
v___x_1994_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(v___x_1989_, v_fieldInfo_1982_, v___x_1987_, v___x_1993_, v___x_1994_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
if (v___y_1996_ == 0)
{
lean_object* v___y_1997_; uint8_t v___y_1998_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_mkSpillObjs(v_declName_1836_, v___y_1995_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
v___y_1997_ = _res.v0;
v___y_1998_ = _res.v1;
}
if (v___y_1998_ == 0)
{
lean_object* v_fst_1999_; lean_object* v_snd_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2029_; 
v_fst_1999_ = lean_ctor_get(v___y_1997_, 0);
v_snd_2000_ = lean_ctor_get(v___y_1997_, 1);
v_isSharedCheck_2029_ = !lean_is_exclusive(v___y_1997_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2002_ = v___y_1997_;
v_isShared_2003_ = v_isSharedCheck_2029_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_snd_2000_);
lean_inc(v_fst_1999_);
lean_dec(v___y_1997_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2029_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
uint8_t v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2004_ = 1;
v___x_2005_ = l_Lean_Compiler_LCNF_CtorInfo_type(v_ctorInfo_1981_);
lean_inc_ref(v_ctorInfo_1981_);
if (v_isShared_2003_ == 0)
{
lean_ctor_set_tag(v___x_2002_, 5);
lean_ctor_set(v___x_2002_, 0, v_ctorInfo_1981_);
v___x_2007_ = v___x_2002_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_ctorInfo_1981_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_snd_2000_);
v___x_2007_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v_lctx_2010_; lean_object* v_nextIdx_2011_; lean_object* v___x_2013_; uint8_t v_isShared_2014_; uint8_t v_isSharedCheck_2027_; 
lean_inc(v_binderName_1698_);
lean_inc(v_fvarId_1697_);
v___x_2008_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2008_, 0, v_fvarId_1697_);
lean_ctor_set(v___x_2008_, 1, v_binderName_1698_);
lean_ctor_set(v___x_2008_, 2, v___x_2005_);
lean_ctor_set(v___x_2008_, 3, v___x_2007_);
v___x_2009_ = lean_st_ref_take(v_a_1684_);
v_lctx_2010_ = lean_ctor_get(v___x_2009_, 0);
v_nextIdx_2011_ = lean_ctor_get(v___x_2009_, 1);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2013_ = v___x_2009_;
v_isShared_2014_ = v_isSharedCheck_2027_;
goto v_resetjp_2012_;
}
else
{
lean_inc(v_nextIdx_2011_);
lean_inc(v_lctx_2010_);
lean_dec(v___x_2009_);
v___x_2013_ = lean_box(0);
v_isShared_2014_ = v_isSharedCheck_2027_;
goto v_resetjp_2012_;
}
v_resetjp_2012_:
{
lean_object* v___x_2015_; lean_object* v___x_2017_; 
lean_inc_ref(v___x_2008_);
v___x_2015_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2004_, v_lctx_2010_, v___x_2008_);
if (v_isShared_2014_ == 0)
{
lean_ctor_set(v___x_2013_, 0, v___x_2015_);
v___x_2017_ = v___x_2013_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_nextIdx_2011_);
v___x_2017_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
lean_object* v___x_2018_; lean_object* v___y_2019_; uint8_t v___y_2020_; 
v___x_2018_ = lean_st_ref_put(v_a_1684_, v___x_2017_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(v_decl_1680_, v_k_1681_, v_ctorInfo_1981_, v_fieldInfo_1982_, v___x_1987_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
v___y_2019_ = _res.v0;
v___y_2020_ = _res.v1;
}
lean_dec_ref(v___x_1987_);
lean_dec_ref(v_fieldInfo_1982_);
lean_dec_ref(v_ctorInfo_1981_);
if (v___y_2020_ == 0)
{
lean_object* v___x_2022_; 
if (v_isShared_1985_ == 0)
{
lean_ctor_set(v___x_1984_, 1, v___y_2019_);
lean_ctor_set(v___x_1984_, 0, v___x_2008_);
v___x_2022_ = v___x_1984_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v___y_2019_);
v___x_2022_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2023_; uint8_t v_tag_2024_; 
v___x_2023_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v_fst_1999_, v___x_2022_);
lean_dec(v_fst_1999_);
v_tag_2024_ = 0;
struct lean_results_1 _res = {v___x_2023_, v_tag_2024_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_2008_, 4);
lean_dec(v_fst_1999_);
lean_del_object(v___x_1984_);
struct lean_results_1 _res = {v___y_2019_, v___y_2020_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2030_; 
lean_dec_ref(v___x_1987_);
lean_del_object(v___x_1984_);
lean_dec_ref(v_fieldInfo_1982_);
lean_dec_ref(v_ctorInfo_1981_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2030_ = 1;
struct lean_results_1 _res = {v___y_1997_, v_tag_2030_};
return _res;
}
}
else
{
uint8_t v_tag_2031_; 
lean_dec_ref(v___x_1987_);
lean_del_object(v___x_1984_);
lean_dec_ref(v_fieldInfo_1982_);
lean_dec_ref(v_ctorInfo_1981_);
lean_dec(v_declName_1836_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2031_ = 1;
struct lean_results_1 _res = {v___y_1995_, v_tag_2031_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2033_; 
lean_dec(v_numParams_1954_);
lean_dec(v___y_1840_);
lean_dec(v_declName_1836_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2033_ = 1;
struct lean_results_1 _res = {v___y_1979_, v_tag_2033_};
return _res;
}
}
else
{
lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2046_; 
lean_inc(v_binderName_1698_);
lean_inc(v_fvarId_1697_);
lean_dec(v_numParams_1954_);
lean_dec(v___y_1840_);
lean_dec(v_declName_1836_);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_decl_1680_);
if (v_isSharedCheck_2046_ == 0)
{
lean_object* v_unused_2047_; lean_object* v_unused_2048_; lean_object* v_unused_2049_; lean_object* v_unused_2050_; 
v_unused_2047_ = lean_ctor_get(v_decl_1680_, 3);
lean_dec(v_unused_2047_);
v_unused_2048_ = lean_ctor_get(v_decl_1680_, 2);
lean_dec(v_unused_2048_);
v_unused_2049_ = lean_ctor_get(v_decl_1680_, 1);
lean_dec(v_unused_2049_);
v_unused_2050_ = lean_ctor_get(v_decl_1680_, 0);
lean_dec(v_unused_2050_);
v___x_2035_ = v_decl_1680_;
v_isShared_2036_ = v_isSharedCheck_2046_;
goto v_resetjp_2034_;
}
else
{
lean_dec(v_decl_1680_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2046_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2037_; lean_object* v___x_2039_; 
v___x_2037_ = l_Lean_Compiler_LCNF_LitValue_impureTypeScalarNumLit(v___y_1976_, v_cidx_1953_);
lean_dec(v_cidx_1953_);
if (v_isShared_1951_ == 0)
{
lean_ctor_set_tag(v___x_1950_, 0);
lean_ctor_set(v___x_1950_, 0, v___x_2037_);
v___x_2039_ = v___x_1950_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v___x_2037_);
v___x_2039_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
lean_object* v___x_2041_; 
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 3, v___x_2039_);
lean_ctor_set(v___x_2035_, 2, v___y_1976_);
v___x_2041_ = v___x_2035_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v_fvarId_1697_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v_binderName_1698_);
lean_ctor_set(v_reuseFailAlloc_2044_, 2, v___y_1976_);
lean_ctor_set(v_reuseFailAlloc_2044_, 3, v___x_2039_);
v___x_2041_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1681_, v___x_2041_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
else
{
uint8_t v_tag_2051_; 
lean_dec(v_numParams_1954_);
lean_dec(v_cidx_1953_);
lean_del_object(v___x_1950_);
lean_dec(v___y_1840_);
lean_dec(v_declName_1836_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2051_ = 1;
struct lean_results_1 _res = {v___y_1976_, v_tag_2051_};
return _res;
}
}
}
else
{
uint8_t v_tag_2052_; 
lean_dec(v_numParams_1954_);
lean_dec(v_cidx_1953_);
lean_dec(v_induct_1952_);
lean_del_object(v___x_1950_);
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec(v_declName_1836_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2052_ = 1;
struct lean_results_1 _res = {v___y_1955_, v_tag_2052_};
return _res;
}
}
}
case 7:
{
lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2072_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_isSharedCheck_2072_ = !lean_is_exclusive(v_val_1864_);
if (v_isSharedCheck_2072_ == 0)
{
lean_object* v_unused_2073_; 
v_unused_2073_ = lean_ctor_get(v_val_1864_, 0);
lean_dec(v_unused_2073_);
v___x_2055_ = v_val_1864_;
v_isShared_2056_ = v_isSharedCheck_2072_;
goto v_resetjp_2054_;
}
else
{
lean_dec(v_val_1864_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2072_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2060_; 
v___x_2057_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__11));
v___x_2058_ = l_Lean_Name_toString(v_declName_1836_, v___x_1703_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set_tag(v___x_2055_, 3);
lean_ctor_set(v___x_2055_, 0, v___x_2058_);
v___x_2060_ = v___x_2055_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v___x_2058_);
v___x_2060_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
lean_object* v___x_2062_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 5);
lean_ctor_set(v___x_1708_, 1, v___x_2060_);
lean_ctor_set(v___x_1708_, 0, v___x_2057_);
v___x_2062_ = v___x_1708_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2057_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v___x_2060_);
v___x_2062_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2066_; 
v___x_2063_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__13));
v___x_2064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2062_);
lean_ctor_set(v___x_2064_, 1, v___x_2063_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 0);
lean_ctor_set(v___x_1866_, 0, v___x_2064_);
v___x_2066_ = v___x_1866_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2064_);
v___x_2066_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_2066_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
}
default: 
{
lean_del_object(v___x_1866_);
lean_dec(v_val_1864_);
lean_dec_ref(v_args_1837_);
lean_del_object(v___x_1708_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(v_decl_1680_, v_k_1681_, v_declName_1836_, v___y_1840_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
}
else
{
lean_object* v___x_1861_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec(v_declName_1836_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v___x_1861_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___closed__4);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_1861_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
else
{
uint8_t v_tag_2077_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec(v_declName_1836_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2077_ = 1;
struct lean_results_1 _res = {v___y_1849_, v_tag_2077_};
return _res;
}
}
}
else
{
uint8_t v_tag_2078_; 
lean_dec(v___y_1840_);
lean_dec_ref(v_args_1837_);
lean_dec(v_declName_1836_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2078_ = 1;
struct lean_results_1 _res = {v___y_1842_, v_tag_2078_};
return _res;
}
}
else
{
uint8_t v_tag_2079_; 
lean_dec_ref(v_args_1837_);
lean_dec(v_declName_1836_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_k_1681_);
lean_dec_ref(v_decl_1680_);
v_tag_2079_ = 1;
struct lean_results_1 _res = {v___y_1840_, v_tag_2079_};
return _res;
}
}
case 4:
{
lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2106_; 
lean_inc_ref(v_type_1699_);
lean_inc(v_binderName_1698_);
lean_inc(v_fvarId_1697_);
lean_del_object(v___x_1708_);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_decl_1680_);
if (v_isSharedCheck_2106_ == 0)
{
lean_object* v_unused_2107_; lean_object* v_unused_2108_; lean_object* v_unused_2109_; lean_object* v_unused_2110_; 
v_unused_2107_ = lean_ctor_get(v_decl_1680_, 3);
lean_dec(v_unused_2107_);
v_unused_2108_ = lean_ctor_get(v_decl_1680_, 2);
lean_dec(v_unused_2108_);
v_unused_2109_ = lean_ctor_get(v_decl_1680_, 1);
lean_dec(v_unused_2109_);
v_unused_2110_ = lean_ctor_get(v_decl_1680_, 0);
lean_dec(v_unused_2110_);
v___x_2081_ = v_decl_1680_;
v_isShared_2082_ = v_isSharedCheck_2106_;
goto v_resetjp_2080_;
}
else
{
lean_dec(v_decl_1680_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2106_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v_fvarId_2083_; lean_object* v_args_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2105_; 
v_fvarId_2083_ = lean_ctor_get(v___x_1710_, 0);
v_args_2084_ = lean_ctor_get(v___x_1710_, 1);
v_isSharedCheck_2105_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2086_ = v___x_1710_;
v_isShared_2087_ = v_isSharedCheck_2105_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_args_2084_);
lean_inc(v_fvarId_2083_);
lean_dec(v___x_1710_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2105_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
size_t v_sz_2088_; size_t v___x_2089_; lean_object* v___y_2090_; uint8_t v___y_2091_; 
v_sz_2088_ = lean_array_size(v_args_2084_);
v___x_2089_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_2088_, v___x_2089_, v_args_2084_, v_a_1682_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
if (v___y_2091_ == 0)
{
lean_object* v___y_2092_; uint8_t v___y_2093_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1699_, v_a_1685_, v_a_1686_);
v___y_2092_ = _res.v0;
v___y_2093_ = _res.v1;
}
if (v___y_2093_ == 0)
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2094_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v___y_2092_);
lean_dec(v___y_2092_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set(v___x_2086_, 1, v___y_2090_);
v___x_2096_ = v___x_2086_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_fvarId_2083_);
lean_ctor_set(v_reuseFailAlloc_2102_, 1, v___y_2090_);
v___x_2096_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2098_; 
if (v_isShared_2082_ == 0)
{
lean_ctor_set(v___x_2081_, 3, v___x_2096_);
lean_ctor_set(v___x_2081_, 2, v___x_2094_);
v___x_2098_ = v___x_2081_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v_fvarId_1697_);
lean_ctor_set(v_reuseFailAlloc_2101_, 1, v_binderName_1698_);
lean_ctor_set(v_reuseFailAlloc_2101_, 2, v___x_2094_);
lean_ctor_set(v_reuseFailAlloc_2101_, 3, v___x_2096_);
v___x_2098_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_1681_, v___x_2098_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
}
}
}
else
{
uint8_t v_tag_2103_; 
lean_dec(v___y_2090_);
lean_del_object(v___x_2086_);
lean_dec(v_fvarId_2083_);
lean_del_object(v___x_2081_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2092_, v_tag_2103_};
return _res;
}
}
else
{
uint8_t v_tag_2104_; 
lean_del_object(v___x_2086_);
lean_dec(v_fvarId_2083_);
lean_del_object(v___x_2081_);
lean_dec_ref(v_type_1699_);
lean_dec(v_binderName_1698_);
lean_dec(v_fvarId_1697_);
lean_dec_ref(v_k_1681_);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___y_2090_, v_tag_2104_};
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
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v___x_2115_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__1));
v___x_2116_ = lean_unsigned_to_nat(15u);
v___x_2117_ = lean_unsigned_to_nat(336u);
v___x_2118_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2119_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2120_ = l_mkPanicMessageWithDecl(v___x_2119_, v___x_2118_, v___x_2117_, v___x_2116_, v___x_2115_);
return v___x_2120_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5(void){
_start:
{
lean_object* v___x_2123_; 
v___x_2123_ = l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
return v___x_2123_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7(void){
_start:
{
lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; 
v___x_2125_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__6));
v___x_2126_ = lean_unsigned_to_nat(6u);
v___x_2127_ = lean_unsigned_to_nat(315u);
v___x_2128_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2129_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2130_ = l_mkPanicMessageWithDecl(v___x_2129_, v___x_2128_, v___x_2127_, v___x_2126_, v___x_2125_);
return v___x_2130_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9(void){
_start:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2132_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__8));
v___x_2133_ = lean_unsigned_to_nat(6u);
v___x_2134_ = lean_unsigned_to_nat(317u);
v___x_2135_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2136_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2137_ = l_mkPanicMessageWithDecl(v___x_2136_, v___x_2135_, v___x_2134_, v___x_2133_, v___x_2132_);
return v___x_2137_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11(void){
_start:
{
lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___x_2139_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__10));
v___x_2140_ = lean_unsigned_to_nat(6u);
v___x_2141_ = lean_unsigned_to_nat(318u);
v___x_2142_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2143_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2144_ = l_mkPanicMessageWithDecl(v___x_2143_, v___x_2142_, v___x_2141_, v___x_2140_, v___x_2139_);
return v___x_2144_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13(void){
_start:
{
lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v___x_2146_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__12));
v___x_2147_ = lean_unsigned_to_nat(45u);
v___x_2148_ = lean_unsigned_to_nat(316u);
v___x_2149_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__0));
v___x_2150_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2151_ = l_mkPanicMessageWithDecl(v___x_2150_, v___x_2149_, v___x_2148_, v___x_2147_, v___x_2146_);
return v___x_2151_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2154_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__1));
v___x_2155_ = lean_unsigned_to_nat(18u);
v___x_2156_ = lean_unsigned_to_nat(358u);
v___x_2157_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__0));
v___x_2158_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity___closed__0));
v___x_2159_ = l_mkPanicMessageWithDecl(v___x_2158_, v___x_2157_, v___x_2156_, v___x_2155_, v___x_2154_);
return v___x_2159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(lean_object* v_discr_2160_, lean_object* v_k_2161_, lean_object* v_ctorInfo_2162_, lean_object* v_spills_2163_, lean_object* v_params_2164_, lean_object* v_fields_2165_, lean_object* v_i_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
lean_object* v___y_2174_; lean_object* v___y_2175_; lean_object* v___y_2176_; lean_object* v___y_2177_; lean_object* v___y_2178_; lean_object* v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = lean_array_get_size(v_params_2164_);
v___x_2183_ = lean_nat_dec_lt(v_i_2166_, v___x_2182_);
if (v___x_2183_ == 0)
{
lean_object* v___x_2184_; uint8_t v___x_2185_; 
lean_dec(v_discr_2160_);
v___x_2184_ = lean_array_get_size(v_fields_2165_);
v___x_2185_ = lean_nat_dec_lt(v_i_2166_, v___x_2184_);
lean_dec(v_i_2166_);
if (v___x_2185_ == 0)
{
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_2161_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_);
}
else
{
lean_dec_ref(v_k_2161_);
v___y_2174_ = v_a_2167_;
v___y_2175_ = v_a_2168_;
v___y_2176_ = v_a_2169_;
v___y_2177_ = v_a_2170_;
v___y_2178_ = v_a_2171_;
goto v___jp_2173_;
}
}
else
{
lean_object* v___x_2188_; uint8_t v___x_2189_; 
v___x_2188_ = lean_array_get_size(v_fields_2165_);
v___x_2189_ = lean_nat_dec_lt(v_i_2166_, v___x_2188_);
if (v___x_2189_ == 0)
{
lean_dec(v_i_2166_);
lean_dec_ref(v_k_2161_);
lean_dec(v_discr_2160_);
v___y_2174_ = v_a_2167_;
v___y_2175_ = v_a_2168_;
v___y_2176_ = v_a_2169_;
v___y_2177_ = v_a_2170_;
v___y_2178_ = v_a_2171_;
goto v___jp_2173_;
}
else
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v_fst_2192_; lean_object* v_snd_2193_; lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2240_; 
v___x_2190_ = lean_array_fget_borrowed(v_fields_2165_, v_i_2166_);
lean_inc(v___x_2190_);
lean_inc(v_discr_2160_);
v___x_2191_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerProj(v_discr_2160_, v_spills_2163_, v_ctorInfo_2162_, v___x_2190_);
v_fst_2192_ = lean_ctor_get(v___x_2191_, 0);
v_snd_2193_ = lean_ctor_get(v___x_2191_, 1);
v_isSharedCheck_2240_ = !lean_is_exclusive(v___x_2191_);
if (v_isSharedCheck_2240_ == 0)
{
v___x_2195_ = v___x_2191_;
v_isShared_2196_ = v_isSharedCheck_2240_;
goto v_resetjp_2194_;
}
else
{
lean_inc(v_snd_2193_);
lean_inc(v_fst_2192_);
lean_dec(v___x_2191_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2240_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v___x_2197_; 
v___x_2197_ = lean_array_fget_borrowed(v_params_2164_, v_i_2166_);
if (lean_obj_tag(v_fst_2192_) == 1)
{
lean_object* v_fvarId_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v_subst_2201_; lean_object* v_jpParamMask_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2215_; 
lean_del_object(v___x_2195_);
lean_dec(v_snd_2193_);
v_fvarId_2198_ = lean_ctor_get(v___x_2197_, 0);
v___x_2199_ = lean_box(0);
v___x_2200_ = lean_st_ref_take(v_a_2167_);
v_subst_2201_ = lean_ctor_get(v___x_2200_, 0);
v_jpParamMask_2202_ = lean_ctor_get(v___x_2200_, 1);
v_isSharedCheck_2215_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2215_ == 0)
{
v___x_2204_ = v___x_2200_;
v_isShared_2205_ = v_isSharedCheck_2215_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_jpParamMask_2202_);
lean_inc(v_subst_2201_);
lean_dec(v___x_2200_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2215_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2208_; 
lean_inc(v_fvarId_2198_);
v___x_2206_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_subst_2201_, v_fvarId_2198_, v___x_2199_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 0, v___x_2206_);
v___x_2208_ = v___x_2204_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2214_; 
v_reuseFailAlloc_2214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2214_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2214_, 1, v_jpParamMask_2202_);
v___x_2208_ = v_reuseFailAlloc_2214_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2209_ = lean_st_ref_put(v_a_2167_, v___x_2208_);
v___x_2210_ = lean_unsigned_to_nat(1u);
v___x_2211_ = lean_nat_add(v_i_2166_, v___x_2210_);
lean_dec(v_i_2166_);
v_i_2166_ = v___x_2211_;
goto _start;
}
}
}
else
{
lean_object* v_fvarId_2216_; lean_object* v_binderName_2217_; uint8_t v___x_2218_; lean_object* v_decl_2219_; lean_object* v___x_2220_; lean_object* v_lctx_2221_; lean_object* v_nextIdx_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2239_; 
v_fvarId_2216_ = lean_ctor_get(v___x_2197_, 0);
v_binderName_2217_ = lean_ctor_get(v___x_2197_, 1);
v___x_2218_ = 1;
lean_inc(v_binderName_2217_);
lean_inc(v_fvarId_2216_);
v_decl_2219_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_decl_2219_, 0, v_fvarId_2216_);
lean_ctor_set(v_decl_2219_, 1, v_binderName_2217_);
lean_ctor_set(v_decl_2219_, 2, v_snd_2193_);
lean_ctor_set(v_decl_2219_, 3, v_fst_2192_);
v___x_2220_ = lean_st_ref_take(v_a_2169_);
v_lctx_2221_ = lean_ctor_get(v___x_2220_, 0);
v_nextIdx_2222_ = lean_ctor_get(v___x_2220_, 1);
v_isSharedCheck_2239_ = !lean_is_exclusive(v___x_2220_);
if (v_isSharedCheck_2239_ == 0)
{
v___x_2224_ = v___x_2220_;
v_isShared_2225_ = v_isSharedCheck_2239_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_nextIdx_2222_);
lean_inc(v_lctx_2221_);
lean_dec(v___x_2220_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2239_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2226_; lean_object* v___x_2228_; 
lean_inc_ref(v_decl_2219_);
v___x_2226_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2218_, v_lctx_2221_, v_decl_2219_);
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 0, v___x_2226_);
v___x_2228_ = v___x_2224_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___x_2226_);
lean_ctor_set(v_reuseFailAlloc_2238_, 1, v_nextIdx_2222_);
v___x_2228_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___y_2232_; uint8_t v___y_2233_; 
v___x_2229_ = lean_st_ref_put(v_a_2169_, v___x_2228_);
v___x_2230_ = lean_unsigned_to_nat(1u);
v___x_2231_ = lean_nat_add(v_i_2166_, v___x_2230_);
lean_dec(v_i_2166_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(v_discr_2160_, v_k_2161_, v_ctorInfo_2162_, v_spills_2163_, v_params_2164_, v_fields_2165_, v___x_2231_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
if (v___y_2233_ == 0)
{
lean_object* v___x_2235_; 
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 1, v___y_2232_);
lean_ctor_set(v___x_2195_, 0, v_decl_2219_);
v___x_2235_ = v___x_2195_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v_decl_2219_);
lean_ctor_set(v_reuseFailAlloc_2237_, 1, v___y_2232_);
v___x_2235_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
uint8_t v_tag_2236_; 
v_tag_2236_ = 0;
struct lean_results_1 _res = {v___x_2235_, v_tag_2236_};
return _res;
}
}
else
{
lean_dec_ref_known(v_decl_2219_, 4);
lean_del_object(v___x_2195_);
struct lean_results_1 _res = {v___y_2232_, v___y_2233_};
return _res;
}
}
}
}
}
}
}
v___jp_2173_:
{
lean_object* v___x_2179_; 
v___x_2179_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2179_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(lean_object* v_discr_2241_, lean_object* v_alt_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_){
_start:
{
if (lean_ptr_tag(v_alt_2242_) == 0)
{
lean_object* v_ctorName_2249_; lean_object* v_params_2250_; lean_object* v_code_2251_; lean_object* v___y_2252_; uint8_t v___y_2253_; 
v_ctorName_2249_ = lean_ctor_get(v_alt_2242_, 0);
lean_inc(v_ctorName_2249_);
v_params_2250_ = lean_ctor_get(v_alt_2242_, 1);
lean_inc_ref(v_params_2250_);
v_code_2251_ = lean_ctor_get(v_alt_2242_, 2);
lean_inc_ref(v_code_2251_);
lean_dec_ref_known(v_alt_2242_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_ctorName_2249_, v_a_2246_, v_a_2247_);
v___y_2252_ = _res.v0;
v___y_2253_ = _res.v1;
}
if (v___y_2253_ == 0)
{
lean_object* v_ctorInfo_2254_; lean_object* v_fieldInfo_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2278_; 
v_ctorInfo_2254_ = lean_ctor_get(v___y_2252_, 0);
v_fieldInfo_2255_ = lean_ctor_get(v___y_2252_, 1);
v_isSharedCheck_2278_ = !lean_is_exclusive(v___y_2252_);
if (v_isSharedCheck_2278_ == 0)
{
v___x_2257_ = v___y_2252_;
v_isShared_2258_ = v_isSharedCheck_2278_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_fieldInfo_2255_);
lean_inc(v_ctorInfo_2254_);
lean_dec(v___y_2252_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2278_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2259_; lean_object* v___y_2261_; lean_object* v___x_2273_; uint8_t v___x_2274_; 
v___x_2259_ = lean_unsigned_to_nat(0u);
v___x_2273_ = lean_array_get_size(v_fieldInfo_2255_);
v___x_2274_ = lean_nat_dec_lt(v___x_2259_, v___x_2273_);
if (v___x_2274_ == 0)
{
v___y_2261_ = v___x_2259_;
goto v___jp_2260_;
}
else
{
size_t v___x_2275_; size_t v___x_2276_; lean_object* v___x_2277_; 
v___x_2275_ = ((size_t)0ULL);
v___x_2276_ = lean_usize_of_nat(v___x_2273_);
v___x_2277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_spec__10(v_fieldInfo_2255_, v___x_2275_, v___x_2276_, v___x_2259_);
v___y_2261_ = v___x_2277_;
goto v___jp_2260_;
}
v___jp_2260_:
{
lean_object* v___y_2262_; uint8_t v___y_2263_; 
lean_inc(v_discr_2241_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerSpillObjs(v_discr_2241_, v___y_2261_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
lean_dec(v___y_2261_);
if (v___y_2263_ == 0)
{
lean_object* v___y_2264_; uint8_t v___y_2265_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(v_discr_2241_, v_code_2251_, v_ctorInfo_2254_, v___y_2262_, v_params_2250_, v_fieldInfo_2255_, v___x_2259_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_);
v___y_2264_ = _res.v0;
v___y_2265_ = _res.v1;
}
lean_dec_ref(v_fieldInfo_2255_);
lean_dec_ref(v_params_2250_);
if (v___y_2265_ == 0)
{
lean_object* v___x_2266_; lean_object* v___x_2268_; 
v___x_2266_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_attachLetDecls(v___y_2262_, v___y_2264_);
lean_dec(v___y_2262_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set_tag(v___x_2257_, 1);
lean_ctor_set(v___x_2257_, 1, v___x_2266_);
v___x_2268_ = v___x_2257_;
goto v_reusejp_2267_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v_ctorInfo_2254_);
lean_ctor_set(v_reuseFailAlloc_2270_, 1, v___x_2266_);
v___x_2268_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2267_;
}
v_reusejp_2267_:
{
uint8_t v_tag_2269_; 
v_tag_2269_ = 0;
struct lean_results_1 _res = {v___x_2268_, v_tag_2269_};
return _res;
}
}
else
{
uint8_t v_tag_2271_; 
lean_dec(v___y_2262_);
lean_del_object(v___x_2257_);
lean_dec_ref(v_ctorInfo_2254_);
v_tag_2271_ = 1;
struct lean_results_1 _res = {v___y_2264_, v_tag_2271_};
return _res;
}
}
else
{
uint8_t v_tag_2272_; 
lean_del_object(v___x_2257_);
lean_dec_ref(v_fieldInfo_2255_);
lean_dec_ref(v_ctorInfo_2254_);
lean_dec_ref(v_code_2251_);
lean_dec_ref(v_params_2250_);
lean_dec(v_discr_2241_);
v_tag_2272_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2272_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2279_; 
lean_dec_ref(v_code_2251_);
lean_dec_ref(v_params_2250_);
lean_dec(v_discr_2241_);
v_tag_2279_ = 1;
struct lean_results_1 _res = {v___y_2252_, v_tag_2279_};
return _res;
}
}
else
{
lean_object* v_code_2280_; lean_object* v___x_2282_; uint8_t v_isShared_2283_; uint8_t v_isSharedCheck_2291_; 
lean_dec(v_discr_2241_);
v_code_2280_ = lean_ctor_get(v_alt_2242_, 0);
v_isSharedCheck_2291_ = !lean_is_exclusive(v_alt_2242_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2282_ = v_alt_2242_;
v_isShared_2283_ = v_isSharedCheck_2291_;
goto v_resetjp_2281_;
}
else
{
lean_inc(v_code_2280_);
lean_dec(v_alt_2242_);
v___x_2282_ = lean_box(0);
v_isShared_2283_ = v_isSharedCheck_2291_;
goto v_resetjp_2281_;
}
v_resetjp_2281_:
{
lean_object* v___y_2284_; uint8_t v___y_2285_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_code_2280_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_);
v___y_2284_ = _res.v0;
v___y_2285_ = _res.v1;
}
if (v___y_2285_ == 0)
{
lean_object* v___x_2287_; 
if (v_isShared_2283_ == 0)
{
lean_ctor_set(v___x_2282_, 0, v___y_2284_);
v___x_2287_ = v___x_2282_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___y_2284_);
v___x_2287_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
uint8_t v_tag_2288_; 
v_tag_2288_ = 0;
struct lean_results_1 _res = {v___x_2287_, v_tag_2288_};
return _res;
}
}
else
{
uint8_t v_tag_2290_; 
lean_del_object(v___x_2282_);
v_tag_2290_ = 1;
struct lean_results_1 _res = {v___y_2284_, v_tag_2290_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(lean_object* v_fvarId_2292_, size_t v_sz_2293_, size_t v_i_2294_, lean_object* v_bs_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_){
_start:
{
uint8_t v___x_2302_; 
v___x_2302_ = lean_usize_dec_lt(v_i_2294_, v_sz_2293_);
if (v___x_2302_ == 0)
{
uint8_t v_tag_2303_; 
lean_dec(v_fvarId_2292_);
v_tag_2303_ = 0;
struct lean_results_1 _res = {v_bs_2295_, v_tag_2303_};
return _res;
}
else
{
lean_object* v_v_2304_; lean_object* v___x_2305_; lean_object* v_bs_x27_2306_; lean_object* v___y_2307_; uint8_t v___y_2308_; 
v_v_2304_ = lean_array_uget(v_bs_2295_, v_i_2294_);
v___x_2305_ = lean_unsigned_to_nat(0u);
v_bs_x27_2306_ = lean_array_uset(v_bs_2295_, v_i_2294_, v___x_2305_);
lean_inc(v_fvarId_2292_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(v_fvarId_2292_, v_v_2304_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_);
v___y_2307_ = _res.v0;
v___y_2308_ = _res.v1;
}
if (v___y_2308_ == 0)
{
size_t v___x_2309_; size_t v___x_2310_; lean_object* v___x_2311_; 
v___x_2309_ = ((size_t)1ULL);
v___x_2310_ = lean_usize_add(v_i_2294_, v___x_2309_);
v___x_2311_ = lean_array_uset(v_bs_x27_2306_, v_i_2294_, v___y_2307_);
v_i_2294_ = v___x_2310_;
v_bs_2295_ = v___x_2311_;
goto _start;
}
else
{
uint8_t v_tag_2314_; 
lean_dec_ref(v_bs_x27_2306_);
lean_dec(v_fvarId_2292_);
v_tag_2314_ = 1;
struct lean_results_1 _res = {v___y_2307_, v_tag_2314_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(lean_object* v_c_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
switch(lean_ptr_tag(v_c_2315_))
{
case 0:
{
lean_object* v_decl_2322_; lean_object* v_k_2323_; 
v_decl_2322_ = lean_ctor_get(v_c_2315_, 0);
lean_inc_ref(v_decl_2322_);
v_k_2323_ = lean_ctor_get(v_c_2315_, 1);
lean_inc_ref(v_k_2323_);
lean_dec_ref_known(v_c_2315_, 2);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(v_decl_2322_, v_k_2323_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
case 1:
{
lean_object* v___x_2326_; 
lean_dec_ref_known(v_c_2315_, 2);
v___x_2326_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2326_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
case 2:
{
lean_object* v_decl_2329_; lean_object* v_k_2330_; lean_object* v___x_2332_; uint8_t v_isShared_2333_; uint8_t v_isSharedCheck_2399_; 
v_decl_2329_ = lean_ctor_get(v_c_2315_, 0);
v_k_2330_ = lean_ctor_get(v_c_2315_, 1);
v_isSharedCheck_2399_ = !lean_is_exclusive(v_c_2315_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2332_ = v_c_2315_;
v_isShared_2333_ = v_isSharedCheck_2399_;
goto v_resetjp_2331_;
}
else
{
lean_inc(v_k_2330_);
lean_inc(v_decl_2329_);
lean_dec(v_c_2315_);
v___x_2332_ = lean_box(0);
v_isShared_2333_ = v_isSharedCheck_2399_;
goto v_resetjp_2331_;
}
v_resetjp_2331_:
{
lean_object* v_fvarId_2334_; lean_object* v_binderName_2335_; lean_object* v_params_2336_; lean_object* v_type_2337_; lean_object* v_value_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2398_; 
v_fvarId_2334_ = lean_ctor_get(v_decl_2329_, 0);
v_binderName_2335_ = lean_ctor_get(v_decl_2329_, 1);
v_params_2336_ = lean_ctor_get(v_decl_2329_, 2);
v_type_2337_ = lean_ctor_get(v_decl_2329_, 3);
v_value_2338_ = lean_ctor_get(v_decl_2329_, 4);
v_isSharedCheck_2398_ = !lean_is_exclusive(v_decl_2329_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2340_ = v_decl_2329_;
v_isShared_2341_ = v_isSharedCheck_2398_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_value_2338_);
lean_inc(v_type_2337_);
lean_inc(v_params_2336_);
lean_inc(v_binderName_2335_);
lean_inc(v_fvarId_2334_);
lean_dec(v_decl_2329_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2398_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
size_t v_sz_2342_; size_t v___x_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; 
v_sz_2342_ = lean_array_size(v_params_2336_);
v___x_2343_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_2342_, v___x_2343_, v_params_2336_, v_a_2316_, v_a_2318_, v_a_2319_, v_a_2320_);
v___y_2344_ = _res.v0;
v___y_2345_ = _res.v1;
}
if (v___y_2345_ == 0)
{
size_t v_sz_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v_subst_2349_; lean_object* v_jpParamMask_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2396_; 
v_sz_2346_ = lean_array_size(v___y_2344_);
lean_inc(v___y_2344_);
v___x_2347_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__3(v_sz_2346_, v___x_2343_, v___y_2344_);
v___x_2348_ = lean_st_ref_take(v_a_2316_);
v_subst_2349_ = lean_ctor_get(v___x_2348_, 0);
v_jpParamMask_2350_ = lean_ctor_get(v___x_2348_, 1);
v_isSharedCheck_2396_ = !lean_is_exclusive(v___x_2348_);
if (v_isSharedCheck_2396_ == 0)
{
v___x_2352_ = v___x_2348_;
v_isShared_2353_ = v_isSharedCheck_2396_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_jpParamMask_2350_);
lean_inc(v_subst_2349_);
lean_dec(v___x_2348_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2396_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v___x_2354_; lean_object* v___x_2356_; 
lean_inc_ref(v___x_2347_);
lean_inc(v_fvarId_2334_);
v___x_2354_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Param_toImpure_spec__0___redArg(v_jpParamMask_2350_, v_fvarId_2334_, v___x_2347_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 1, v___x_2354_);
v___x_2356_ = v___x_2352_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v_subst_2349_);
lean_ctor_set(v_reuseFailAlloc_2395_, 1, v___x_2354_);
v___x_2356_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
lean_object* v___x_2357_; lean_object* v___y_2359_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2357_ = lean_st_ref_put(v_a_2316_, v___x_2356_);
v___x_2388_ = lean_unsigned_to_nat(0u);
v___x_2389_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__3));
v___x_2390_ = l_Array_zip___redArg(v___y_2344_, v___x_2347_);
lean_dec_ref(v___x_2347_);
v___x_2391_ = lean_array_get_size(v___x_2390_);
v___x_2392_ = lean_nat_dec_lt(v___x_2388_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_dec_ref(v___x_2390_);
v___y_2359_ = v___x_2389_;
goto v___jp_2358_;
}
else
{
size_t v___x_2393_; lean_object* v___x_2394_; 
v___x_2393_ = lean_usize_of_nat(v___x_2391_);
v___x_2394_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__4(v___x_2390_, v___x_2343_, v___x_2393_, v___x_2389_);
lean_dec_ref(v___x_2390_);
v___y_2359_ = v___x_2394_;
goto v___jp_2358_;
}
v___jp_2358_:
{
lean_object* v___y_2360_; uint8_t v___y_2361_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_value_2338_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
v___y_2360_ = _res.v0;
v___y_2361_ = _res.v1;
}
if (v___y_2361_ == 0)
{
lean_object* v___y_2362_; uint8_t v___y_2363_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_2330_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v___x_2364_; lean_object* v___y_2365_; uint8_t v___y_2366_; 
v___x_2364_ = lean_array_get_size(v___y_2344_);
lean_dec(v___y_2344_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_lowerResultType(v_type_2337_, v___x_2364_, v_a_2319_, v_a_2320_);
v___y_2365_ = _res.v0;
v___y_2366_ = _res.v1;
}
lean_dec_ref(v_type_2337_);
if (v___y_2366_ == 0)
{
uint8_t v___x_2367_; lean_object* v___x_2369_; 
v___x_2367_ = 1;
if (v_isShared_2341_ == 0)
{
lean_ctor_set(v___x_2340_, 4, v___y_2360_);
lean_ctor_set(v___x_2340_, 3, v___y_2365_);
lean_ctor_set(v___x_2340_, 2, v___y_2359_);
v___x_2369_ = v___x_2340_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v_fvarId_2334_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v_binderName_2335_);
lean_ctor_set(v_reuseFailAlloc_2386_, 2, v___y_2359_);
lean_ctor_set(v_reuseFailAlloc_2386_, 3, v___y_2365_);
lean_ctor_set(v_reuseFailAlloc_2386_, 4, v___y_2360_);
v___x_2369_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
lean_object* v___x_2370_; lean_object* v_lctx_2371_; lean_object* v_nextIdx_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2385_; 
v___x_2370_ = lean_st_ref_take(v_a_2318_);
v_lctx_2371_ = lean_ctor_get(v___x_2370_, 0);
v_nextIdx_2372_ = lean_ctor_get(v___x_2370_, 1);
v_isSharedCheck_2385_ = !lean_is_exclusive(v___x_2370_);
if (v_isSharedCheck_2385_ == 0)
{
v___x_2374_ = v___x_2370_;
v_isShared_2375_ = v_isSharedCheck_2385_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_nextIdx_2372_);
lean_inc(v_lctx_2371_);
lean_dec(v___x_2370_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2385_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2376_; lean_object* v___x_2378_; 
lean_inc_ref(v___x_2369_);
v___x_2376_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v___x_2367_, v_lctx_2371_, v___x_2369_);
if (v_isShared_2375_ == 0)
{
lean_ctor_set(v___x_2374_, 0, v___x_2376_);
v___x_2378_ = v___x_2374_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v___x_2376_);
lean_ctor_set(v_reuseFailAlloc_2384_, 1, v_nextIdx_2372_);
v___x_2378_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
lean_object* v___x_2379_; lean_object* v___x_2381_; 
v___x_2379_ = lean_st_ref_put(v_a_2318_, v___x_2378_);
if (v_isShared_2333_ == 0)
{
lean_ctor_set(v___x_2332_, 1, v___y_2362_);
lean_ctor_set(v___x_2332_, 0, v___x_2369_);
v___x_2381_ = v___x_2332_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v___x_2369_);
lean_ctor_set(v_reuseFailAlloc_2383_, 1, v___y_2362_);
v___x_2381_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
uint8_t v_tag_2382_; 
v_tag_2382_ = 0;
struct lean_results_1 _res = {v___x_2381_, v_tag_2382_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2387_; 
lean_dec(v___y_2362_);
lean_dec(v___y_2360_);
lean_dec_ref(v___y_2359_);
lean_del_object(v___x_2340_);
lean_dec(v_binderName_2335_);
lean_dec(v_fvarId_2334_);
lean_del_object(v___x_2332_);
v_tag_2387_ = 1;
struct lean_results_1 _res = {v___y_2365_, v_tag_2387_};
return _res;
}
}
else
{
lean_dec(v___y_2360_);
lean_dec_ref(v___y_2359_);
lean_dec(v___y_2344_);
lean_del_object(v___x_2340_);
lean_dec_ref(v_type_2337_);
lean_dec(v_binderName_2335_);
lean_dec(v_fvarId_2334_);
lean_del_object(v___x_2332_);
struct lean_results_1 _res = {v___y_2362_, v___y_2363_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2359_);
lean_dec(v___y_2344_);
lean_del_object(v___x_2340_);
lean_dec_ref(v_type_2337_);
lean_dec(v_binderName_2335_);
lean_dec(v_fvarId_2334_);
lean_del_object(v___x_2332_);
lean_dec_ref(v_k_2330_);
struct lean_results_1 _res = {v___y_2360_, v___y_2361_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2397_; 
lean_del_object(v___x_2340_);
lean_dec_ref(v_value_2338_);
lean_dec_ref(v_type_2337_);
lean_dec(v_binderName_2335_);
lean_dec(v_fvarId_2334_);
lean_del_object(v___x_2332_);
lean_dec_ref(v_k_2330_);
v_tag_2397_ = 1;
struct lean_results_1 _res = {v___y_2344_, v_tag_2397_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_fvarId_2400_; lean_object* v_args_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2424_; 
v_fvarId_2400_ = lean_ctor_get(v_c_2315_, 0);
v_args_2401_ = lean_ctor_get(v_c_2315_, 1);
v_isSharedCheck_2424_ = !lean_is_exclusive(v_c_2315_);
if (v_isSharedCheck_2424_ == 0)
{
v___x_2403_ = v_c_2315_;
v_isShared_2404_ = v_isSharedCheck_2424_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_args_2401_);
lean_inc(v_fvarId_2400_);
lean_dec(v_c_2315_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2424_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v_a_2406_; lean_object* v___x_2411_; lean_object* v_jpParamMask_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; 
v___x_2411_ = lean_st_ref_get(v_a_2316_);
v_jpParamMask_2412_ = lean_ctor_get(v___x_2411_, 1);
lean_inc_ref(v_jpParamMask_2412_);
lean_dec(v___x_2411_);
v___x_2413_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__5(v_jpParamMask_2412_, v_fvarId_2400_);
lean_dec_ref(v_jpParamMask_2412_);
v___x_2414_ = lean_unsigned_to_nat(0u);
v___x_2415_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__4));
v___x_2416_ = l_Array_zip___redArg(v_args_2401_, v___x_2413_);
lean_dec_ref(v___x_2413_);
lean_dec_ref(v_args_2401_);
v___x_2417_ = lean_array_get_size(v___x_2416_);
v___x_2418_ = lean_nat_dec_lt(v___x_2414_, v___x_2417_);
if (v___x_2418_ == 0)
{
lean_dec_ref(v___x_2416_);
v_a_2406_ = v___x_2415_;
goto v___jp_2405_;
}
else
{
size_t v___x_2419_; size_t v___x_2420_; lean_object* v___y_2421_; uint8_t v___y_2422_; 
v___x_2419_ = ((size_t)0ULL);
v___x_2420_ = lean_usize_of_nat(v___x_2417_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(v___x_2416_, v___x_2419_, v___x_2420_, v___x_2415_, v_a_2316_);
v___y_2421_ = _res.v0;
v___y_2422_ = _res.v1;
}
lean_dec_ref(v___x_2416_);
if (v___y_2422_ == 0)
{
v_a_2406_ = v___y_2421_;
goto v___jp_2405_;
}
else
{
uint8_t v_tag_2423_; 
lean_del_object(v___x_2403_);
lean_dec(v_fvarId_2400_);
v_tag_2423_ = 1;
struct lean_results_1 _res = {v___y_2421_, v_tag_2423_};
return _res;
}
}
v___jp_2405_:
{
lean_object* v___x_2408_; 
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 1, v_a_2406_);
v___x_2408_ = v___x_2403_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2410_; 
v_reuseFailAlloc_2410_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2410_, 0, v_fvarId_2400_);
lean_ctor_set(v_reuseFailAlloc_2410_, 1, v_a_2406_);
v___x_2408_ = v_reuseFailAlloc_2410_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
uint8_t v_tag_2409_; 
v_tag_2409_ = 0;
struct lean_results_1 _res = {v___x_2408_, v_tag_2409_};
return _res;
}
}
}
}
case 4:
{
lean_object* v_cases_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2501_; 
v_cases_2425_ = lean_ctor_get(v_c_2315_, 0);
v_isSharedCheck_2501_ = !lean_is_exclusive(v_c_2315_);
if (v_isSharedCheck_2501_ == 0)
{
v___x_2427_ = v_c_2315_;
v_isShared_2428_ = v_isSharedCheck_2501_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_cases_2425_);
lean_dec(v_c_2315_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2501_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v_typeName_2429_; lean_object* v_resultType_2430_; lean_object* v_discr_2431_; lean_object* v_alts_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2500_; 
v_typeName_2429_ = lean_ctor_get(v_cases_2425_, 0);
v_resultType_2430_ = lean_ctor_get(v_cases_2425_, 1);
v_discr_2431_ = lean_ctor_get(v_cases_2425_, 2);
v_alts_2432_ = lean_ctor_get(v_cases_2425_, 3);
v_isSharedCheck_2500_ = !lean_is_exclusive(v_cases_2425_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2434_ = v_cases_2425_;
v_isShared_2435_ = v_isSharedCheck_2500_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_alts_2432_);
lean_inc(v_discr_2431_);
lean_inc(v_resultType_2430_);
lean_inc(v_typeName_2429_);
lean_dec(v_cases_2425_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2500_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2436_; lean_object* v___y_2437_; uint8_t v___y_2438_; 
v___x_2436_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__5);
lean_inc(v_typeName_2429_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_typeName_2429_, v_a_2319_, v_a_2320_);
v___y_2437_ = _res.v0;
v___y_2438_ = _res.v1;
}
if (v___y_2438_ == 0)
{
if (lean_obj_tag(v___y_2437_) == 1)
{
lean_object* v_val_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; uint8_t v___x_2442_; 
lean_del_object(v___x_2434_);
lean_dec_ref(v_resultType_2430_);
lean_dec(v_typeName_2429_);
lean_del_object(v___x_2427_);
v_val_2439_ = lean_ctor_get(v___y_2437_, 0);
lean_inc(v_val_2439_);
lean_dec_ref_known(v___y_2437_, 1);
v___x_2440_ = lean_array_get_size(v_alts_2432_);
v___x_2441_ = lean_unsigned_to_nat(1u);
v___x_2442_ = lean_nat_dec_eq(v___x_2440_, v___x_2441_);
if (v___x_2442_ == 0)
{
lean_object* v___x_2443_; 
lean_dec(v_val_2439_);
lean_dec_ref(v_alts_2432_);
lean_dec(v_discr_2431_);
v___x_2443_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__7);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2443_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
else
{
lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2446_ = lean_unsigned_to_nat(0u);
v___x_2447_ = lean_array_get(v___x_2436_, v_alts_2432_, v___x_2446_);
lean_dec_ref(v_alts_2432_);
if (lean_obj_tag(v___x_2447_) == 0)
{
lean_object* v_ctorName_2448_; lean_object* v_params_2449_; lean_object* v_code_2450_; lean_object* v_ctorName_2451_; lean_object* v_fieldIdx_2452_; uint8_t v___x_2453_; 
v_ctorName_2448_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_ctorName_2448_);
v_params_2449_ = lean_ctor_get(v___x_2447_, 1);
lean_inc_ref(v_params_2449_);
v_code_2450_ = lean_ctor_get(v___x_2447_, 2);
lean_inc_ref(v_code_2450_);
lean_dec_ref_known(v___x_2447_, 3);
v_ctorName_2451_ = lean_ctor_get(v_val_2439_, 0);
lean_inc(v_ctorName_2451_);
v_fieldIdx_2452_ = lean_ctor_get(v_val_2439_, 2);
lean_inc(v_fieldIdx_2452_);
lean_dec(v_val_2439_);
v___x_2453_ = lean_name_eq(v_ctorName_2448_, v_ctorName_2451_);
lean_dec(v_ctorName_2451_);
lean_dec(v_ctorName_2448_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; 
lean_dec(v_fieldIdx_2452_);
lean_dec_ref(v_code_2450_);
lean_dec_ref(v_params_2449_);
lean_dec(v_discr_2431_);
v___x_2454_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__9);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2454_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
else
{
lean_object* v___x_2457_; uint8_t v___x_2458_; 
v___x_2457_ = lean_array_get_size(v_params_2449_);
v___x_2458_ = lean_nat_dec_lt(v_fieldIdx_2452_, v___x_2457_);
if (v___x_2458_ == 0)
{
lean_object* v___x_2459_; 
lean_dec(v_fieldIdx_2452_);
lean_dec_ref(v_code_2450_);
lean_dec_ref(v_params_2449_);
lean_dec(v_discr_2431_);
v___x_2459_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__11);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2459_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
else
{
lean_object* v___x_2462_; lean_object* v___y_2463_; uint8_t v___y_2464_; 
v___x_2462_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(v___x_2457_, v_params_2449_, v_fieldIdx_2452_, v_discr_2431_, v___x_2446_, v___x_2462_, v_a_2316_);
v___y_2463_ = _res.v0;
v___y_2464_ = _res.v1;
}
lean_dec(v_fieldIdx_2452_);
lean_dec_ref(v_params_2449_);
if (v___y_2464_ == 0)
{
lean_dec(v___y_2463_);
v_c_2315_ = v_code_2450_;
goto _start;
}
else
{
uint8_t v_tag_2467_; 
lean_dec_ref(v_code_2450_);
v_tag_2467_ = 1;
struct lean_results_1 _res = {v___y_2463_, v_tag_2467_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2468_; 
lean_dec(v___x_2447_);
lean_dec(v_val_2439_);
lean_dec(v_discr_2431_);
v___x_2468_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___closed__13);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop_spec__0(v___x_2468_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
}
}
else
{
uint8_t v___x_2471_; lean_object* v___x_2472_; lean_object* v_subst_2473_; lean_object* v___x_2474_; 
lean_dec(v___y_2437_);
v___x_2471_ = 1;
v___x_2472_ = lean_st_ref_get(v_a_2316_);
v_subst_2473_ = lean_ctor_get(v___x_2472_, 0);
lean_inc_ref(v_subst_2473_);
lean_dec(v___x_2472_);
v___x_2474_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2473_, v_discr_2431_, v___x_2471_);
lean_dec_ref(v_subst_2473_);
if (!lean_is_scalar(v___x_2474_))
{
lean_object* v_fvarId_2475_; lean_object* v___y_2476_; uint8_t v___y_2477_; 
v_fvarId_2475_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_fvarId_2475_);
lean_dec_ref_known(v___x_2474_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_resultType_2430_, v_a_2319_, v_a_2320_);
v___y_2476_ = _res.v0;
v___y_2477_ = _res.v1;
}
if (v___y_2477_ == 0)
{
size_t v_sz_2478_; size_t v___x_2479_; lean_object* v___y_2480_; uint8_t v___y_2481_; 
v_sz_2478_ = lean_array_size(v_alts_2432_);
v___x_2479_ = ((size_t)0ULL);
lean_inc(v_fvarId_2475_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(v_fvarId_2475_, v_sz_2478_, v___x_2479_, v_alts_2432_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
v___y_2480_ = _res.v0;
v___y_2481_ = _res.v1;
}
if (v___y_2481_ == 0)
{
lean_object* v___y_2482_; uint8_t v___y_2483_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_nameToImpureType(v_typeName_2429_, v_a_2319_, v_a_2320_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
if (v___y_2483_ == 0)
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2487_; 
v___x_2484_ = l_Lean_Expr_getAppFn(v___y_2482_);
lean_dec(v___y_2482_);
v___x_2485_ = l_Lean_Expr_constName_x21(v___x_2484_);
lean_dec_ref(v___x_2484_);
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 3, v___y_2480_);
lean_ctor_set(v___x_2434_, 2, v_fvarId_2475_);
lean_ctor_set(v___x_2434_, 1, v___y_2476_);
lean_ctor_set(v___x_2434_, 0, v___x_2485_);
v___x_2487_ = v___x_2434_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v___x_2485_);
lean_ctor_set(v_reuseFailAlloc_2492_, 1, v___y_2476_);
lean_ctor_set(v_reuseFailAlloc_2492_, 2, v_fvarId_2475_);
lean_ctor_set(v_reuseFailAlloc_2492_, 3, v___y_2480_);
v___x_2487_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
lean_object* v___x_2489_; 
if (v_isShared_2428_ == 0)
{
lean_ctor_set(v___x_2427_, 0, v___x_2487_);
v___x_2489_ = v___x_2427_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v___x_2487_);
v___x_2489_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
uint8_t v_tag_2490_; 
v_tag_2490_ = 0;
struct lean_results_1 _res = {v___x_2489_, v_tag_2490_};
return _res;
}
}
}
else
{
uint8_t v_tag_2493_; 
lean_dec(v___y_2480_);
lean_dec(v___y_2476_);
lean_dec(v_fvarId_2475_);
lean_del_object(v___x_2434_);
lean_del_object(v___x_2427_);
v_tag_2493_ = 1;
struct lean_results_1 _res = {v___y_2482_, v_tag_2493_};
return _res;
}
}
else
{
uint8_t v_tag_2494_; 
lean_dec(v___y_2476_);
lean_dec(v_fvarId_2475_);
lean_del_object(v___x_2434_);
lean_dec(v_typeName_2429_);
lean_del_object(v___x_2427_);
v_tag_2494_ = 1;
struct lean_results_1 _res = {v___y_2480_, v_tag_2494_};
return _res;
}
}
else
{
uint8_t v_tag_2495_; 
lean_dec(v_fvarId_2475_);
lean_del_object(v___x_2434_);
lean_dec_ref(v_alts_2432_);
lean_dec(v_typeName_2429_);
lean_del_object(v___x_2427_);
v_tag_2495_ = 1;
struct lean_results_1 _res = {v___y_2476_, v_tag_2495_};
return _res;
}
}
else
{
uint8_t v___x_2496_; 
lean_del_object(v___x_2434_);
lean_dec_ref(v_alts_2432_);
lean_dec_ref(v_resultType_2430_);
lean_dec(v_typeName_2429_);
lean_del_object(v___x_2427_);
v___x_2496_ = 1;
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_2496_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
}
}
else
{
uint8_t v_tag_2499_; 
lean_del_object(v___x_2434_);
lean_dec_ref(v_alts_2432_);
lean_dec(v_discr_2431_);
lean_dec_ref(v_resultType_2430_);
lean_dec(v_typeName_2429_);
lean_del_object(v___x_2427_);
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2437_, v_tag_2499_};
return _res;
}
}
}
}
case 5:
{
lean_object* v_fvarId_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2518_; 
v_fvarId_2502_ = lean_ctor_get(v_c_2315_, 0);
v_isSharedCheck_2518_ = !lean_is_exclusive(v_c_2315_);
if (v_isSharedCheck_2518_ == 0)
{
v___x_2504_ = v_c_2315_;
v_isShared_2505_ = v_isSharedCheck_2518_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_fvarId_2502_);
lean_dec(v_c_2315_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2518_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
uint8_t v___x_2506_; lean_object* v___x_2507_; lean_object* v_subst_2508_; lean_object* v___x_2509_; 
v___x_2506_ = 1;
v___x_2507_ = lean_st_ref_get(v_a_2316_);
v_subst_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc_ref(v_subst_2508_);
lean_dec(v___x_2507_);
v___x_2509_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2508_, v_fvarId_2502_, v___x_2506_);
lean_dec_ref(v_subst_2508_);
if (!lean_is_scalar(v___x_2509_))
{
lean_object* v_fvarId_2510_; lean_object* v___x_2512_; 
v_fvarId_2510_ = lean_ctor_get(v___x_2509_, 0);
lean_inc(v_fvarId_2510_);
lean_dec_ref_known(v___x_2509_, 1);
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 0, v_fvarId_2510_);
v___x_2512_ = v___x_2504_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v_fvarId_2510_);
v___x_2512_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
uint8_t v_tag_2513_; 
v_tag_2513_ = 0;
struct lean_results_1 _res = {v___x_2512_, v_tag_2513_};
return _res;
}
}
else
{
uint8_t v___x_2515_; 
lean_del_object(v___x_2504_);
v___x_2515_ = 1;
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_2515_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
}
}
case 6:
{
lean_object* v_type_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2530_; 
v_type_2519_ = lean_ctor_get(v_c_2315_, 0);
v_isSharedCheck_2530_ = !lean_is_exclusive(v_c_2315_);
if (v_isSharedCheck_2530_ == 0)
{
v___x_2521_ = v_c_2315_;
v_isShared_2522_ = v_isSharedCheck_2530_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_type_2519_);
lean_dec(v_c_2315_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2530_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v___y_2523_; uint8_t v___y_2524_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_2519_, v_a_2319_, v_a_2320_);
v___y_2523_ = _res.v0;
v___y_2524_ = _res.v1;
}
if (v___y_2524_ == 0)
{
lean_object* v___x_2526_; 
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 0, v___y_2523_);
v___x_2526_ = v___x_2521_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___y_2523_);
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
else
{
uint8_t v_tag_2529_; 
lean_del_object(v___x_2521_);
v_tag_2529_ = 1;
struct lean_results_1 _res = {v___y_2523_, v_tag_2529_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(lean_object* v_decl_2531_, lean_object* v_k_2532_, lean_object* v_ctorInfo_2533_, lean_object* v_fields_2534_, lean_object* v_irArgs_2535_, lean_object* v_i_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_){
_start:
{
lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2543_ = lean_array_get_size(v_irArgs_2535_);
v___x_2544_ = lean_nat_dec_lt(v_i_2536_, v___x_2543_);
if (v___x_2544_ == 0)
{
lean_dec(v_i_2536_);
lean_dec_ref(v_decl_2531_);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_k_2532_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_);
}
else
{
lean_object* v___x_2547_; 
v___x_2547_ = lean_array_fget_borrowed(v_irArgs_2535_, v_i_2536_);
if (!lean_is_scalar(v___x_2547_))
{
lean_object* v_fvarId_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v_fvarId_2552_ = lean_ctor_get(v___x_2547_, 0);
v___x_2553_ = lean_box(0);
v___x_2554_ = lean_array_get_borrowed(v___x_2553_, v_fields_2534_, v_i_2536_);
switch(lean_obj_tag(v___x_2554_))
{
case 2:
{
lean_object* v_i_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___y_2558_; uint8_t v___y_2559_; 
v_i_2555_ = lean_ctor_get(v___x_2554_, 0);
v___x_2556_ = lean_unsigned_to_nat(1u);
v___x_2557_ = lean_nat_add(v_i_2536_, v___x_2556_);
lean_dec(v_i_2536_);
lean_inc_ref(v_decl_2531_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2531_, v_k_2532_, v_ctorInfo_2533_, v_fields_2534_, v_irArgs_2535_, v___x_2557_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_);
v___y_2558_ = _res.v0;
v___y_2559_ = _res.v1;
}
if (v___y_2559_ == 0)
{
lean_object* v_fvarId_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2568_; 
v_fvarId_2560_ = lean_ctor_get(v_decl_2531_, 0);
v_isSharedCheck_2568_ = !lean_is_exclusive(v_decl_2531_);
if (v_isSharedCheck_2568_ == 0)
{
lean_object* v_unused_2569_; lean_object* v_unused_2570_; lean_object* v_unused_2571_; 
v_unused_2569_ = lean_ctor_get(v_decl_2531_, 3);
lean_dec(v_unused_2569_);
v_unused_2570_ = lean_ctor_get(v_decl_2531_, 2);
lean_dec(v_unused_2570_);
v_unused_2571_ = lean_ctor_get(v_decl_2531_, 1);
lean_dec(v_unused_2571_);
v___x_2562_ = v_decl_2531_;
v_isShared_2563_ = v_isSharedCheck_2568_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_fvarId_2560_);
lean_dec(v_decl_2531_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2568_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2565_; 
lean_inc(v_fvarId_2552_);
lean_inc(v_i_2555_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 8);
lean_ctor_set(v___x_2562_, 3, v___y_2558_);
lean_ctor_set(v___x_2562_, 2, v_fvarId_2552_);
lean_ctor_set(v___x_2562_, 1, v_i_2555_);
v___x_2565_ = v___x_2562_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v_fvarId_2560_);
lean_ctor_set(v_reuseFailAlloc_2567_, 1, v_i_2555_);
lean_ctor_set(v_reuseFailAlloc_2567_, 2, v_fvarId_2552_);
lean_ctor_set(v_reuseFailAlloc_2567_, 3, v___y_2558_);
v___x_2565_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
uint8_t v_tag_2566_; 
v_tag_2566_ = 0;
struct lean_results_1 _res = {v___x_2565_, v_tag_2566_};
return _res;
}
}
}
else
{
lean_dec_ref(v_decl_2531_);
struct lean_results_1 _res = {v___y_2558_, v___y_2559_};
return _res;
}
}
case 3:
{
lean_object* v_offset_2572_; lean_object* v_type_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___y_2576_; uint8_t v___y_2577_; 
v_offset_2572_ = lean_ctor_get(v___x_2554_, 1);
v_type_2573_ = lean_ctor_get(v___x_2554_, 2);
v___x_2574_ = lean_unsigned_to_nat(1u);
v___x_2575_ = lean_nat_add(v_i_2536_, v___x_2574_);
lean_dec(v_i_2536_);
lean_inc_ref(v_decl_2531_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2531_, v_k_2532_, v_ctorInfo_2533_, v_fields_2534_, v_irArgs_2535_, v___x_2575_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
if (v___y_2577_ == 0)
{
lean_object* v_fvarId_2578_; lean_object* v_size_2579_; lean_object* v_usize_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; uint8_t v_tag_2583_; 
v_fvarId_2578_ = lean_ctor_get(v_decl_2531_, 0);
lean_inc(v_fvarId_2578_);
lean_dec_ref(v_decl_2531_);
v_size_2579_ = lean_ctor_get(v_ctorInfo_2533_, 2);
v_usize_2580_ = lean_ctor_get(v_ctorInfo_2533_, 3);
v___x_2581_ = lean_nat_add(v_size_2579_, v_usize_2580_);
lean_inc_ref(v_type_2573_);
lean_inc(v_fvarId_2552_);
lean_inc(v_offset_2572_);
v___x_2582_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_2582_, 0, v_fvarId_2578_);
lean_ctor_set(v___x_2582_, 1, v___x_2581_);
lean_ctor_set(v___x_2582_, 2, v_offset_2572_);
lean_ctor_set(v___x_2582_, 3, v_fvarId_2552_);
lean_ctor_set(v___x_2582_, 4, v_type_2573_);
lean_ctor_set(v___x_2582_, 5, v___y_2576_);
v_tag_2583_ = 0;
struct lean_results_1 _res = {v___x_2582_, v_tag_2583_};
return _res;
}
else
{
lean_dec_ref(v_decl_2531_);
struct lean_results_1 _res = {v___y_2576_, v___y_2577_};
return _res;
}
}
default: 
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2584_ = lean_unsigned_to_nat(1u);
v___x_2585_ = lean_nat_add(v_i_2536_, v___x_2584_);
lean_dec(v_i_2536_);
v_i_2536_ = v___x_2585_;
goto _start;
}
}
}
else
{
lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2548_ = lean_unsigned_to_nat(1u);
v___x_2549_ = lean_nat_add(v_i_2536_, v___x_2548_);
lean_dec(v_i_2536_);
v_i_2536_ = v___x_2549_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(lean_object* v_decl_2588_, lean_object* v_k_2589_, lean_object* v_ctorInfo_2590_, lean_object* v_fields_2591_, lean_object* v_irArgs_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_){
_start:
{
lean_object* v___x_2599_; 
v___x_2599_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2588_, v_k_2589_, v_ctorInfo_2590_, v_fields_2591_, v_irArgs_2592_, v___x_2599_, v_a_2593_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields___boxed(lean_object* v_decl_2602_, lean_object* v_k_2603_, lean_object* v_ctorInfo_2604_, lean_object* v_fields_2605_, lean_object* v_irArgs_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_){
_start:
{
lean_object* v_res_2613_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields(v_decl_2602_, v_k_2603_, v_ctorInfo_2604_, v_fields_2605_, v_irArgs_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_);
v_res_2613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2613_, 0, _res.v0);
}
lean_dec(v_a_2611_);
lean_dec_ref(v_a_2610_);
lean_dec(v_a_2609_);
lean_dec_ref(v_a_2608_);
lean_dec(v_a_2607_);
lean_dec_ref(v_irArgs_2606_);
lean_dec_ref(v_fields_2605_);
lean_dec_ref(v_ctorInfo_2604_);
return v_res_2613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap___boxed(lean_object* v_decl_2614_, lean_object* v_k_2615_, lean_object* v_name_2616_, lean_object* v_args_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_){
_start:
{
lean_object* v_res_2624_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkPap(v_decl_2614_, v_k_2615_, v_name_2616_, v_args_2617_, v_a_2618_, v_a_2619_, v_a_2620_, v_a_2621_, v_a_2622_);
v_res_2624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2624_, 0, _res.v0);
}
lean_dec(v_a_2622_);
lean_dec_ref(v_a_2621_);
lean_dec(v_a_2620_);
lean_dec_ref(v_a_2619_);
lean_dec(v_a_2618_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap___boxed(lean_object* v_decl_2625_, lean_object* v_k_2626_, lean_object* v_name_2627_, lean_object* v_args_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_){
_start:
{
lean_object* v_res_2635_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkFap(v_decl_2625_, v_k_2626_, v_name_2627_, v_args_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_);
v_res_2635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2635_, 0, _res.v0);
}
lean_dec(v_a_2633_);
lean_dec_ref(v_a_2632_);
lean_dec(v_a_2631_);
lean_dec_ref(v_a_2630_);
lean_dec(v_a_2629_);
return v_res_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased___boxed(lean_object* v_k_2636_, lean_object* v_fvarId_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_res_2644_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueErased(v_k_2636_, v_fvarId_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec(v_a_2640_);
lean_dec_ref(v_a_2639_);
lean_dec(v_a_2638_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication___boxed(lean_object* v_decl_2645_, lean_object* v_k_2646_, lean_object* v_name_2647_, lean_object* v_numParams_2648_, lean_object* v_args_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_){
_start:
{
lean_object* v_res_2656_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkApplication(v_decl_2645_, v_k_2646_, v_name_2647_, v_numParams_2648_, v_args_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_);
v_res_2656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2656_, 0, _res.v0);
}
lean_dec(v_a_2654_);
lean_dec_ref(v_a_2653_);
lean_dec(v_a_2652_);
lean_dec_ref(v_a_2651_);
lean_dec(v_a_2650_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8___boxed(lean_object* v_fvarId_2657_, lean_object* v_sz_2658_, lean_object* v_i_2659_, lean_object* v_bs_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_){
_start:
{
size_t v_sz_boxed_2667_; size_t v_i_boxed_2668_; lean_object* v_res_2669_; 
v_sz_boxed_2667_ = lean_unbox_usize(v_sz_2658_);
lean_dec(v_sz_2658_);
v_i_boxed_2668_ = lean_unbox_usize(v_i_2659_);
lean_dec(v_i_2659_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__8(v_fvarId_2657_, v_sz_boxed_2667_, v_i_boxed_2668_, v_bs_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
v_res_2669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2669_, 0, _res.v0);
}
lean_dec(v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec(v___y_2663_);
lean_dec_ref(v___y_2662_);
lean_dec(v___y_2661_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet___boxed(lean_object* v_k_2670_, lean_object* v_decl_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_){
_start:
{
lean_object* v_res_2678_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_continueLet(v_k_2670_, v_decl_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_);
v_res_2678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2678_, 0, _res.v0);
}
lean_dec(v_a_2676_);
lean_dec_ref(v_a_2675_);
lean_dec(v_a_2674_);
lean_dec_ref(v_a_2673_);
lean_dec(v_a_2672_);
return v_res_2678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure___boxed(lean_object* v_discr_2679_, lean_object* v_alt_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_){
_start:
{
lean_object* v_res_2687_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure(v_discr_2679_, v_alt_2680_, v_a_2681_, v_a_2682_, v_a_2683_, v_a_2684_, v_a_2685_);
v_res_2687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2687_, 0, _res.v0);
}
lean_dec(v_a_2685_);
lean_dec_ref(v_a_2684_);
lean_dec(v_a_2683_);
lean_dec_ref(v_a_2682_);
lean_dec(v_a_2681_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop___boxed(lean_object* v_decl_2688_, lean_object* v_k_2689_, lean_object* v_ctorInfo_2690_, lean_object* v_fields_2691_, lean_object* v_irArgs_2692_, lean_object* v_i_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_lowerNonObjectFields_loop(v_decl_2688_, v_k_2689_, v_ctorInfo_2690_, v_fields_2691_, v_irArgs_2692_, v_i_2693_, v_a_2694_, v_a_2695_, v_a_2696_, v_a_2697_, v_a_2698_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_a_2694_);
lean_dec_ref(v_irArgs_2692_);
lean_dec_ref(v_fields_2691_);
lean_dec_ref(v_ctorInfo_2690_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication___boxed(lean_object* v_decl_2701_, lean_object* v_k_2702_, lean_object* v_name_2703_, lean_object* v_numParams_2704_, lean_object* v_args_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v_res_2712_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_mkOverApplication(v_decl_2701_, v_k_2702_, v_name_2703_, v_numParams_2704_, v_args_2705_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_);
v_res_2712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2712_, 0, _res.v0);
}
lean_dec(v_a_2710_);
lean_dec_ref(v_a_2709_);
lean_dec(v_a_2708_);
lean_dec_ref(v_a_2707_);
lean_dec(v_a_2706_);
lean_dec_ref(v_args_2705_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop___boxed(lean_object* v_discr_2713_, lean_object* v_k_2714_, lean_object* v_ctorInfo_2715_, lean_object* v_spills_2716_, lean_object* v_params_2717_, lean_object* v_fields_2718_, lean_object* v_i_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_){
_start:
{
lean_object* v_res_2726_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Alt_toImpure_loop(v_discr_2713_, v_k_2714_, v_ctorInfo_2715_, v_spills_2716_, v_params_2717_, v_fields_2718_, v_i_2719_, v_a_2720_, v_a_2721_, v_a_2722_, v_a_2723_, v_a_2724_);
v_res_2726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2726_, 0, _res.v0);
}
lean_dec(v_a_2724_);
lean_dec_ref(v_a_2723_);
lean_dec(v_a_2722_);
lean_dec_ref(v_a_2721_);
lean_dec(v_a_2720_);
lean_dec_ref(v_fields_2718_);
lean_dec_ref(v_params_2717_);
lean_dec_ref(v_spills_2716_);
lean_dec_ref(v_ctorInfo_2715_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure___boxed(lean_object* v_c_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_){
_start:
{
lean_object* v_res_2734_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_c_2727_, v_a_2728_, v_a_2729_, v_a_2730_, v_a_2731_, v_a_2732_);
v_res_2734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2734_, 0, _res.v0);
}
lean_dec(v_a_2732_);
lean_dec_ref(v_a_2731_);
lean_dec(v_a_2730_);
lean_dec_ref(v_a_2729_);
lean_dec(v_a_2728_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet___boxed(lean_object* v_decl_2735_, lean_object* v_k_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v_res_2743_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet(v_decl_2735_, v_k_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
v_res_2743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2743_, 0, _res.v0);
}
lean_dec(v_a_2741_);
lean_dec_ref(v_a_2740_);
lean_dec(v_a_2739_);
lean_dec_ref(v_a_2738_);
lean_dec(v_a_2737_);
return v_res_2743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13(lean_object* v_00_u03b1_2744_, lean_object* v_msg_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v_msg_2745_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___boxed(lean_object* v_00_u03b1_2754_, lean_object* v_msg_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
lean_object* v_res_2762_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13(v_00_u03b1_2754_, v_msg_2755_, v___y_2756_, v___y_2757_, v___y_2758_, v___y_2759_, v___y_2760_);
v_res_2762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2762_, 0, _res.v0);
}
lean_dec(v___y_2760_);
lean_dec_ref(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec_ref(v___y_2757_);
lean_dec(v___y_2756_);
return v_res_2762_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2(size_t v_sz_2763_, size_t v_i_2764_, lean_object* v_bs_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_2763_, v_i_2764_, v_bs_2765_, v___y_2766_, v___y_2768_, v___y_2769_, v___y_2770_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___boxed(lean_object* v_sz_2774_, lean_object* v_i_2775_, lean_object* v_bs_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
size_t v_sz_boxed_2783_; size_t v_i_boxed_2784_; lean_object* v_res_2785_; 
v_sz_boxed_2783_ = lean_unbox_usize(v_sz_2774_);
lean_dec(v_sz_2774_);
v_i_boxed_2784_ = lean_unbox_usize(v_i_2775_);
lean_dec(v_i_2775_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2(v_sz_boxed_2783_, v_i_boxed_2784_, v_bs_2776_, v___y_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_);
v_res_2785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2785_, 0, _res.v0);
}
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
lean_dec(v___y_2779_);
lean_dec_ref(v___y_2778_);
lean_dec(v___y_2777_);
return v_res_2785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6(lean_object* v_as_2786_, size_t v_i_2787_, size_t v_stop_2788_, lean_object* v_b_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___redArg(v_as_2786_, v_i_2787_, v_stop_2788_, v_b_2789_, v___y_2790_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6___boxed(lean_object* v_as_2798_, lean_object* v_i_2799_, lean_object* v_stop_2800_, lean_object* v_b_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_){
_start:
{
size_t v_i_boxed_2808_; size_t v_stop_boxed_2809_; lean_object* v_res_2810_; 
v_i_boxed_2808_ = lean_unbox_usize(v_i_2799_);
lean_dec(v_i_2799_);
v_stop_boxed_2809_ = lean_unbox_usize(v_stop_2800_);
lean_dec(v_stop_2800_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__6(v_as_2798_, v_i_boxed_2808_, v_stop_boxed_2809_, v_b_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_);
v_res_2810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2810_, 0, _res.v0);
}
lean_dec(v___y_2806_);
lean_dec_ref(v___y_2805_);
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec_ref(v_as_2798_);
return v_res_2810_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7(lean_object* v_upperBound_2811_, lean_object* v_params_2812_, lean_object* v___x_2813_, lean_object* v_discr_2814_, lean_object* v_inst_2815_, lean_object* v_R_2816_, lean_object* v_a_2817_, lean_object* v_b_2818_, lean_object* v_c_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___redArg(v_upperBound_2811_, v_params_2812_, v___x_2813_, v_discr_2814_, v_a_2817_, v_b_2818_, v___y_2820_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7___boxed(lean_object* v_upperBound_2828_, lean_object* v_params_2829_, lean_object* v___x_2830_, lean_object* v_discr_2831_, lean_object* v_inst_2832_, lean_object* v_R_2833_, lean_object* v_a_2834_, lean_object* v_b_2835_, lean_object* v_c_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_){
_start:
{
lean_object* v_res_2843_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__7(v_upperBound_2828_, v_params_2829_, v___x_2830_, v_discr_2831_, v_inst_2832_, v_R_2833_, v_a_2834_, v_b_2835_, v_c_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_);
v_res_2843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2843_, 0, _res.v0);
}
lean_dec(v___y_2841_);
lean_dec_ref(v___y_2840_);
lean_dec(v___y_2839_);
lean_dec_ref(v___y_2838_);
lean_dec(v___y_2837_);
lean_dec(v___x_2830_);
lean_dec_ref(v_params_2829_);
lean_dec(v_upperBound_2828_);
return v_res_2843_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12(size_t v_sz_2844_, size_t v_i_2845_, lean_object* v_bs_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___redArg(v_sz_2844_, v_i_2845_, v_bs_2846_, v___y_2847_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12___boxed(lean_object* v_sz_2855_, lean_object* v_i_2856_, lean_object* v_bs_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
size_t v_sz_boxed_2864_; size_t v_i_boxed_2865_; lean_object* v_res_2866_; 
v_sz_boxed_2864_ = lean_unbox_usize(v_sz_2855_);
lean_dec(v_sz_2855_);
v_i_boxed_2865_ = lean_unbox_usize(v_i_2856_);
lean_dec(v_i_2856_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__12(v_sz_boxed_2864_, v_i_boxed_2865_, v_bs_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_);
v_res_2866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2866_, 0, _res.v0);
}
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
return v_res_2866_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14(lean_object* v_upperBound_2867_, lean_object* v_fieldInfo_2868_, lean_object* v___x_2869_, lean_object* v_inst_2870_, lean_object* v_R_2871_, lean_object* v_a_2872_, lean_object* v_b_2873_, lean_object* v_c_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___redArg(v_upperBound_2867_, v_fieldInfo_2868_, v___x_2869_, v_a_2872_, v_b_2873_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14___boxed(lean_object* v_upperBound_2883_, lean_object* v_fieldInfo_2884_, lean_object* v___x_2885_, lean_object* v_inst_2886_, lean_object* v_R_2887_, lean_object* v_a_2888_, lean_object* v_b_2889_, lean_object* v_c_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
lean_object* v_res_2897_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__14(v_upperBound_2883_, v_fieldInfo_2884_, v___x_2885_, v_inst_2886_, v_R_2887_, v_a_2888_, v_b_2889_, v_c_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_);
v_res_2897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2897_, 0, _res.v0);
}
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
lean_dec(v___y_2893_);
lean_dec_ref(v___y_2892_);
lean_dec(v___y_2891_);
lean_dec_ref(v___x_2885_);
lean_dec_ref(v_fieldInfo_2884_);
lean_dec(v_upperBound_2883_);
return v_res_2897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___lam__0(lean_object* v_addEntryFn_2898_, lean_object* v___x_2899_, lean_object* v_s_2900_){
_start:
{
lean_object* v_importedEntries_2901_; lean_object* v_state_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_2910_; 
v_importedEntries_2901_ = lean_ctor_get(v_s_2900_, 0);
v_state_2902_ = lean_ctor_get(v_s_2900_, 1);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_s_2900_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2904_ = v_s_2900_;
v_isShared_2905_ = v_isSharedCheck_2910_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_state_2902_);
lean_inc(v_importedEntries_2901_);
lean_dec(v_s_2900_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_2910_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
lean_object* v_state_2906_; lean_object* v___x_2908_; 
v_state_2906_ = lean_apply_2(v_addEntryFn_2898_, v_state_2902_, v___x_2899_);
if (v_isShared_2905_ == 0)
{
lean_ctor_set(v___x_2904_, 1, v_state_2906_);
v___x_2908_ = v___x_2904_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_importedEntries_2901_);
lean_ctor_set(v_reuseFailAlloc_2909_, 1, v_state_2906_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0(void){
_start:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; 
v___x_2911_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg___closed__0);
v___x_2912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2911_);
return v___x_2912_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__0);
v___x_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2913_);
lean_ctor_set(v___x_2914_, 1, v___x_2913_);
return v___x_2914_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3(void){
_start:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2916_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__2));
v___x_2917_ = l_Lean_stringToMessageData(v___x_2916_);
return v___x_2917_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5(void){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; 
v___x_2919_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__4));
v___x_2920_ = l_Lean_stringToMessageData(v___x_2919_);
return v___x_2920_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7(void){
_start:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; 
v___x_2922_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__6));
v___x_2923_ = l_Lean_stringToMessageData(v___x_2922_);
return v___x_2923_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9(void){
_start:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2925_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__8));
v___x_2926_ = l_Lean_stringToMessageData(v___x_2925_);
return v___x_2926_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(lean_object* v_decl_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_){
_start:
{
lean_object* v_toSignature_2934_; lean_object* v_value_2935_; uint8_t v_recursive_2936_; lean_object* v_inlineAttr_x3f_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_3099_; 
v_toSignature_2934_ = lean_ctor_get(v_decl_2927_, 0);
v_value_2935_ = lean_ctor_get(v_decl_2927_, 1);
v_recursive_2936_ = lean_ctor_get_uint8(v_decl_2927_, sizeof(void*)*3);
v_inlineAttr_x3f_2937_ = lean_ctor_get(v_decl_2927_, 2);
v_isSharedCheck_3099_ = !lean_is_exclusive(v_decl_2927_);
if (v_isSharedCheck_3099_ == 0)
{
v___x_2939_ = v_decl_2927_;
v_isShared_2940_ = v_isSharedCheck_3099_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_inlineAttr_x3f_2937_);
lean_inc(v_value_2935_);
lean_inc(v_toSignature_2934_);
lean_dec(v_decl_2927_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_3099_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v_name_2941_; lean_object* v_levelParams_2942_; lean_object* v_type_2943_; lean_object* v_params_2944_; uint8_t v_safe_2945_; lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_3098_; 
v_name_2941_ = lean_ctor_get(v_toSignature_2934_, 0);
v_levelParams_2942_ = lean_ctor_get(v_toSignature_2934_, 1);
v_type_2943_ = lean_ctor_get(v_toSignature_2934_, 2);
v_params_2944_ = lean_ctor_get(v_toSignature_2934_, 3);
v_safe_2945_ = lean_ctor_get_uint8(v_toSignature_2934_, sizeof(void*)*4);
v_isSharedCheck_3098_ = !lean_is_exclusive(v_toSignature_2934_);
if (v_isSharedCheck_3098_ == 0)
{
v___x_2947_ = v_toSignature_2934_;
v_isShared_2948_ = v_isSharedCheck_3098_;
goto v_resetjp_2946_;
}
else
{
lean_inc(v_params_2944_);
lean_inc(v_type_2943_);
lean_inc(v_levelParams_2942_);
lean_inc(v_name_2941_);
lean_dec(v_toSignature_2934_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_3098_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
size_t v_sz_2949_; size_t v___x_2950_; lean_object* v___y_2951_; uint8_t v___y_2952_; 
v_sz_2949_ = lean_array_size(v_params_2944_);
v___x_2950_ = ((size_t)0ULL);
lean_inc_ref(v_params_2944_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure_spec__2___redArg(v_sz_2949_, v___x_2950_, v_params_2944_, v_a_2928_, v_a_2930_, v_a_2931_, v_a_2932_);
v___y_2951_ = _res.v0;
v___y_2952_ = _res.v1;
}
if (v___y_2952_ == 0)
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___y_2955_; uint8_t v___y_2956_; 
v___x_2953_ = lean_array_get_size(v_params_2944_);
lean_dec_ref(v_params_2944_);
v___x_2954_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_resultTypeForArity(v_type_2943_, v___x_2953_);
lean_dec_ref(v_type_2943_);
lean_inc_ref(v___x_2954_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v___x_2954_, v_a_2931_, v_a_2932_);
v___y_2955_ = _res.v0;
v___y_2956_ = _res.v1;
}
if (v___y_2956_ == 0)
{
lean_object* v___x_2957_; lean_object* v_env_2958_; lean_object* v___x_2960_; uint8_t v_isShared_2961_; uint8_t v_isSharedCheck_3086_; 
v___x_2957_ = lean_st_ref_get(v_a_2932_);
v_env_2958_ = lean_ctor_get(v___x_2957_, 0);
v_isSharedCheck_3086_ = !lean_is_exclusive(v___x_2957_);
if (v_isSharedCheck_3086_ == 0)
{
lean_object* v_unused_3087_; lean_object* v_unused_3088_; lean_object* v_unused_3089_; lean_object* v_unused_3090_; lean_object* v_unused_3091_; lean_object* v_unused_3092_; lean_object* v_unused_3093_; lean_object* v_unused_3094_; lean_object* v_unused_3095_; 
v_unused_3087_ = lean_ctor_get(v___x_2957_, 9);
lean_dec(v_unused_3087_);
v_unused_3088_ = lean_ctor_get(v___x_2957_, 8);
lean_dec(v_unused_3088_);
v_unused_3089_ = lean_ctor_get(v___x_2957_, 7);
lean_dec(v_unused_3089_);
v_unused_3090_ = lean_ctor_get(v___x_2957_, 6);
lean_dec(v_unused_3090_);
v_unused_3091_ = lean_ctor_get(v___x_2957_, 5);
lean_dec(v_unused_3091_);
v_unused_3092_ = lean_ctor_get(v___x_2957_, 4);
lean_dec(v_unused_3092_);
v_unused_3093_ = lean_ctor_get(v___x_2957_, 3);
lean_dec(v_unused_3093_);
v_unused_3094_ = lean_ctor_get(v___x_2957_, 2);
lean_dec(v_unused_3094_);
v_unused_3095_ = lean_ctor_get(v___x_2957_, 1);
lean_dec(v_unused_3095_);
v___x_2960_ = v___x_2957_;
v_isShared_2961_ = v_isSharedCheck_3086_;
goto v_resetjp_2959_;
}
else
{
lean_inc(v_env_2958_);
lean_dec(v___x_2957_);
v___x_2960_ = lean_box(0);
v_isShared_2961_ = v_isSharedCheck_3086_;
goto v_resetjp_2959_;
}
v_resetjp_2959_:
{
lean_object* v___x_2962_; uint8_t v___x_2963_; 
v___x_2962_ = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr;
lean_inc(v_name_2941_);
v___x_2963_ = l_Lean_TagAttribute_hasTag(v___x_2962_, v_env_2958_, v_name_2941_);
lean_dec_ref(v_env_2958_);
if (lean_ptr_tag(v_value_2935_) == 0)
{
lean_object* v_code_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_3056_; 
v_code_2964_ = lean_ctor_get(v_value_2935_, 0);
v_isSharedCheck_3056_ = !lean_is_exclusive(v_value_2935_);
if (v_isSharedCheck_3056_ == 0)
{
v___x_2966_ = v_value_2935_;
v_isShared_2967_ = v_isSharedCheck_3056_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_code_2964_);
lean_dec(v_value_2935_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_3056_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2988_; lean_object* v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v_nextMacroScope_2993_; lean_object* v_ngen_2994_; lean_object* v_auxDeclNGen_2995_; lean_object* v_traceState_2996_; lean_object* v_recordedDeps_2997_; lean_object* v_messages_2998_; lean_object* v_infoState_2999_; lean_object* v_snapshotTasks_3000_; lean_object* v___y_3001_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; 
if (v___x_2963_ == 0)
{
v___y_3008_ = v_a_2928_;
v___y_3009_ = v_a_2929_;
v___y_3010_ = v_a_2930_;
v___y_3011_ = v_a_2931_;
v___y_3012_ = v_a_2932_;
goto v___jp_3007_;
}
else
{
lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___y_3053_; uint8_t v___y_3054_; uint8_t v_tag_3055_; 
lean_del_object(v___x_2966_);
lean_dec_ref(v_code_2964_);
lean_del_object(v___x_2960_);
lean_dec(v___y_2955_);
lean_dec_ref(v___x_2954_);
lean_dec(v___y_2951_);
lean_del_object(v___x_2947_);
lean_dec(v_levelParams_2942_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
v___x_3048_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__3);
v___x_3049_ = l_Lean_MessageData_ofName(v_name_2941_);
v___x_3050_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3050_, 0, v___x_3048_);
lean_ctor_set(v___x_3050_, 1, v___x_3049_);
v___x_3051_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__5);
v___x_3052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3052_, 0, v___x_3050_);
lean_ctor_set(v___x_3052_, 1, v___x_3051_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_3052_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_);
v___y_3053_ = _res.v0;
v___y_3054_ = _res.v1;
}
v_tag_3055_ = 1;
struct lean_results_1 _res = {v___y_3053_, v_tag_3055_};
return _res;
}
v___jp_2968_:
{
lean_object* v___y_2974_; uint8_t v___y_2975_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Code_toImpure(v_code_2964_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_);
v___y_2974_ = _res.v0;
v___y_2975_ = _res.v1;
}
if (v___y_2975_ == 0)
{
lean_object* v___x_2977_; 
if (v_isShared_2948_ == 0)
{
lean_ctor_set(v___x_2947_, 3, v___y_2951_);
lean_ctor_set(v___x_2947_, 2, v___y_2955_);
v___x_2977_ = v___x_2947_;
goto v_reusejp_2976_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v_name_2941_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v_levelParams_2942_);
lean_ctor_set(v_reuseFailAlloc_2985_, 2, v___y_2955_);
lean_ctor_set(v_reuseFailAlloc_2985_, 3, v___y_2951_);
lean_ctor_set_uint8(v_reuseFailAlloc_2985_, sizeof(void*)*4, v_safe_2945_);
v___x_2977_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2976_;
}
v_reusejp_2976_:
{
lean_object* v___x_2979_; 
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 0, v___y_2974_);
v___x_2979_ = v___x_2966_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___y_2974_);
v___x_2979_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
lean_object* v___x_2981_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set(v___x_2939_, 1, v___x_2979_);
lean_ctor_set(v___x_2939_, 0, v___x_2977_);
v___x_2981_ = v___x_2939_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v___x_2977_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v___x_2979_);
lean_ctor_set(v_reuseFailAlloc_2983_, 2, v_inlineAttr_x3f_2937_);
lean_ctor_set_uint8(v_reuseFailAlloc_2983_, sizeof(void*)*3, v_recursive_2936_);
v___x_2981_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
uint8_t v_tag_2982_; 
v_tag_2982_ = 0;
struct lean_results_1 _res = {v___x_2981_, v_tag_2982_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2986_; 
lean_del_object(v___x_2966_);
lean_dec(v___y_2955_);
lean_dec(v___y_2951_);
lean_del_object(v___x_2947_);
lean_dec(v_levelParams_2942_);
lean_dec(v_name_2941_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
v_tag_2986_ = 1;
struct lean_results_1 _res = {v___y_2974_, v_tag_2986_};
return _res;
}
}
v___jp_2987_:
{
lean_object* v___x_3002_; lean_object* v___x_3004_; 
v___x_3002_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__1);
if (v_isShared_2961_ == 0)
{
lean_ctor_set(v___x_2960_, 9, v_snapshotTasks_3000_);
lean_ctor_set(v___x_2960_, 8, v_infoState_2999_);
lean_ctor_set(v___x_2960_, 7, v_messages_2998_);
lean_ctor_set(v___x_2960_, 6, v_recordedDeps_2997_);
lean_ctor_set(v___x_2960_, 5, v___x_3002_);
lean_ctor_set(v___x_2960_, 4, v_traceState_2996_);
lean_ctor_set(v___x_2960_, 3, v_auxDeclNGen_2995_);
lean_ctor_set(v___x_2960_, 2, v_ngen_2994_);
lean_ctor_set(v___x_2960_, 1, v_nextMacroScope_2993_);
lean_ctor_set(v___x_2960_, 0, v___y_3001_);
v___x_3004_ = v___x_2960_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v___y_3001_);
lean_ctor_set(v_reuseFailAlloc_3006_, 1, v_nextMacroScope_2993_);
lean_ctor_set(v_reuseFailAlloc_3006_, 2, v_ngen_2994_);
lean_ctor_set(v_reuseFailAlloc_3006_, 3, v_auxDeclNGen_2995_);
lean_ctor_set(v_reuseFailAlloc_3006_, 4, v_traceState_2996_);
lean_ctor_set(v_reuseFailAlloc_3006_, 5, v___x_3002_);
lean_ctor_set(v_reuseFailAlloc_3006_, 6, v_recordedDeps_2997_);
lean_ctor_set(v_reuseFailAlloc_3006_, 7, v_messages_2998_);
lean_ctor_set(v_reuseFailAlloc_3006_, 8, v_infoState_2999_);
lean_ctor_set(v_reuseFailAlloc_3006_, 9, v_snapshotTasks_3000_);
v___x_3004_ = v_reuseFailAlloc_3006_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
lean_object* v___x_3005_; 
v___x_3005_ = lean_st_ref_put(v___y_2988_, v___x_3004_);
v___y_2969_ = v___y_2990_;
v___y_2970_ = v___y_2992_;
v___y_2971_ = v___y_2989_;
v___y_2972_ = v___y_2991_;
v___y_2973_ = v___y_2988_;
goto v___jp_2968_;
}
}
v___jp_3007_:
{
lean_object* v___y_3013_; uint8_t v___y_3014_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v___y_3009_);
v___y_3013_ = _res.v0;
v___y_3014_ = _res.v1;
}
if (v___y_3014_ == 0)
{
lean_object* v___x_3015_; lean_object* v_env_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; uint8_t v___x_3019_; 
v___x_3015_ = lean_st_ref_get(v___y_3012_);
v_env_3016_ = lean_ctor_get(v___x_3015_, 0);
lean_inc_ref(v_env_3016_);
lean_dec(v___x_3015_);
v___x_3017_ = lean_array_get_size(v___y_2951_);
v___x_3018_ = lean_unsigned_to_nat(0u);
v___x_3019_ = lean_nat_dec_eq(v___x_3017_, v___x_3018_);
if (v___x_3019_ == 0)
{
uint8_t v_unboxResults_3020_; 
v_unboxResults_3020_ = lean_ctor_get_uint8(v___y_3013_, sizeof(void*)*4 + 3);
lean_dec(v___y_3013_);
if (v_unboxResults_3020_ == 0)
{
lean_dec_ref(v_env_3016_);
lean_del_object(v___x_2960_);
lean_dec_ref(v___x_2954_);
v___y_2969_ = v___y_3008_;
v___y_2970_ = v___y_3009_;
v___y_2971_ = v___y_3010_;
v___y_2972_ = v___y_3011_;
v___y_2973_ = v___y_3012_;
goto v___jp_2968_;
}
else
{
uint8_t v___x_3021_; 
lean_inc(v_name_2941_);
v___x_3021_ = l_Lean_isExport(v_env_3016_, v_name_2941_);
lean_dec_ref(v_env_3016_);
if (v___x_3021_ == 0)
{
lean_object* v___y_3022_; uint8_t v___y_3023_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_getResultLayoutForType_x3f(v___x_2954_, v___y_3011_, v___y_3012_);
v___y_3022_ = _res.v0;
v___y_3023_ = _res.v1;
}
lean_dec_ref(v___x_2954_);
if (v___y_3023_ == 0)
{
if (lean_obj_tag(v___y_3022_) == 1)
{
lean_object* v_val_3024_; lean_object* v___x_3025_; lean_object* v_env_3026_; lean_object* v_nextMacroScope_3027_; lean_object* v_ngen_3028_; lean_object* v_auxDeclNGen_3029_; lean_object* v_traceState_3030_; lean_object* v_recordedDeps_3031_; lean_object* v_messages_3032_; lean_object* v_infoState_3033_; lean_object* v_snapshotTasks_3034_; lean_object* v___x_3035_; lean_object* v_toEnvExtension_3036_; lean_object* v_addEntryFn_3037_; lean_object* v_asyncMode_3038_; uint8_t v_logWrites_3039_; lean_object* v___x_3040_; lean_object* v___f_3041_; lean_object* v___x_3042_; 
v_val_3024_ = lean_ctor_get(v___y_3022_, 0);
lean_inc(v_val_3024_);
lean_dec_ref_known(v___y_3022_, 1);
v___x_3025_ = lean_st_ref_take(v___y_3012_);
v_env_3026_ = lean_ctor_get(v___x_3025_, 0);
lean_inc_ref(v_env_3026_);
v_nextMacroScope_3027_ = lean_ctor_get(v___x_3025_, 1);
lean_inc(v_nextMacroScope_3027_);
v_ngen_3028_ = lean_ctor_get(v___x_3025_, 2);
lean_inc_ref(v_ngen_3028_);
v_auxDeclNGen_3029_ = lean_ctor_get(v___x_3025_, 3);
lean_inc_ref(v_auxDeclNGen_3029_);
v_traceState_3030_ = lean_ctor_get(v___x_3025_, 4);
lean_inc_ref(v_traceState_3030_);
v_recordedDeps_3031_ = lean_ctor_get(v___x_3025_, 6);
lean_inc_ref(v_recordedDeps_3031_);
v_messages_3032_ = lean_ctor_get(v___x_3025_, 7);
lean_inc_ref(v_messages_3032_);
v_infoState_3033_ = lean_ctor_get(v___x_3025_, 8);
lean_inc_ref(v_infoState_3033_);
v_snapshotTasks_3034_ = lean_ctor_get(v___x_3025_, 9);
lean_inc_ref(v_snapshotTasks_3034_);
lean_dec(v___x_3025_);
v___x_3035_ = l_Lean_Compiler_LCNF_resultLayoutExt;
v_toEnvExtension_3036_ = lean_ctor_get(v___x_3035_, 0);
v_addEntryFn_3037_ = lean_ctor_get(v___x_3035_, 3);
v_asyncMode_3038_ = lean_ctor_get(v_toEnvExtension_3036_, 2);
v_logWrites_3039_ = lean_ctor_get_uint8(v_toEnvExtension_3036_, sizeof(void*)*6);
lean_inc(v_name_2941_);
v___x_3040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3040_, 0, v_name_2941_);
lean_ctor_set(v___x_3040_, 1, v_val_3024_);
lean_inc(v_addEntryFn_3037_);
v___f_3041_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___lam__0), 3, 2);
lean_closure_set(v___f_3041_, 0, v_addEntryFn_3037_);
lean_closure_set(v___f_3041_, 1, v___x_3040_);
v___x_3042_ = lean_box(0);
if (v_logWrites_3039_ == 0)
{
lean_object* v___x_3043_; 
lean_inc_ref(v_toEnvExtension_3036_);
v___x_3043_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3036_, v_env_3026_, v___f_3041_, v_asyncMode_3038_, v___x_3042_, v_unboxResults_3020_);
v___y_2988_ = v___y_3012_;
v___y_2989_ = v___y_3010_;
v___y_2990_ = v___y_3008_;
v___y_2991_ = v___y_3011_;
v___y_2992_ = v___y_3009_;
v_nextMacroScope_2993_ = v_nextMacroScope_3027_;
v_ngen_2994_ = v_ngen_3028_;
v_auxDeclNGen_2995_ = v_auxDeclNGen_3029_;
v_traceState_2996_ = v_traceState_3030_;
v_recordedDeps_2997_ = v_recordedDeps_3031_;
v_messages_2998_ = v_messages_3032_;
v_infoState_2999_ = v_infoState_3033_;
v_snapshotTasks_3000_ = v_snapshotTasks_3034_;
v___y_3001_ = v___x_3043_;
goto v___jp_2987_;
}
else
{
lean_object* v___x_3044_; lean_object* v___x_3045_; 
lean_inc_ref_n(v_toEnvExtension_3036_, 2);
v___x_3044_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3036_, v_env_3026_);
lean_dec_ref(v_env_3026_);
v___x_3045_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3036_, v___x_3044_, v___f_3041_, v_asyncMode_3038_, v___x_3042_, v_unboxResults_3020_);
v___y_2988_ = v___y_3012_;
v___y_2989_ = v___y_3010_;
v___y_2990_ = v___y_3008_;
v___y_2991_ = v___y_3011_;
v___y_2992_ = v___y_3009_;
v_nextMacroScope_2993_ = v_nextMacroScope_3027_;
v_ngen_2994_ = v_ngen_3028_;
v_auxDeclNGen_2995_ = v_auxDeclNGen_3029_;
v_traceState_2996_ = v_traceState_3030_;
v_recordedDeps_2997_ = v_recordedDeps_3031_;
v_messages_2998_ = v_messages_3032_;
v_infoState_2999_ = v_infoState_3033_;
v_snapshotTasks_3000_ = v_snapshotTasks_3034_;
v___y_3001_ = v___x_3045_;
goto v___jp_2987_;
}
}
else
{
lean_dec(v___y_3022_);
lean_del_object(v___x_2960_);
v___y_2969_ = v___y_3008_;
v___y_2970_ = v___y_3009_;
v___y_2971_ = v___y_3010_;
v___y_2972_ = v___y_3011_;
v___y_2973_ = v___y_3012_;
goto v___jp_2968_;
}
}
else
{
uint8_t v_tag_3046_; 
lean_del_object(v___x_2966_);
lean_dec_ref(v_code_2964_);
lean_del_object(v___x_2960_);
lean_dec(v___y_2955_);
lean_dec(v___y_2951_);
lean_del_object(v___x_2947_);
lean_dec(v_levelParams_2942_);
lean_dec(v_name_2941_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
v_tag_3046_ = 1;
struct lean_results_1 _res = {v___y_3022_, v_tag_3046_};
return _res;
}
}
else
{
lean_del_object(v___x_2960_);
lean_dec_ref(v___x_2954_);
v___y_2969_ = v___y_3008_;
v___y_2970_ = v___y_3009_;
v___y_2971_ = v___y_3010_;
v___y_2972_ = v___y_3011_;
v___y_2973_ = v___y_3012_;
goto v___jp_2968_;
}
}
}
else
{
lean_dec_ref(v_env_3016_);
lean_dec(v___y_3013_);
lean_del_object(v___x_2960_);
lean_dec_ref(v___x_2954_);
v___y_2969_ = v___y_3008_;
v___y_2970_ = v___y_3009_;
v___y_2971_ = v___y_3010_;
v___y_2972_ = v___y_3011_;
v___y_2973_ = v___y_3012_;
goto v___jp_2968_;
}
}
else
{
uint8_t v_tag_3047_; 
lean_del_object(v___x_2966_);
lean_dec_ref(v_code_2964_);
lean_del_object(v___x_2960_);
lean_dec(v___y_2955_);
lean_dec_ref(v___x_2954_);
lean_dec(v___y_2951_);
lean_del_object(v___x_2947_);
lean_dec(v_levelParams_2942_);
lean_dec(v_name_2941_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
v_tag_3047_ = 1;
struct lean_results_1 _res = {v___y_3013_, v_tag_3047_};
return _res;
}
}
}
}
else
{
lean_object* v_externAttrData_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3085_; 
lean_del_object(v___x_2960_);
lean_dec_ref(v___x_2954_);
v_externAttrData_3057_ = lean_ctor_get(v_value_2935_, 0);
v_isSharedCheck_3085_ = !lean_is_exclusive(v_value_2935_);
if (v_isSharedCheck_3085_ == 0)
{
v___x_3059_ = v_value_2935_;
v_isShared_3060_ = v_isSharedCheck_3085_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_externAttrData_3057_);
lean_dec(v_value_2935_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3085_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v_resultType_3062_; 
if (v___x_2963_ == 0)
{
v_resultType_3062_ = v___y_2955_;
goto v___jp_3061_;
}
else
{
uint8_t v___x_3073_; 
v___x_3073_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v___y_2955_);
if (v___x_3073_ == 0)
{
lean_object* v___x_3074_; 
lean_dec(v___y_2955_);
v___x_3074_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_litValueImpureType___closed__2);
v_resultType_3062_ = v___x_3074_;
goto v___jp_3061_;
}
else
{
lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___y_3082_; uint8_t v___y_3083_; uint8_t v_tag_3084_; 
lean_del_object(v___x_3059_);
lean_dec(v_externAttrData_3057_);
lean_dec(v___y_2951_);
lean_del_object(v___x_2947_);
lean_dec(v_levelParams_2942_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
v___x_3075_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__7);
v___x_3076_ = l_Lean_MessageData_ofName(v_name_2941_);
v___x_3077_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3077_, 0, v___x_3075_);
lean_ctor_set(v___x_3077_, 1, v___x_3076_);
v___x_3078_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___closed__9);
v___x_3079_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3077_);
lean_ctor_set(v___x_3079_, 1, v___x_3078_);
v___x_3080_ = l_Lean_MessageData_ofExpr(v___y_2955_);
v___x_3081_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3079_);
lean_ctor_set(v___x_3081_, 1, v___x_3080_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_lowerLet_spec__13___redArg(v___x_3081_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_);
v___y_3082_ = _res.v0;
v___y_3083_ = _res.v1;
}
v_tag_3084_ = 1;
struct lean_results_1 _res = {v___y_3082_, v_tag_3084_};
return _res;
}
}
v___jp_3061_:
{
lean_object* v___x_3064_; 
if (v_isShared_2948_ == 0)
{
lean_ctor_set(v___x_2947_, 3, v___y_2951_);
lean_ctor_set(v___x_2947_, 2, v_resultType_3062_);
v___x_3064_ = v___x_2947_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_name_2941_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_levelParams_2942_);
lean_ctor_set(v_reuseFailAlloc_3072_, 2, v_resultType_3062_);
lean_ctor_set(v_reuseFailAlloc_3072_, 3, v___y_2951_);
lean_ctor_set_uint8(v_reuseFailAlloc_3072_, sizeof(void*)*4, v_safe_2945_);
v___x_3064_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3066_; 
if (v_isShared_3060_ == 0)
{
v___x_3066_ = v___x_3059_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_externAttrData_3057_);
v___x_3066_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
lean_object* v___x_3068_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set(v___x_2939_, 1, v___x_3066_);
lean_ctor_set(v___x_2939_, 0, v___x_3064_);
v___x_3068_ = v___x_2939_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v___x_3064_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v___x_3066_);
lean_ctor_set(v_reuseFailAlloc_3070_, 2, v_inlineAttr_x3f_2937_);
lean_ctor_set_uint8(v_reuseFailAlloc_3070_, sizeof(void*)*3, v_recursive_2936_);
v___x_3068_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
uint8_t v_tag_3069_; 
v_tag_3069_ = 0;
struct lean_results_1 _res = {v___x_3068_, v_tag_3069_};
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
uint8_t v_tag_3096_; 
lean_dec_ref(v___x_2954_);
lean_dec(v___y_2951_);
lean_del_object(v___x_2947_);
lean_dec(v_levelParams_2942_);
lean_dec(v_name_2941_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
lean_dec_ref(v_value_2935_);
v_tag_3096_ = 1;
struct lean_results_1 _res = {v___y_2955_, v_tag_3096_};
return _res;
}
}
else
{
uint8_t v_tag_3097_; 
lean_del_object(v___x_2947_);
lean_dec_ref(v_params_2944_);
lean_dec_ref(v_type_2943_);
lean_dec(v_levelParams_2942_);
lean_dec(v_name_2941_);
lean_del_object(v___x_2939_);
lean_dec(v_inlineAttr_x3f_2937_);
lean_dec_ref(v_value_2935_);
v_tag_3097_ = 1;
struct lean_results_1 _res = {v___y_2951_, v_tag_3097_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl___boxed(lean_object* v_decl_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_){
_start:
{
lean_object* v_res_3107_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(v_decl_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_);
v_res_3107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3107_, 0, _res.v0);
}
lean_dec(v_a_3105_);
lean_dec_ref(v_a_3104_);
lean_dec(v_a_3103_);
lean_dec_ref(v_a_3102_);
lean_dec(v_a_3101_);
return v_res_3107_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(lean_object* v_decl_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_){
_start:
{
lean_object* v___y_3115_; uint8_t v___y_3116_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_lowerDecl(v_decl_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_);
v___y_3115_ = _res.v0;
v___y_3116_ = _res.v1;
}
if (v___y_3116_ == 0)
{
lean_object* v___y_3117_; uint8_t v___y_3118_; 
lean_inc(v___y_3115_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___y_3115_, v_a_3113_);
v___y_3117_ = _res.v0;
v___y_3118_ = _res.v1;
}
if (v___y_3118_ == 0)
{
uint8_t v_tag_3119_; 
lean_dec(v___y_3117_);
v_tag_3119_ = 0;
struct lean_results_1 _res = {v___y_3115_, v_tag_3119_};
return _res;
}
else
{
uint8_t v_tag_3120_; 
lean_dec(v___y_3115_);
v_tag_3120_ = 1;
struct lean_results_1 _res = {v___y_3117_, v_tag_3120_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3115_, v___y_3116_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go___boxed(lean_object* v_decl_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_, lean_object* v_a_3125_, lean_object* v_a_3126_, lean_object* v_a_3127_){
_start:
{
lean_object* v_res_3128_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(v_decl_3121_, v_a_3122_, v_a_3123_, v_a_3124_, v_a_3125_, v_a_3126_);
v_res_3128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3128_, 0, _res.v0);
}
lean_dec(v_a_3126_);
lean_dec_ref(v_a_3125_);
lean_dec(v_a_3124_);
lean_dec_ref(v_a_3123_);
lean_dec(v_a_3122_);
return v_res_3128_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0(void){
_start:
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = lean_box(0);
v___x_3130_ = lean_unsigned_to_nat(16u);
v___x_3131_ = lean_mk_array(v___x_3130_, v___x_3129_);
return v___x_3131_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1(void){
_start:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___x_3132_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__0);
v___x_3133_ = lean_unsigned_to_nat(0u);
v___x_3134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3134_, 0, v___x_3133_);
lean_ctor_set(v___x_3134_, 1, v___x_3132_);
return v___x_3134_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2(void){
_start:
{
lean_object* v___x_3135_; lean_object* v___x_3136_; 
v___x_3135_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__1);
v___x_3136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3135_);
lean_ctor_set(v___x_3136_, 1, v___x_3135_);
return v___x_3136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(lean_object* v_decl_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_){
_start:
{
lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___y_3145_; uint8_t v___y_3146_; 
v___x_3143_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2, &l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___closed__2);
v___x_3144_ = lean_st_mk_ref(v___x_3143_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure_go(v_decl_3137_, v___x_3144_, v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_);
v___y_3145_ = _res.v0;
v___y_3146_ = _res.v1;
}
if (v___y_3146_ == 0)
{
lean_object* v___x_3147_; uint8_t v_tag_3148_; 
v___x_3147_ = lean_st_ref_get(v___x_3144_);
lean_dec(v___x_3144_);
lean_dec(v___x_3147_);
v_tag_3148_ = 0;
struct lean_results_1 _res = {v___y_3145_, v_tag_3148_};
return _res;
}
else
{
lean_dec(v___x_3144_);
struct lean_results_1 _res = {v___y_3145_, v___y_3146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure___boxed(lean_object* v_decl_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_){
_start:
{
lean_object* v_res_3155_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(v_decl_3149_, v_a_3150_, v_a_3151_, v_a_3152_, v_a_3153_);
v_res_3155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3155_, 0, _res.v0);
}
lean_dec(v_a_3153_);
lean_dec_ref(v_a_3152_);
lean_dec(v_a_3151_);
lean_dec_ref(v_a_3150_);
return v_res_3155_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(size_t v_sz_3156_, size_t v_i_3157_, lean_object* v_bs_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_){
_start:
{
uint8_t v___x_3164_; 
v___x_3164_ = lean_usize_dec_lt(v_i_3157_, v_sz_3156_);
if (v___x_3164_ == 0)
{
uint8_t v_tag_3165_; 
v_tag_3165_ = 0;
struct lean_results_1 _res = {v_bs_3158_, v_tag_3165_};
return _res;
}
else
{
lean_object* v_v_3166_; lean_object* v___x_3167_; lean_object* v_bs_x27_3168_; lean_object* v___y_3169_; uint8_t v___y_3170_; 
v_v_3166_ = lean_array_uget(v_bs_3158_, v_i_3157_);
v___x_3167_ = lean_unsigned_to_nat(0u);
v_bs_x27_3168_ = lean_array_uset(v_bs_3158_, v_i_3157_, v___x_3167_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_Decl_toImpure(v_v_3166_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_);
v___y_3169_ = _res.v0;
v___y_3170_ = _res.v1;
}
if (v___y_3170_ == 0)
{
size_t v___x_3171_; size_t v___x_3172_; lean_object* v___x_3173_; 
v___x_3171_ = ((size_t)1ULL);
v___x_3172_ = lean_usize_add(v_i_3157_, v___x_3171_);
v___x_3173_ = lean_array_uset(v_bs_x27_3168_, v_i_3157_, v___y_3169_);
v_i_3157_ = v___x_3172_;
v_bs_3158_ = v___x_3173_;
goto _start;
}
else
{
uint8_t v_tag_3176_; 
lean_dec_ref(v_bs_x27_3168_);
v_tag_3176_ = 1;
struct lean_results_1 _res = {v___y_3169_, v_tag_3176_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0___boxed(lean_object* v_sz_3177_, lean_object* v_i_3178_, lean_object* v_bs_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_){
_start:
{
size_t v_sz_boxed_3185_; size_t v_i_boxed_3186_; lean_object* v_res_3187_; 
v_sz_boxed_3185_ = lean_unbox_usize(v_sz_3177_);
lean_dec(v_sz_3177_);
v_i_boxed_3186_ = lean_unbox_usize(v_i_3178_);
lean_dec(v_i_3178_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(v_sz_boxed_3185_, v_i_boxed_3186_, v_bs_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_);
v_res_3187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3187_, 0, _res.v0);
}
lean_dec(v___y_3183_);
lean_dec_ref(v___y_3182_);
lean_dec(v___y_3181_);
lean_dec_ref(v___y_3180_);
return v_res_3187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpure___lam__0(lean_object* v_x_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_){
_start:
{
size_t v_sz_3194_; size_t v___x_3195_; 
v_sz_3194_ = lean_array_size(v_x_3188_);
v___x_3195_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toImpure_spec__0(v_sz_3194_, v___x_3195_, v_x_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toImpure___lam__0___boxed(lean_object* v_x_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_){
_start:
{
lean_object* v_res_3204_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpure___lam__0(v_x_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_);
v_res_3204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3204_, 0, _res.v0);
}
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
return v_res_3204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3255_; uint8_t v___x_3256_; lean_object* v___x_3257_; 
v___x_3255_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_));
v___x_3256_ = 1;
v___x_3257_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_3255_, v___x_3256_, v___x_3257_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2____boxed(lean_object* v_a_3260_){
_start:
{
lean_object* v_res_3261_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpure_6355896____hygCtx___hyg_2_();
v_res_3261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3261_, 0, _res.v0);
}
return v_res_3261_;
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
