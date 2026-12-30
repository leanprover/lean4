// Lean compiler output
// Module: Lean.Meta.Sym.SymM
// Imports: public import Lean.Meta.Sym.AlphaShareCommon public import Lean.Meta.CongrTheorems public import Lean.Meta.Transform import Lean.Meta.WHNF import Lean.Meta.AppBuilder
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
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_getStructureInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkProjection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Sym_isUnfoldReducibleCandidate(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_isProj___boxed(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
extern lean_object* l_Lean_Int_mkType;
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_Lean_FVarId_getValue_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isDefEqI(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sym"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(230, 3, 132, 38, 134, 149, 222, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(249, 1, 190, 45, 30, 82, 81, 176)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "check invariants"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(254, 148, 146, 121, 82, 137, 202, 245)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(81, 198, 26, 180, 162, 99, 75, 86)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_sym_debug;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "issues"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(230, 3, 132, 38, 134, 149, 222, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 90, 109, 68, 195, 255, 174, 185)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__3_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(215, 84, 158, 71, 120, 158, 242, 63)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "SymM"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(62, 120, 93, 45, 98, 183, 49, 234)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__9_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(135, 107, 0, 166, 43, 148, 190, 162)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__9_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__9_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__10_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__9_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(250, 253, 133, 58, 166, 2, 152, 17)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__10_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__10_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__11_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__10_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(254, 230, 149, 24, 177, 0, 168, 74)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__11_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__11_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__12_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__11_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(247, 70, 210, 197, 64, 19, 25, 35)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__12_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__12_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__13_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__13_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__13_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__14_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__12_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__13_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 119, 254, 183, 253, 57, 73, 33)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__14_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__14_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__15_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__15_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__15_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__16_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__14_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__15_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(247, 29, 178, 129, 13, 184, 131, 91)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__16_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__16_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__17_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__16_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(138, 150, 153, 124, 1, 171, 141, 81)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__17_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__17_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__18_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__17_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(46, 97, 109, 246, 28, 99, 14, 68)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__18_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__18_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__19_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__18_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(231, 39, 117, 214, 12, 215, 126, 174)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__19_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__19_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__20_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__19_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(46, 149, 253, 44, 239, 131, 52, 47)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__20_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__20_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__21_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__21_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__22_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__22_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__22_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__23_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__23_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__24_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__24_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__24_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__25_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__25_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__26_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__26_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2____boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_SymExtensionStateSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_SymExtensionStateSpec___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_SymExtensionStateSpec___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_SymExtensionStateSpec = (const lean_object*)&l_Lean_Meta_Sym_SymExtensionStateSpec___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtensionState;
static const lean_string_object l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0();
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension(lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_registerSymExtension___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "failed to register `Sym` extension, extensions can only be registered during initialization"};
static const lean_object* l_Lean_Meta_Sym_registerSymExtension___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_registerSymExtension___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_registerSymExtension___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_registerSymExtension___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_registerSymExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_registerSymExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_registerSymExtension(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_registerSymExtension___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_SymExtensions_mkInitialStates_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_SymExtensions_mkInitialStates_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymExtensions_mkInitialStates();
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymExtensions_mkInitialStates___boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_instInhabitedProofInstArgInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_instInhabitedProofInstArgInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedProofInstArgInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instInhabitedProofInstArgInfo_default = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedProofInstArgInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instInhabitedProofInstArgInfo = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedProofInstArgInfo_default___closed__0_value;
static const lean_array_object l_Lean_Meta_Sym_instInhabitedProofInstInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_instInhabitedProofInstInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedProofInstInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instInhabitedProofInstInfo_default = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedProofInstInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instInhabitedProofInstInfo = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedProofInstInfo_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_none_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_fixedPrefix_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_fixedPrefix_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_interlaced_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_interlaced_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_congrTheorem_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_congrTheorem_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_instInhabitedConfig_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_instInhabitedConfig_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedConfig_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instInhabitedConfig_default = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedConfig_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instInhabitedConfig = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedConfig_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_unfoldReducibleStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_unfoldReducibleStep___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_unfoldReducibleStep___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_unfoldReducibleStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_unfoldReducibleStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isUnfoldReducibleTarget(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_unfoldReducible___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_unfoldReducible___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_unfoldReducible___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_unfoldReducible___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_unfoldReducible___closed__0_value;
static const lean_closure_object l_Lean_Meta_Sym_unfoldReducible___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_unfoldReducibleStep___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_unfoldReducible___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_unfoldReducible___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_unfoldReducible___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_foldProjs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_foldProjs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_foldProjs___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_foldProjs___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_foldProjs___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__2;
static const lean_string_object l_Lean_Meta_Sym_foldProjs___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "found `Expr.proj` with invalid field index `"};
static const lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Sym_foldProjs___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__4;
static const lean_string_object l_Lean_Meta_Sym_foldProjs___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Sym_foldProjs___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__6;
static const lean_string_object l_Lean_Meta_Sym_foldProjs___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "found `Expr.proj` but `"};
static const lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Sym_foldProjs___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__8;
static const lean_string_object l_Lean_Meta_Sym_foldProjs___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "` is not marked as structure"};
static const lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___lam__1___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Sym_foldProjs___lam__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_foldProjs___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_foldProjs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isProj___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_foldProjs___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___closed__0_value;
static const lean_closure_object l_Lean_Meta_Sym_foldProjs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_foldProjs___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_foldProjs___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___closed__1_value;
static const lean_closure_object l_Lean_Meta_Sym_foldProjs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_foldProjs___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_foldProjs___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_foldProjs___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_foldProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_foldProjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__3_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__5;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__7_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__9;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__10_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__12;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__13;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Ordering"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__14_value),LEAN_SCALAR_PTR_LITERAL(226, 44, 125, 228, 251, 150, 72, 72)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__15_value),LEAN_SCALAR_PTR_LITERAL(103, 150, 86, 2, 28, 163, 164, 77)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__16_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__17;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Sym_SymM_run_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Sym_SymM_run_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1(lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_SymM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_SymM_run___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_SymM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_SymM_run___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Sym_SymM_run___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Meta.Sym.SymM"};
static const lean_object* l_Lean_Meta_Sym_SymM_run___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_SymM_run___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_SymM_run___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.SymM.run"};
static const lean_object* l_Lean_Meta_Sym_SymM_run___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_SymM_run___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_SymM_run___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_Sym_SymM_run___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_SymM_run___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Sym_SymM_run___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_SymM_run___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getSharedExprs___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getSharedExprs___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getSharedExprs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getSharedExprs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getTrueExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getTrueExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isTrueExpr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isTrueExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getFalseExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getFalseExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isFalseExpr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isFalseExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolTrueExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolTrueExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolTrueExpr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolTrueExpr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolTrueExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolTrueExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolFalseExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolFalseExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolFalseExpr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolFalseExpr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolFalseExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolFalseExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getNatZeroExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getNatZeroExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getNatZeroExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getNatZeroExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getOrderingEqExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getOrderingEqExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getOrderingEqExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getOrderingEqExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIntExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIntExpr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIntExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIntExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_runShareCommonM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_runShareCommonM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Meta.Sym.shareCommonWithoutChecks"};
static const lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_shareCommonWithoutChecks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isMaxShared___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isMaxShared___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isMaxShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "internal error, expression has loose bound variables at `shareCommon`"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommon___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommon___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonInc___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonInc___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonInc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getLetValueS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getLetValueS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_share(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_share___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDebugEnabled___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDebugEnabled___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDebugEnabled(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDebugEnabled___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getConfig___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_reportIssue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "issue"};
static const lean_object* l_Lean_Meta_Sym_reportIssue___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_reportIssue___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_reportIssue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_reportIssue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 190, 118, 187, 186, 110, 108, 236)}};
static const lean_object* l_Lean_Meta_Sym_reportIssue___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_reportIssue___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_reportIssue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_reportIssue___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_reportIssue___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_reportIssue___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reportIssue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reportIssueIfVerbose(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reportIssueIfVerbose___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__2_value),LEAN_SCALAR_PTR_LITERAL(130, 168, 60, 255, 153, 218, 88, 77)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__4_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Sym.reportIssueIfVerbose"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__7;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "reportIssueIfVerbose"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(118, 254, 137, 8, 139, 198, 210, 169)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__8_value),LEAN_SCALAR_PTR_LITERAL(82, 43, 55, 72, 125, 82, 73, 158)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__8_value),LEAN_SCALAR_PTR_LITERAL(187, 165, 116, 130, 189, 215, 142, 41)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__12 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__13_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "interpolatedStrKind"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__15_value),LEAN_SCALAR_PTR_LITERAL(239, 118, 32, 248, 73, 51, 110, 198)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__17_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__19_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__21 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__22 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__22_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__23 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__23_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__25_value)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__26_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__27 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__27_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__28 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MessageData"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__29 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__29_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__29_value),LEAN_SCALAR_PTR_LITERAL(117, 193, 162, 252, 67, 31, 191, 159)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__31 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__31_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__29_value),LEAN_SCALAR_PTR_LITERAL(204, 233, 154, 112, 39, 152, 210, 6)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__33 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__32_value)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__34 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__34_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__34_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__35 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__35_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__33_value),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__35_value)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__36 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__36_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__37 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__37_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termM!_"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__38 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__38_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__38_value),LEAN_SCALAR_PTR_LITERAL(241, 254, 249, 246, 41, 222, 210, 184)}};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39_value;
static const lean_string_object l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "m!"};
static const lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__40 = (const lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__40_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "doElemReportIssue!__"};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__0 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 149, 154, 203, 214, 83, 169, 43)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__2 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__3 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reportIssue!"};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__4 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__4_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__5 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orelse"};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__6 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(78, 76, 4, 51, 251, 212, 116, 5)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__7 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__7_value;
static const lean_string_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "interpolatedStr"};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__8 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__8_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__8_value),LEAN_SCALAR_PTR_LITERAL(156, 58, 177, 246, 99, 11, 16, 252)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__9 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__9_value;
static const lean_string_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__10 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__10_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__10_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__11 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__11_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__12 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__12_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__9_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__12_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__13 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__13_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__7_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__13_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__12_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__14 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__14_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__3_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__5_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__14_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__15 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__15_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__15_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__16 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__16_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_doElemReportIssue_x21____ = (const lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__16_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportIssue_x21______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportIssue_x21______1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reportDbgIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reportDbgIssue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Sym.reportDbgIssue"};
static const lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__1;
static const lean_string_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "reportDbgIssue"};
static const lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(118, 254, 137, 8, 139, 198, 210, 169)}};
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__2_value),LEAN_SCALAR_PTR_LITERAL(100, 136, 27, 81, 109, 98, 120, 61)}};
static const lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__2_value),LEAN_SCALAR_PTR_LITERAL(37, 182, 25, 82, 56, 230, 186, 254)}};
static const lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "doElemReportDbgIssue!__"};
static const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__0 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__5_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__6_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__7_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 81, 179, 30, 51, 192, 195, 77)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "reportDbgIssue!"};
static const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__2 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__2_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__3 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__3_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__3_value),((lean_object*)&l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__14_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__4 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__4_value)}};
static const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__5 = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_doElemReportDbgIssue_x21____ = (const lean_object*)&l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportDbgIssue_x21______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportDbgIssue_x21______1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIssues___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIssues___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIssues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIssues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withNewIssueContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withNewIssueContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withNewIssueContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withNewIssueContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDefEqI___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDefEqI___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDefEqI(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDefEqI___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__6;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__7;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__9;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__10;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__11;
static const lean_closure_object l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__12_value;
static const lean_closure_object l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__13_value;
static const lean_closure_object l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__14_value;
static const lean_closure_object l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__15_value;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__16;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__17;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__18;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__19;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__20;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__21;
static const lean_string_object l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "<SymM default value>"};
static const lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__22 = (const lean_object*)&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__22_value;
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__23;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_instInhabitedSymM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instInhabitedSymM___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymM(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymExtension_getState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymExtension_getState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymExtension_getState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymExtension_getState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__2_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_));
v___x_43_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__4_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_));
v___x_44_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__8_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4__spec__0(v___x_42_, v___x_43_, v___x_44_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4____boxed(lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4_();
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
return v_res_48_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__21_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_102_ = lean_unsigned_to_nat(2410647589u);
v___x_103_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__20_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_104_ = l_Lean_Name_num___override(v___x_103_, v___x_102_);
return v___x_104_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__23_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__22_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_107_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__21_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__21_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__21_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_);
v___x_108_ = l_Lean_Name_str___override(v___x_107_, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__25_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_110_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__24_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_111_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__23_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__23_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__23_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_);
v___x_112_ = l_Lean_Name_str___override(v___x_111_, v___x_110_);
return v___x_112_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__26_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = lean_unsigned_to_nat(2u);
v___x_114_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__25_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__25_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__25_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_);
v___x_115_ = l_Lean_Name_num___override(v___x_114_, v___x_113_);
return v___x_115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_117_; uint8_t v___x_118_; lean_object* v___x_119_; 
v___x_117_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_118_ = 0;
v___x_119_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__26_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__26_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__26_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_117_, v___x_118_, v___x_119_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2____boxed(lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_();
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
return v_res_123_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymExtensionState(void){
_start:
{
lean_object* v___x_127_; lean_object* v_snd_128_; 
v___x_127_ = ((lean_object*)(l_Lean_Meta_Sym_SymExtensionStateSpec));
v_snd_128_ = lean_ctor_get(v___x_127_, 1);
lean_inc(v_snd_128_);
return v_snd_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0(){
_start:
{
lean_object* v___x_133_; uint8_t v_tag_134_; 
v___x_133_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___closed__1));
v_tag_134_ = 1;
struct lean_results_1 _res = {v___x_133_, v_tag_134_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___boxed(lean_object* v___y_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0();
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg(){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___closed__1));
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___boxed(lean_object* v___dummy_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg();
return v_res_144_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0(void){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg();
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension_default(lean_object* v_00_u03c3_146_){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0, &l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0_once, _init_l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension___redArg(){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0, &l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0_once, _init_l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension___redArg___boxed(lean_object* v___dummy_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l_Lean_Meta_Sym_instInhabitedSymExtension___redArg();
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymExtension(lean_object* v_a_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0, &l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0_once, _init_l_Lean_Meta_Sym_instInhabitedSymExtension_default___closed__0);
return v___x_153_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v_tag_159_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__0_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2_));
v___x_158_ = lean_st_mk_ref(v___x_157_);
v_tag_159_ = 0;
struct lean_results_1 _res = {v___x_158_, v_tag_159_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2____boxed(lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2_();
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___redArg(lean_object* v_ext_162_){
_start:
{
lean_inc_ref(v_ext_162_);
return v_ext_162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___redArg___boxed(lean_object* v_ext_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___redArg(v_ext_163_);
lean_dec_ref(v_ext_163_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1(lean_object* v_00_u03c3_165_, lean_object* v_ext_166_){
_start:
{
lean_inc_ref(v_ext_166_);
return v_ext_166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1___boxed(lean_object* v_00_u03c3_167_, lean_object* v_ext_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_registerSymExtension_unsafe__1(v_00_u03c3_167_, v_ext_168_);
lean_dec_ref(v_ext_168_);
return v_res_169_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_registerSymExtension___redArg___closed__1(void){
_start:
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = ((lean_object*)(l_Lean_Meta_Sym_registerSymExtension___redArg___closed__0));
v___x_172_ = lean_mk_io_user_error(v___x_171_);
return v___x_172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_registerSymExtension___redArg(lean_object* v_mkInitial_173_){
_start:
{
uint8_t v___x_175_; 
v___x_175_ = l_Lean_initializing();
if (v___x_175_ == 0)
{
lean_object* v___x_176_; uint8_t v_tag_177_; 
lean_dec_ref(v_mkInitial_173_);
v___x_176_ = lean_obj_once(&l_Lean_Meta_Sym_registerSymExtension___redArg___closed__1, &l_Lean_Meta_Sym_registerSymExtension___redArg___closed__1_once, _init_l_Lean_Meta_Sym_registerSymExtension___redArg___closed__1);
v_tag_177_ = 1;
struct lean_results_1 _res = {v___x_176_, v_tag_177_};
return _res;
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v_tag_185_; 
v___x_178_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef;
v___x_179_ = lean_st_ref_get(v___x_178_);
v___x_180_ = lean_array_get_size(v___x_179_);
lean_dec(v___x_179_);
v___x_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
lean_ctor_set(v___x_181_, 1, v_mkInitial_173_);
v___x_182_ = lean_st_ref_take(v___x_178_);
lean_inc_ref(v___x_181_);
v___x_183_ = lean_array_push(v___x_182_, v___x_181_);
v___x_184_ = lean_st_ref_put(v___x_178_, v___x_183_);
v_tag_185_ = 0;
struct lean_results_1 _res = {v___x_181_, v_tag_185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_registerSymExtension___redArg___boxed(lean_object* v_mkInitial_186_, lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerSymExtension___redArg(v_mkInitial_186_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_registerSymExtension(lean_object* v_00_u03c3_189_, lean_object* v_mkInitial_190_){
_start:
{
return l_Lean_Meta_Sym_registerSymExtension___redArg(v_mkInitial_190_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_registerSymExtension___boxed(lean_object* v_00_u03c3_194_, lean_object* v_mkInitial_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerSymExtension(v_00_u03c3_194_, v_mkInitial_195_);
v_res_197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_197_, 0, _res.v0);
}
return v_res_197_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_SymExtensions_mkInitialStates_spec__0(size_t v_sz_198_, size_t v_i_199_, lean_object* v_bs_200_){
_start:
{
uint8_t v___x_202_; 
v___x_202_ = lean_usize_dec_lt(v_i_199_, v_sz_198_);
if (v___x_202_ == 0)
{
uint8_t v_tag_203_; 
v_tag_203_ = 0;
struct lean_results_1 _res = {v_bs_200_, v_tag_203_};
return _res;
}
else
{
lean_object* v_v_204_; lean_object* v_mkInitial_205_; lean_object* v___x_206_; lean_object* v_bs_x27_207_; lean_object* v___x_208_; 
v_v_204_ = lean_array_uget_borrowed(v_bs_200_, v_i_199_);
v_mkInitial_205_ = lean_ctor_get(v_v_204_, 1);
lean_inc_ref(v_mkInitial_205_);
v___x_206_ = lean_unsigned_to_nat(0u);
v_bs_x27_207_ = lean_array_uset(v_bs_200_, v_i_199_, v___x_206_);
v___x_208_ = lean_apply_1(v_mkInitial_205_, lean_box(0));
if (lean_ptr_tag(v___x_208_) == 0)
{
lean_object* v_a_209_; size_t v___x_210_; size_t v___x_211_; lean_object* v___x_212_; 
v_a_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_a_209_);
lean_dec_ref_known(v___x_208_, 1);
v___x_210_ = ((size_t)1ULL);
v___x_211_ = lean_usize_add(v_i_199_, v___x_210_);
v___x_212_ = lean_array_uset(v_bs_x27_207_, v_i_199_, v_a_209_);
v_i_199_ = v___x_211_;
v_bs_200_ = v___x_212_;
goto _start;
}
else
{
lean_object* v_a_215_; uint8_t v_tag_216_; 
lean_dec_ref(v_bs_x27_207_);
v_a_215_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_a_215_);
lean_dec_ref_known(v___x_208_, 1);
v_tag_216_ = 1;
struct lean_results_1 _res = {v_a_215_, v_tag_216_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_SymExtensions_mkInitialStates_spec__0___boxed(lean_object* v_sz_217_, lean_object* v_i_218_, lean_object* v_bs_219_, lean_object* v___y_220_){
_start:
{
size_t v_sz_boxed_221_; size_t v_i_boxed_222_; lean_object* v_res_223_; 
v_sz_boxed_221_ = lean_unbox_usize(v_sz_217_);
lean_dec(v_sz_217_);
v_i_boxed_222_ = lean_unbox_usize(v_i_218_);
lean_dec(v_i_218_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_SymExtensions_mkInitialStates_spec__0(v_sz_boxed_221_, v_i_boxed_222_, v_bs_219_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymExtensions_mkInitialStates(){
_start:
{
lean_object* v___x_225_; lean_object* v___x_226_; size_t v_sz_227_; size_t v___x_228_; 
v___x_225_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef;
v___x_226_ = lean_st_ref_get(v___x_225_);
v_sz_227_ = lean_array_size(v___x_226_);
v___x_228_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_SymExtensions_mkInitialStates_spec__0(v_sz_227_, v___x_228_, v___x_226_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymExtensions_mkInitialStates___boxed(lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymExtensions_mkInitialStates();
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorIdx___impl(lean_object* v_x_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = lean_obj_tag_nat(v_x_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorIdx___impl___boxed(lean_object* v_x_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_Meta_Sym_CongrInfo_ctorIdx___impl(v_x_243_);
lean_dec(v_x_243_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(lean_object* v_t_245_, lean_object* v_k_246_){
_start:
{
switch(lean_obj_tag(v_t_245_))
{
case 0:
{
return v_k_246_;
}
case 1:
{
lean_object* v_prefixSize_247_; lean_object* v_suffixSize_248_; lean_object* v___x_249_; 
v_prefixSize_247_ = lean_ctor_get(v_t_245_, 0);
lean_inc(v_prefixSize_247_);
v_suffixSize_248_ = lean_ctor_get(v_t_245_, 1);
lean_inc(v_suffixSize_248_);
lean_dec_ref_known(v_t_245_, 2);
v___x_249_ = lean_apply_2(v_k_246_, v_prefixSize_247_, v_suffixSize_248_);
return v___x_249_;
}
case 2:
{
lean_object* v_rewritable_250_; lean_object* v___x_251_; 
v_rewritable_250_ = lean_ctor_get(v_t_245_, 0);
lean_inc_ref(v_rewritable_250_);
lean_dec_ref_known(v_t_245_, 1);
v___x_251_ = lean_apply_1(v_k_246_, v_rewritable_250_);
return v___x_251_;
}
case 3:
{
lean_object* v_thm_252_; lean_object* v_rhsVarMask_253_; lean_object* v___x_254_; 
v_thm_252_ = lean_ctor_get(v_t_245_, 0);
lean_inc_ref(v_thm_252_);
v_rhsVarMask_253_ = lean_ctor_get(v_t_245_, 1);
lean_inc(v_rhsVarMask_253_);
lean_dec_ref_known(v_t_245_, 2);
v___x_254_ = lean_apply_2(v_k_246_, v_thm_252_, v_rhsVarMask_253_);
return v___x_254_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorElim(lean_object* v_motive_255_, lean_object* v_ctorIdx_256_, lean_object* v_t_257_, lean_object* v_h_258_, lean_object* v_k_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_257_, v_k_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_ctorElim___boxed(lean_object* v_motive_261_, lean_object* v_ctorIdx_262_, lean_object* v_t_263_, lean_object* v_h_264_, lean_object* v_k_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_Lean_Meta_Sym_CongrInfo_ctorElim(v_motive_261_, v_ctorIdx_262_, v_t_263_, v_h_264_, v_k_265_);
lean_dec(v_ctorIdx_262_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_none_elim___redArg(lean_object* v_t_267_, lean_object* v_none_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_267_, v_none_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_none_elim(lean_object* v_motive_270_, lean_object* v_t_271_, lean_object* v_h_272_, lean_object* v_none_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_271_, v_none_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_fixedPrefix_elim___redArg(lean_object* v_t_275_, lean_object* v_fixedPrefix_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_275_, v_fixedPrefix_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_fixedPrefix_elim(lean_object* v_motive_278_, lean_object* v_t_279_, lean_object* v_h_280_, lean_object* v_fixedPrefix_281_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_279_, v_fixedPrefix_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_interlaced_elim___redArg(lean_object* v_t_283_, lean_object* v_interlaced_284_){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_283_, v_interlaced_284_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_interlaced_elim(lean_object* v_motive_286_, lean_object* v_t_287_, lean_object* v_h_288_, lean_object* v_interlaced_289_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_287_, v_interlaced_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_congrTheorem_elim___redArg(lean_object* v_t_291_, lean_object* v_congrTheorem_292_){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_291_, v_congrTheorem_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_CongrInfo_congrTheorem_elim(lean_object* v_motive_294_, lean_object* v_t_295_, lean_object* v_h_296_, lean_object* v_congrTheorem_297_){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = l_Lean_Meta_Sym_CongrInfo_ctorElim___redArg(v_t_295_, v_congrTheorem_297_);
return v___x_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_unfoldReducibleStep(lean_object* v_e_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Lean_Expr_getAppFn(v_e_305_);
if (lean_ptr_tag(v___x_311_) == 4)
{
lean_object* v_declName_312_; lean_object* v___x_313_; lean_object* v_env_314_; uint8_t v___x_315_; 
v_declName_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_declName_312_);
lean_dec_ref_known(v___x_311_, 2);
v___x_313_ = lean_st_ref_get(v_a_309_);
v_env_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc_ref(v_env_314_);
lean_dec(v___x_313_);
v___x_315_ = l_Lean_Meta_Sym_isUnfoldReducibleCandidate(v_env_314_, v_declName_312_);
lean_dec_ref(v_env_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; uint8_t v_tag_317_; 
lean_dec_ref(v_e_305_);
v___x_316_ = ((lean_object*)(l_Lean_Meta_Sym_unfoldReducibleStep___closed__0));
v_tag_317_ = 0;
struct lean_results_1 _res = {v___x_316_, v_tag_317_};
return _res;
}
else
{
uint8_t v___x_318_; lean_object* v___y_319_; uint8_t v___y_320_; 
v___x_318_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v_e_305_, v___x_318_, v_a_306_, v_a_307_, v_a_308_, v_a_309_);
v___y_319_ = _res.v0;
v___y_320_ = _res.v1;
}
if (v___y_320_ == 0)
{
if (lean_obj_tag(v___y_319_) == 1)
{
lean_object* v_val_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_329_; 
v_val_321_ = lean_ctor_get(v___y_319_, 0);
v_isSharedCheck_329_ = !lean_is_exclusive(v___y_319_);
if (v_isSharedCheck_329_ == 0)
{
v___x_323_ = v___y_319_;
v_isShared_324_ = v_isSharedCheck_329_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_val_321_);
lean_dec(v___y_319_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_329_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_326_; 
if (v_isShared_324_ == 0)
{
v___x_326_ = v___x_323_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_val_321_);
v___x_326_ = v_reuseFailAlloc_328_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
uint8_t v_tag_327_; 
v_tag_327_ = 0;
struct lean_results_1 _res = {v___x_326_, v_tag_327_};
return _res;
}
}
}
else
{
lean_object* v___x_330_; uint8_t v_tag_331_; 
lean_dec(v___y_319_);
v___x_330_ = ((lean_object*)(l_Lean_Meta_Sym_unfoldReducibleStep___closed__0));
v_tag_331_ = 0;
struct lean_results_1 _res = {v___x_330_, v_tag_331_};
return _res;
}
}
else
{
uint8_t v_tag_332_; 
v_tag_332_ = 1;
struct lean_results_1 _res = {v___y_319_, v_tag_332_};
return _res;
}
}
}
else
{
lean_object* v___x_333_; uint8_t v_tag_334_; 
lean_dec_ref(v___x_311_);
lean_dec_ref(v_e_305_);
v___x_333_ = ((lean_object*)(l_Lean_Meta_Sym_unfoldReducibleStep___closed__0));
v_tag_334_ = 0;
struct lean_results_1 _res = {v___x_333_, v_tag_334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_unfoldReducibleStep___boxed(lean_object* v_e_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducibleStep(v_e_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v_a_339_);
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
return v_res_341_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___lam__0(lean_object* v_env_342_, lean_object* v_e_343_){
_start:
{
if (lean_ptr_tag(v_e_343_) == 4)
{
lean_object* v_declName_344_; uint8_t v___x_345_; 
v_declName_344_ = lean_ctor_get(v_e_343_, 0);
lean_inc(v_declName_344_);
lean_dec_ref_known(v_e_343_, 2);
v___x_345_ = l_Lean_Meta_Sym_isUnfoldReducibleCandidate(v_env_342_, v_declName_344_);
return v___x_345_;
}
else
{
uint8_t v___x_346_; 
lean_dec_ref(v_e_343_);
v___x_346_ = 0;
return v___x_346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___lam__0___boxed(lean_object* v_env_347_, lean_object* v_e_348_){
_start:
{
uint8_t v_res_349_; lean_object* v_r_350_; 
v_res_349_ = l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___lam__0(v_env_347_, v_e_348_);
lean_dec_ref(v_env_347_);
v_r_350_ = lean_box(v_res_349_);
return v_r_350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg(lean_object* v_e_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___x_354_; lean_object* v_env_355_; lean_object* v___f_356_; lean_object* v___x_357_; 
v___x_354_ = lean_st_ref_get(v_a_352_);
v_env_355_ = lean_ctor_get(v___x_354_, 0);
lean_inc_ref(v_env_355_);
lean_dec(v___x_354_);
v___f_356_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_356_, 0, v_env_355_);
v___x_357_ = lean_find_expr(v___f_356_, v_e_351_);
lean_dec_ref(v___f_356_);
if (!lean_is_scalar(v___x_357_))
{
uint8_t v___x_361_; uint8_t v_tag_362_; lean_object* v___x_363_; 
lean_dec_ref_known(v___x_357_, 1);
v___x_361_ = 1;
v_tag_362_ = 0;
v___x_363_ = lean_box(v___x_361_);
struct lean_results_1 _res = {v___x_363_, v_tag_362_};
return _res;
}
else
{
uint8_t v___x_358_; uint8_t v_tag_359_; lean_object* v___x_360_; 
v___x_358_ = 0;
v_tag_359_ = 0;
v___x_360_ = lean_box(v___x_358_);
struct lean_results_1 _res = {v___x_360_, v_tag_359_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg___boxed(lean_object* v_e_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg(v_e_364_, v_a_365_);
v_res_367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_367_, 0, _res.v0);
}
lean_dec(v_a_365_);
lean_dec_ref(v_e_364_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isUnfoldReducibleTarget(lean_object* v_e_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
return l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg(v_e_368_, v_a_370_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleTarget___boxed(lean_object* v_e_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isUnfoldReducibleTarget(v_e_374_, v_a_375_, v_a_376_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
lean_dec_ref(v_e_374_);
return v_res_378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible___lam__0(lean_object* v_e_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v___x_385_; uint8_t v_tag_386_; 
v___x_385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_385_, 0, v_e_379_);
v_tag_386_ = 0;
struct lean_results_1 _res = {v___x_385_, v_tag_386_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_unfoldReducible___lam__0___boxed(lean_object* v_e_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible___lam__0(v_e_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0(lean_object* v_00_u03b1_394_, lean_object* v_x_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
v___x_401_ = lean_apply_1(v_x_395_, lean_box(0));
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_401_, v_tag_402_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0___boxed(lean_object* v_00_u03b1_403_, lean_object* v_x_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0(v_00_u03b1_403_, v_x_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
return v_res_410_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg(lean_object* v_a_411_, lean_object* v_x_412_){
_start:
{
if (!lean_is_scalar(v_x_412_))
{
lean_object* v_key_414_; lean_object* v_tail_415_; uint8_t v___x_416_; 
v_key_414_ = lean_ctor_get(v_x_412_, 0);
v_tail_415_ = lean_ctor_get(v_x_412_, 2);
v___x_416_ = l_Lean_ExprStructEq_beq(v_key_414_, v_a_411_);
if (v___x_416_ == 0)
{
v_x_412_ = v_tail_415_;
goto _start;
}
else
{
return v___x_416_;
}
}
else
{
uint8_t v___x_413_; 
v___x_413_ = 0;
return v___x_413_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg___boxed(lean_object* v_a_418_, lean_object* v_x_419_){
_start:
{
uint8_t v_res_420_; lean_object* v_r_421_; 
v_res_420_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg(v_a_418_, v_x_419_);
lean_dec(v_x_419_);
lean_dec_ref(v_a_418_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(lean_object* v_x_422_, lean_object* v_x_423_){
_start:
{
if (!lean_is_scalar(v_x_423_))
{
lean_object* v_key_424_; lean_object* v_value_425_; lean_object* v_tail_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_449_; 
v_key_424_ = lean_ctor_get(v_x_423_, 0);
v_value_425_ = lean_ctor_get(v_x_423_, 1);
v_tail_426_ = lean_ctor_get(v_x_423_, 2);
v_isSharedCheck_449_ = !lean_is_exclusive(v_x_423_);
if (v_isSharedCheck_449_ == 0)
{
v___x_428_ = v_x_423_;
v_isShared_429_ = v_isSharedCheck_449_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_tail_426_);
lean_inc(v_value_425_);
lean_inc(v_key_424_);
lean_dec(v_x_423_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_449_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v_fold_434_; uint64_t v___x_435_; uint64_t v___x_436_; uint64_t v___x_437_; size_t v___x_438_; size_t v___x_439_; size_t v___x_440_; size_t v___x_441_; size_t v___x_442_; lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_430_ = lean_array_get_size(v_x_422_);
v___x_431_ = l_Lean_ExprStructEq_hash(v_key_424_);
v___x_432_ = 32ULL;
v___x_433_ = lean_uint64_shift_right(v___x_431_, v___x_432_);
v_fold_434_ = lean_uint64_xor(v___x_431_, v___x_433_);
v___x_435_ = 16ULL;
v___x_436_ = lean_uint64_shift_right(v_fold_434_, v___x_435_);
v___x_437_ = lean_uint64_xor(v_fold_434_, v___x_436_);
v___x_438_ = lean_uint64_to_usize(v___x_437_);
v___x_439_ = lean_usize_of_nat(v___x_430_);
v___x_440_ = ((size_t)1ULL);
v___x_441_ = lean_usize_sub(v___x_439_, v___x_440_);
v___x_442_ = lean_usize_land(v___x_438_, v___x_441_);
v___x_443_ = lean_array_uget_borrowed(v_x_422_, v___x_442_);
lean_inc(v___x_443_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 2, v___x_443_);
v___x_445_ = v___x_428_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_key_424_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_value_425_);
lean_ctor_set(v_reuseFailAlloc_448_, 2, v___x_443_);
v___x_445_ = v_reuseFailAlloc_448_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
lean_object* v___x_446_; 
v___x_446_ = lean_array_uset(v_x_422_, v___x_442_, v___x_445_);
v_x_422_ = v___x_446_;
v_x_423_ = v_tail_426_;
goto _start;
}
}
}
else
{
return v_x_422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(lean_object* v_i_450_, lean_object* v_source_451_, lean_object* v_target_452_){
_start:
{
lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_453_ = lean_array_get_size(v_source_451_);
v___x_454_ = lean_nat_dec_lt(v_i_450_, v___x_453_);
if (v___x_454_ == 0)
{
lean_dec_ref(v_source_451_);
lean_dec(v_i_450_);
return v_target_452_;
}
else
{
lean_object* v_xs_455_; lean_object* v_es_456_; lean_object* v___x_457_; lean_object* v_source_458_; lean_object* v_target_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v_xs_455_ = lean_ensure_exclusive_array(v_source_451_);
v_es_456_ = lean_array_fget_borrowed(v_xs_455_, v_i_450_);
v___x_457_ = lean_box(0);
v_source_458_ = lean_array_fset_exclusive_no_dec(v_xs_455_, v_i_450_, v___x_457_);
v_target_459_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(v_target_452_, v_es_456_);
v___x_460_ = lean_unsigned_to_nat(1u);
v___x_461_ = lean_nat_add(v_i_450_, v___x_460_);
lean_dec(v_i_450_);
v_i_450_ = v___x_461_;
v_source_451_ = v_source_458_;
v_target_452_ = v_target_459_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15___redArg(lean_object* v_data_463_){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v_nbuckets_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_464_ = lean_array_get_size(v_data_463_);
v___x_465_ = lean_unsigned_to_nat(2u);
v_nbuckets_466_ = lean_nat_mul(v___x_464_, v___x_465_);
v___x_467_ = lean_unsigned_to_nat(0u);
v___x_468_ = lean_box(0);
v___x_469_ = lean_mk_array(v_nbuckets_466_, v___x_468_);
v___x_470_ = lean_array_propagate_mark(v_data_463_, v___x_469_);
v___x_471_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(v___x_467_, v_data_463_, v___x_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16___redArg(lean_object* v_a_472_, lean_object* v_b_473_, lean_object* v_x_474_){
_start:
{
if (!lean_is_scalar(v_x_474_))
{
lean_object* v_key_475_; lean_object* v_value_476_; lean_object* v_tail_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_489_; 
v_key_475_ = lean_ctor_get(v_x_474_, 0);
v_value_476_ = lean_ctor_get(v_x_474_, 1);
v_tail_477_ = lean_ctor_get(v_x_474_, 2);
v_isSharedCheck_489_ = !lean_is_exclusive(v_x_474_);
if (v_isSharedCheck_489_ == 0)
{
v___x_479_ = v_x_474_;
v_isShared_480_ = v_isSharedCheck_489_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_tail_477_);
lean_inc(v_value_476_);
lean_inc(v_key_475_);
lean_dec(v_x_474_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_489_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
uint8_t v___x_481_; 
v___x_481_ = l_Lean_ExprStructEq_beq(v_key_475_, v_a_472_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; lean_object* v___x_484_; 
v___x_482_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16___redArg(v_a_472_, v_b_473_, v_tail_477_);
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 2, v___x_482_);
v___x_484_ = v___x_479_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_key_475_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v_value_476_);
lean_ctor_set(v_reuseFailAlloc_485_, 2, v___x_482_);
v___x_484_ = v_reuseFailAlloc_485_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
return v___x_484_;
}
}
else
{
lean_object* v___x_487_; 
lean_dec(v_value_476_);
lean_dec(v_key_475_);
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 1, v_b_473_);
lean_ctor_set(v___x_479_, 0, v_a_472_);
v___x_487_ = v___x_479_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_a_472_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_b_473_);
lean_ctor_set(v_reuseFailAlloc_488_, 2, v_tail_477_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
else
{
lean_dec(v_b_473_);
lean_dec_ref(v_a_472_);
return v_x_474_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9___redArg(lean_object* v_m_490_, lean_object* v_a_491_, lean_object* v_b_492_){
_start:
{
lean_object* v_size_493_; lean_object* v_buckets_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_537_; 
v_size_493_ = lean_ctor_get(v_m_490_, 0);
v_buckets_494_ = lean_ctor_get(v_m_490_, 1);
v_isSharedCheck_537_ = !lean_is_exclusive(v_m_490_);
if (v_isSharedCheck_537_ == 0)
{
v___x_496_ = v_m_490_;
v_isShared_497_ = v_isSharedCheck_537_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_buckets_494_);
lean_inc(v_size_493_);
lean_dec(v_m_490_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_537_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; uint64_t v___x_499_; uint64_t v___x_500_; uint64_t v___x_501_; uint64_t v_fold_502_; uint64_t v___x_503_; uint64_t v___x_504_; uint64_t v___x_505_; size_t v___x_506_; size_t v___x_507_; size_t v___x_508_; size_t v___x_509_; size_t v___x_510_; lean_object* v_bkt_511_; uint8_t v___x_512_; 
v___x_498_ = lean_array_get_size(v_buckets_494_);
v___x_499_ = l_Lean_ExprStructEq_hash(v_a_491_);
v___x_500_ = 32ULL;
v___x_501_ = lean_uint64_shift_right(v___x_499_, v___x_500_);
v_fold_502_ = lean_uint64_xor(v___x_499_, v___x_501_);
v___x_503_ = 16ULL;
v___x_504_ = lean_uint64_shift_right(v_fold_502_, v___x_503_);
v___x_505_ = lean_uint64_xor(v_fold_502_, v___x_504_);
v___x_506_ = lean_uint64_to_usize(v___x_505_);
v___x_507_ = lean_usize_of_nat(v___x_498_);
v___x_508_ = ((size_t)1ULL);
v___x_509_ = lean_usize_sub(v___x_507_, v___x_508_);
v___x_510_ = lean_usize_land(v___x_506_, v___x_509_);
v_bkt_511_ = lean_array_uget_borrowed(v_buckets_494_, v___x_510_);
v___x_512_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg(v_a_491_, v_bkt_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; lean_object* v_size_x27_514_; lean_object* v___x_515_; lean_object* v_buckets_x27_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_513_ = lean_unsigned_to_nat(1u);
v_size_x27_514_ = lean_nat_add(v_size_493_, v___x_513_);
lean_dec(v_size_493_);
lean_inc(v_bkt_511_);
v___x_515_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_515_, 0, v_a_491_);
lean_ctor_set(v___x_515_, 1, v_b_492_);
lean_ctor_set(v___x_515_, 2, v_bkt_511_);
v_buckets_x27_516_ = lean_array_uset(v_buckets_494_, v___x_510_, v___x_515_);
v___x_517_ = lean_unsigned_to_nat(4u);
v___x_518_ = lean_nat_mul(v_size_x27_514_, v___x_517_);
v___x_519_ = lean_unsigned_to_nat(3u);
v___x_520_ = lean_nat_div(v___x_518_, v___x_519_);
lean_dec(v___x_518_);
v___x_521_ = lean_array_get_size(v_buckets_x27_516_);
v___x_522_ = lean_nat_dec_le(v___x_520_, v___x_521_);
lean_dec(v___x_520_);
if (v___x_522_ == 0)
{
lean_object* v_val_523_; lean_object* v___x_525_; 
v_val_523_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15___redArg(v_buckets_x27_516_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v_val_523_);
lean_ctor_set(v___x_496_, 0, v_size_x27_514_);
v___x_525_ = v___x_496_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_size_x27_514_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_val_523_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
return v___x_525_;
}
}
else
{
lean_object* v___x_528_; 
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v_buckets_x27_516_);
lean_ctor_set(v___x_496_, 0, v_size_x27_514_);
v___x_528_ = v___x_496_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_size_x27_514_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_buckets_x27_516_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
else
{
lean_object* v___x_530_; lean_object* v_buckets_x27_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
lean_inc(v_bkt_511_);
v___x_530_ = lean_box(0);
v_buckets_x27_531_ = lean_array_uset(v_buckets_494_, v___x_510_, v___x_530_);
v___x_532_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16___redArg(v_a_491_, v_b_492_, v_bkt_511_);
v___x_533_ = lean_array_uset(v_buckets_x27_531_, v___x_510_, v___x_532_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v___x_533_);
v___x_535_ = v___x_496_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_size_493_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__2(lean_object* v_a_538_, lean_object* v_e_539_, lean_object* v_a_540_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_542_ = lean_st_ref_take(v_a_538_);
v___x_543_ = lean_box(0);
v___x_544_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9___redArg(v___x_542_, v_e_539_, v_a_540_);
v___x_545_ = lean_st_ref_put(v_a_538_, v___x_544_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__2___boxed(lean_object* v_a_546_, lean_object* v_e_547_, lean_object* v_a_548_, lean_object* v___y_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__2(v_a_546_, v_e_547_, v_a_548_);
lean_dec(v_a_546_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_551_, lean_object* v_x_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v___x_558_; uint8_t v_tag_559_; 
v___x_558_ = lean_apply_1(v_x_552_, lean_box(0));
v_tag_559_ = 0;
struct lean_results_1 _res = {v___x_558_, v_tag_559_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_560_, lean_object* v_x_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0(v_00_u03b1_560_, v_x_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
return v_res_567_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_573_ = l_Lean_maxRecDepthErrorMessage;
v___x_574_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
return v___x_574_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_575_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__3);
v___x_576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
return v___x_576_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_577_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__4);
v___x_578_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__2));
v___x_579_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
lean_ctor_set(v___x_579_, 1, v___x_577_);
return v___x_579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg(lean_object* v_ref_580_){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v_tag_584_; 
v___x_582_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___closed__5);
v___x_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_583_, 0, v_ref_580_);
lean_ctor_set(v___x_583_, 1, v___x_582_);
v_tag_584_ = 1;
struct lean_results_1 _res = {v___x_583_, v_tag_584_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg___boxed(lean_object* v_ref_585_, lean_object* v___y_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg(v_ref_585_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
return v_res_587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg(lean_object* v_x_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v___y_596_; lean_object* v_toCold_599_; lean_object* v_currRecDepth_600_; lean_object* v_ref_601_; uint16_t v_optionFlags_602_; uint8_t v_suppressElabErrors_603_; uint8_t v_checkDeprecated_604_; uint8_t v_isRecordingDeps_605_; lean_object* v_maxRecDepth_611_; lean_object* v___x_612_; uint8_t v___x_613_; 
v_toCold_599_ = lean_ctor_get(v___y_592_, 0);
v_currRecDepth_600_ = lean_ctor_get(v___y_592_, 1);
v_ref_601_ = lean_ctor_get(v___y_592_, 2);
v_optionFlags_602_ = lean_ctor_get_uint16(v___y_592_, sizeof(void*)*3);
v_suppressElabErrors_603_ = lean_ctor_get_uint8(v___y_592_, sizeof(void*)*3 + 2);
v_checkDeprecated_604_ = lean_ctor_get_uint8(v___y_592_, sizeof(void*)*3 + 3);
v_isRecordingDeps_605_ = lean_ctor_get_uint8(v___y_592_, sizeof(void*)*3 + 4);
v_maxRecDepth_611_ = lean_ctor_get(v_toCold_599_, 3);
v___x_612_ = lean_unsigned_to_nat(0u);
v___x_613_ = lean_nat_dec_eq(v_maxRecDepth_611_, v___x_612_);
if (v___x_613_ == 0)
{
uint8_t v___x_614_; 
v___x_614_ = lean_nat_dec_eq(v_currRecDepth_600_, v_maxRecDepth_611_);
if (v___x_614_ == 0)
{
goto v___jp_606_;
}
else
{
lean_object* v___x_615_; 
lean_dec_ref(v_x_588_);
lean_inc(v_ref_601_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg(v_ref_601_);
v___x_615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_615_, 0, _res.v0);
}
v___y_596_ = v___x_615_;
goto v___jp_595_;
}
}
else
{
goto v___jp_606_;
}
v___jp_595_:
{
if (lean_ptr_tag(v___y_596_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_596_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_596_);
lean_dec_ref(v___y_596_);
return _res;
}
else
{
lean_object* v_a_597_; uint8_t v_tag_598_; 
v_a_597_ = lean_ctor_get(v___y_596_, 0);
lean_inc(v_a_597_);
lean_dec_ref_known(v___y_596_, 1);
v_tag_598_ = 1;
struct lean_results_1 _res = {v_a_597_, v_tag_598_};
return _res;
}
}
v___jp_606_:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; 
v___x_607_ = lean_unsigned_to_nat(1u);
v___x_608_ = lean_nat_add(v_currRecDepth_600_, v___x_607_);
lean_inc(v_ref_601_);
lean_inc_ref(v_toCold_599_);
v___x_609_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_609_, 0, v_toCold_599_);
lean_ctor_set(v___x_609_, 1, v___x_608_);
lean_ctor_set(v___x_609_, 2, v_ref_601_);
lean_ctor_set_uint16(v___x_609_, sizeof(void*)*3, v_optionFlags_602_);
lean_ctor_set_uint8(v___x_609_, sizeof(void*)*3 + 2, v_suppressElabErrors_603_);
lean_ctor_set_uint8(v___x_609_, sizeof(void*)*3 + 3, v_checkDeprecated_604_);
lean_ctor_set_uint8(v___x_609_, sizeof(void*)*3 + 4, v_isRecordingDeps_605_);
lean_inc(v___y_593_);
lean_inc(v___y_591_);
lean_inc_ref(v___y_590_);
lean_inc(v___y_589_);
v___x_610_ = lean_apply_6(v_x_588_, v___y_589_, v___y_590_, v___y_591_, v___x_609_, v___y_593_, lean_box(0));
v___y_596_ = v___x_610_;
goto v___jp_595_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg___boxed(lean_object* v_x_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
lean_object* v_res_623_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg(v_x_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v_res_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_623_, 0, _res.v0);
}
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_624_, lean_object* v_x_625_){
_start:
{
if (!lean_is_scalar(v_x_625_))
{
lean_object* v_key_627_; lean_object* v_value_628_; lean_object* v_tail_629_; uint8_t v___x_630_; 
v_key_627_ = lean_ctor_get(v_x_625_, 0);
v_value_628_ = lean_ctor_get(v_x_625_, 1);
v_tail_629_ = lean_ctor_get(v_x_625_, 2);
v___x_630_ = l_Lean_ExprStructEq_beq(v_key_627_, v_a_624_);
if (v___x_630_ == 0)
{
v_x_625_ = v_tail_629_;
goto _start;
}
else
{
lean_object* v___x_632_; 
lean_inc(v_value_628_);
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v_value_628_);
return v___x_632_;
}
}
else
{
lean_object* v___x_626_; 
v___x_626_ = lean_box(0);
return v___x_626_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_633_, lean_object* v_x_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg(v_a_633_, v_x_634_);
lean_dec(v_x_634_);
lean_dec_ref(v_a_633_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg(lean_object* v_m_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_buckets_638_; lean_object* v___x_639_; uint64_t v___x_640_; uint64_t v___x_641_; uint64_t v___x_642_; uint64_t v_fold_643_; uint64_t v___x_644_; uint64_t v___x_645_; uint64_t v___x_646_; size_t v___x_647_; size_t v___x_648_; size_t v___x_649_; size_t v___x_650_; size_t v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v_buckets_638_ = lean_ctor_get(v_m_636_, 1);
v___x_639_ = lean_array_get_size(v_buckets_638_);
v___x_640_ = l_Lean_ExprStructEq_hash(v_a_637_);
v___x_641_ = 32ULL;
v___x_642_ = lean_uint64_shift_right(v___x_640_, v___x_641_);
v_fold_643_ = lean_uint64_xor(v___x_640_, v___x_642_);
v___x_644_ = 16ULL;
v___x_645_ = lean_uint64_shift_right(v_fold_643_, v___x_644_);
v___x_646_ = lean_uint64_xor(v_fold_643_, v___x_645_);
v___x_647_ = lean_uint64_to_usize(v___x_646_);
v___x_648_ = lean_usize_of_nat(v___x_639_);
v___x_649_ = ((size_t)1ULL);
v___x_650_ = lean_usize_sub(v___x_648_, v___x_649_);
v___x_651_ = lean_usize_land(v___x_647_, v___x_650_);
v___x_652_ = lean_array_uget_borrowed(v_buckets_638_, v___x_651_);
v___x_653_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg(v_a_637_, v___x_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg(v_m_654_, v_a_655_);
lean_dec_ref(v_a_655_);
lean_dec_ref(v_m_654_);
return v_res_656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0(lean_object* v_k_657_, lean_object* v___y_658_, lean_object* v_b_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v___x_665_; 
lean_inc(v___y_663_);
lean_inc_ref(v___y_662_);
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
lean_inc(v___y_658_);
v___x_665_ = lean_apply_7(v_k_657_, v_b_659_, v___y_658_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_665_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_665_);
lean_dec_ref(v___x_665_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed(lean_object* v_k_666_, lean_object* v___y_667_, lean_object* v_b_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0(v_k_666_, v___y_667_, v_b_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec(v___y_667_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg(lean_object* v_name_675_, uint8_t v_bi_676_, lean_object* v_type_677_, lean_object* v_k_678_, uint8_t v_kind_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
lean_object* v___f_686_; lean_object* v___y_687_; uint8_t v___y_688_; 
lean_inc(v___y_680_);
v___f_686_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_686_, 0, v_k_678_);
lean_closure_set(v___f_686_, 1, v___y_680_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_675_, v_bi_676_, v_type_677_, v___f_686_, v_kind_679_, v___y_681_, v___y_682_, v___y_683_, v___y_684_);
v___y_687_ = _res.v0;
v___y_688_ = _res.v1;
}
if (v___y_688_ == 0)
{
struct lean_results_1 _res = {v___y_687_, v___y_688_};
return _res;
}
else
{
uint8_t v_tag_689_; 
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_687_, v_tag_689_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___boxed(lean_object* v_name_690_, lean_object* v_bi_691_, lean_object* v_type_692_, lean_object* v_k_693_, lean_object* v_kind_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_){
_start:
{
uint8_t v_bi_boxed_701_; uint8_t v_kind_boxed_702_; lean_object* v_res_703_; 
v_bi_boxed_701_ = lean_unbox(v_bi_691_);
v_kind_boxed_702_ = lean_unbox(v_kind_694_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg(v_name_690_, v_bi_boxed_701_, v_type_692_, v_k_693_, v_kind_boxed_702_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___y_695_);
return v_res_703_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__2(lean_object* v___x_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
uint8_t v_tag_710_; 
v_tag_710_ = 0;
struct lean_results_1 _res = {v___x_704_, v_tag_710_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__2___boxed(lean_object* v___x_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_){
_start:
{
lean_object* v_res_717_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__2(v___x_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
v_res_717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_717_, 0, _res.v0);
}
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
return v_res_717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg(lean_object* v_name_718_, lean_object* v_type_719_, lean_object* v_val_720_, lean_object* v_k_721_, uint8_t v_nondep_722_, uint8_t v_kind_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v___f_730_; lean_object* v___y_731_; uint8_t v___y_732_; 
lean_inc(v___y_724_);
v___f_730_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_730_, 0, v_k_721_);
lean_closure_set(v___f_730_, 1, v___y_724_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_718_, v_type_719_, v_val_720_, v___f_730_, v_nondep_722_, v_kind_723_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
if (v___y_732_ == 0)
{
struct lean_results_1 _res = {v___y_731_, v___y_732_};
return _res;
}
else
{
uint8_t v_tag_733_; 
v_tag_733_ = 1;
struct lean_results_1 _res = {v___y_731_, v_tag_733_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg___boxed(lean_object* v_name_734_, lean_object* v_type_735_, lean_object* v_val_736_, lean_object* v_k_737_, lean_object* v_nondep_738_, lean_object* v_kind_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
uint8_t v_nondep_boxed_746_; uint8_t v_kind_boxed_747_; lean_object* v_res_748_; 
v_nondep_boxed_746_ = lean_unbox(v_nondep_738_);
v_kind_boxed_747_ = lean_unbox(v_kind_739_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg(v_name_734_, v_type_735_, v_val_736_, v_k_737_, v_nondep_boxed_746_, v_kind_boxed_747_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
lean_dec(v___y_740_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___lam__0___boxed(lean_object* v_fvars_749_, lean_object* v_pre_750_, lean_object* v_post_751_, lean_object* v_usedLetOnly_752_, lean_object* v_skipConstInApp_753_, lean_object* v_skipInstances_754_, lean_object* v_body_755_, lean_object* v_x_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
uint8_t v_usedLetOnly_boxed_763_; uint8_t v_skipConstInApp_boxed_764_; uint8_t v_skipInstances_boxed_765_; lean_object* v_res_766_; 
v_usedLetOnly_boxed_763_ = lean_unbox(v_usedLetOnly_752_);
v_skipConstInApp_boxed_764_ = lean_unbox(v_skipConstInApp_753_);
v_skipInstances_boxed_765_ = lean_unbox(v_skipInstances_754_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___lam__0(v_fvars_749_, v_pre_750_, v_post_751_, v_usedLetOnly_boxed_763_, v_skipConstInApp_boxed_764_, v_skipInstances_boxed_765_, v_body_755_, v_x_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v___y_761_);
lean_dec_ref(v___y_760_);
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec(v___y_757_);
return v_res_766_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__2(lean_object* v_pre_768_, lean_object* v_post_769_, uint8_t v_usedLetOnly_770_, uint8_t v_skipConstInApp_771_, uint8_t v_skipInstances_772_, size_t v_sz_773_, size_t v_i_774_, lean_object* v_bs_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
uint8_t v___x_782_; 
v___x_782_ = lean_usize_dec_lt(v_i_774_, v_sz_773_);
if (v___x_782_ == 0)
{
uint8_t v_tag_783_; 
lean_dec_ref(v_post_769_);
lean_dec_ref(v_pre_768_);
v_tag_783_ = 0;
struct lean_results_1 _res = {v_bs_775_, v_tag_783_};
return _res;
}
else
{
lean_object* v_v_784_; lean_object* v___x_785_; lean_object* v_bs_x27_786_; lean_object* v___y_787_; uint8_t v___y_788_; 
v_v_784_ = lean_array_uget(v_bs_775_, v_i_774_);
v___x_785_ = lean_unsigned_to_nat(0u);
v_bs_x27_786_ = lean_array_uset(v_bs_775_, v_i_774_, v___x_785_);
lean_inc_ref(v_post_769_);
lean_inc_ref(v_pre_768_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_768_, v_post_769_, v_usedLetOnly_770_, v_skipConstInApp_771_, v_skipInstances_772_, v_v_784_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
if (v___y_788_ == 0)
{
size_t v___x_789_; size_t v___x_790_; lean_object* v___x_791_; 
v___x_789_ = ((size_t)1ULL);
v___x_790_ = lean_usize_add(v_i_774_, v___x_789_);
v___x_791_ = lean_array_uset(v_bs_x27_786_, v_i_774_, v___y_787_);
v_i_774_ = v___x_790_;
v_bs_775_ = v___x_791_;
goto _start;
}
else
{
uint8_t v_tag_794_; 
lean_dec_ref(v_bs_x27_786_);
lean_dec_ref(v_post_769_);
lean_dec_ref(v_pre_768_);
v_tag_794_ = 1;
struct lean_results_1 _res = {v___y_787_, v_tag_794_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(lean_object* v_pre_795_, lean_object* v_post_796_, uint8_t v_usedLetOnly_797_, uint8_t v_skipConstInApp_798_, uint8_t v_skipInstances_799_, lean_object* v_e_800_, lean_object* v_a_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
lean_object* v___x_807_; 
lean_inc_ref(v_post_796_);
lean_inc(v___y_805_);
lean_inc_ref(v___y_804_);
lean_inc(v___y_803_);
lean_inc_ref(v___y_802_);
lean_inc_ref(v_e_800_);
v___x_807_ = lean_apply_6(v_post_796_, v_e_800_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, lean_box(0));
if (lean_ptr_tag(v___x_807_) == 0)
{
lean_object* v_a_808_; 
v_a_808_ = lean_ctor_get(v___x_807_, 0);
lean_inc(v_a_808_);
lean_dec_ref_known(v___x_807_, 1);
switch(lean_obj_tag(v_a_808_))
{
case 0:
{
lean_object* v_e_809_; uint8_t v_tag_810_; 
lean_dec_ref(v_e_800_);
lean_dec_ref(v_post_796_);
lean_dec_ref(v_pre_795_);
v_e_809_ = lean_ctor_get(v_a_808_, 0);
lean_inc_ref(v_e_809_);
lean_dec_ref_known(v_a_808_, 1);
v_tag_810_ = 0;
struct lean_results_1 _res = {v_e_809_, v_tag_810_};
return _res;
}
case 1:
{
lean_object* v_e_811_; 
lean_dec_ref(v_e_800_);
v_e_811_ = lean_ctor_get(v_a_808_, 0);
lean_inc_ref(v_e_811_);
lean_dec_ref_known(v_a_808_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_795_, v_post_796_, v_usedLetOnly_797_, v_skipConstInApp_798_, v_skipInstances_799_, v_e_811_, v_a_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
}
case 2:
{
lean_object* v_e_x3f_814_; 
lean_dec_ref(v_post_796_);
lean_dec_ref(v_pre_795_);
v_e_x3f_814_ = lean_ctor_get(v_a_808_, 0);
lean_inc(v_e_x3f_814_);
lean_dec_ref_known(v_a_808_, 1);
if (!lean_is_scalar(v_e_x3f_814_))
{
lean_object* v_val_816_; uint8_t v_tag_817_; 
lean_dec_ref(v_e_800_);
v_val_816_ = lean_ctor_get(v_e_x3f_814_, 0);
lean_inc(v_val_816_);
lean_dec_ref_known(v_e_x3f_814_, 1);
v_tag_817_ = 0;
struct lean_results_1 _res = {v_val_816_, v_tag_817_};
return _res;
}
else
{
uint8_t v_tag_815_; 
v_tag_815_ = 0;
struct lean_results_1 _res = {v_e_800_, v_tag_815_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_818_; uint8_t v_tag_819_; 
lean_dec_ref(v_e_800_);
lean_dec_ref(v_post_796_);
lean_dec_ref(v_pre_795_);
v_a_818_ = lean_ctor_get(v___x_807_, 0);
lean_inc(v_a_818_);
lean_dec_ref_known(v___x_807_, 1);
v_tag_819_ = 1;
struct lean_results_1 _res = {v_a_818_, v_tag_819_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_pre_820_, lean_object* v_post_821_, uint8_t v_usedLetOnly_822_, uint8_t v_skipConstInApp_823_, uint8_t v_skipInstances_824_, lean_object* v___x_825_, lean_object* v___y_826_, lean_object* v_b_827_, lean_object* v_a_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v___y_834_; uint8_t v___y_835_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_820_, v_post_821_, v_usedLetOnly_822_, v_skipConstInApp_823_, v_skipInstances_824_, v___x_825_, v___y_826_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
v___y_834_ = _res.v0;
v___y_835_ = _res.v1;
}
if (v___y_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; uint8_t v_tag_838_; 
v___x_836_ = lean_array_fset(v_b_827_, v_a_828_, v___y_834_);
v___x_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
v_tag_838_ = 0;
struct lean_results_1 _res = {v___x_837_, v_tag_838_};
return _res;
}
else
{
uint8_t v_tag_839_; 
lean_dec_ref(v_b_827_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_834_, v_tag_839_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object* v_pre_840_, lean_object* v_post_841_, lean_object* v_usedLetOnly_842_, lean_object* v_skipConstInApp_843_, lean_object* v_skipInstances_844_, lean_object* v___x_845_, lean_object* v___y_846_, lean_object* v_b_847_, lean_object* v_a_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_){
_start:
{
uint8_t v_usedLetOnly_boxed_854_; uint8_t v_skipConstInApp_boxed_855_; uint8_t v_skipInstances_boxed_856_; lean_object* v_res_857_; 
v_usedLetOnly_boxed_854_ = lean_unbox(v_usedLetOnly_842_);
v_skipConstInApp_boxed_855_ = lean_unbox(v_skipConstInApp_843_);
v_skipInstances_boxed_856_ = lean_unbox(v_skipInstances_844_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0(v_pre_840_, v_post_841_, v_usedLetOnly_boxed_854_, v_skipConstInApp_boxed_855_, v_skipInstances_boxed_856_, v___x_845_, v___y_846_, v_b_847_, v_a_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
v_res_857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_857_, 0, _res.v0);
}
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v_a_848_);
lean_dec(v___y_846_);
return v_res_857_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg(lean_object* v_upperBound_858_, lean_object* v___x_859_, lean_object* v_pre_860_, lean_object* v_post_861_, uint8_t v_usedLetOnly_862_, uint8_t v_skipConstInApp_863_, uint8_t v_skipInstances_864_, lean_object* v_a_865_, lean_object* v_b_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v___y_874_; uint8_t v___x_886_; 
v___x_886_ = lean_nat_dec_lt(v_a_865_, v_upperBound_858_);
if (v___x_886_ == 0)
{
uint8_t v_tag_887_; 
lean_dec(v_a_865_);
lean_dec_ref(v_post_861_);
lean_dec_ref(v_pre_860_);
v_tag_887_ = 0;
struct lean_results_1 _res = {v_b_866_, v_tag_887_};
return _res;
}
else
{
lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v___x_888_ = lean_array_fget_borrowed(v_b_866_, v_a_865_);
v___x_889_ = lean_array_get_size(v___x_859_);
v___x_890_ = lean_nat_dec_lt(v_a_865_, v___x_889_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___f_894_; 
lean_inc(v___x_888_);
v___x_891_ = lean_box(v_usedLetOnly_862_);
v___x_892_ = lean_box(v_skipConstInApp_863_);
v___x_893_ = lean_box(v_skipInstances_864_);
lean_inc(v_a_865_);
lean_inc(v___y_867_);
lean_inc_ref(v_post_861_);
lean_inc_ref(v_pre_860_);
v___f_894_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_894_, 0, v_pre_860_);
lean_closure_set(v___f_894_, 1, v_post_861_);
lean_closure_set(v___f_894_, 2, v___x_891_);
lean_closure_set(v___f_894_, 3, v___x_892_);
lean_closure_set(v___f_894_, 4, v___x_893_);
lean_closure_set(v___f_894_, 5, v___x_888_);
lean_closure_set(v___f_894_, 6, v___y_867_);
lean_closure_set(v___f_894_, 7, v_b_866_);
lean_closure_set(v___f_894_, 8, v_a_865_);
v___y_874_ = v___f_894_;
goto v___jp_873_;
}
else
{
lean_object* v___x_895_; uint8_t v_isInstance_896_; 
v___x_895_ = lean_array_fget_borrowed(v___x_859_, v_a_865_);
v_isInstance_896_ = lean_ctor_get_uint8(v___x_895_, sizeof(void*)*1 + 4);
if (v_isInstance_896_ == 0)
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___f_900_; 
lean_inc(v___x_888_);
v___x_897_ = lean_box(v_usedLetOnly_862_);
v___x_898_ = lean_box(v_skipConstInApp_863_);
v___x_899_ = lean_box(v_skipInstances_864_);
lean_inc(v_a_865_);
lean_inc(v___y_867_);
lean_inc_ref(v_post_861_);
lean_inc_ref(v_pre_860_);
v___f_900_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_900_, 0, v_pre_860_);
lean_closure_set(v___f_900_, 1, v_post_861_);
lean_closure_set(v___f_900_, 2, v___x_897_);
lean_closure_set(v___f_900_, 3, v___x_898_);
lean_closure_set(v___f_900_, 4, v___x_899_);
lean_closure_set(v___f_900_, 5, v___x_888_);
lean_closure_set(v___f_900_, 6, v___y_867_);
lean_closure_set(v___f_900_, 7, v_b_866_);
lean_closure_set(v___f_900_, 8, v_a_865_);
v___y_874_ = v___f_900_;
goto v___jp_873_;
}
else
{
lean_object* v___x_901_; lean_object* v___f_902_; 
v___x_901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_901_, 0, v_b_866_);
v___f_902_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_902_, 0, v___x_901_);
v___y_874_ = v___f_902_;
goto v___jp_873_;
}
}
}
v___jp_873_:
{
lean_object* v___x_875_; 
lean_inc(v___y_871_);
lean_inc_ref(v___y_870_);
lean_inc(v___y_869_);
lean_inc_ref(v___y_868_);
v___x_875_ = lean_apply_5(v___y_874_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, lean_box(0));
if (lean_ptr_tag(v___x_875_) == 0)
{
lean_object* v_a_876_; 
v_a_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_a_876_);
lean_dec_ref_known(v___x_875_, 1);
if (lean_obj_tag(v_a_876_) == 0)
{
lean_object* v_a_877_; uint8_t v_tag_878_; 
lean_dec(v_a_865_);
lean_dec_ref(v_post_861_);
lean_dec_ref(v_pre_860_);
v_a_877_ = lean_ctor_get(v_a_876_, 0);
lean_inc(v_a_877_);
lean_dec_ref_known(v_a_876_, 1);
v_tag_878_ = 0;
struct lean_results_1 _res = {v_a_877_, v_tag_878_};
return _res;
}
else
{
lean_object* v_a_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
v_a_879_ = lean_ctor_get(v_a_876_, 0);
lean_inc(v_a_879_);
lean_dec_ref_known(v_a_876_, 1);
v___x_880_ = lean_unsigned_to_nat(1u);
v___x_881_ = lean_nat_add(v_a_865_, v___x_880_);
lean_dec(v_a_865_);
v_a_865_ = v___x_881_;
v_b_866_ = v_a_879_;
goto _start;
}
}
else
{
lean_object* v_a_884_; uint8_t v_tag_885_; 
lean_dec(v_a_865_);
lean_dec_ref(v_post_861_);
lean_dec_ref(v_pre_860_);
v_a_884_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_875_, 1);
v_tag_885_ = 1;
struct lean_results_1 _res = {v_a_884_, v_tag_885_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___lam__0(lean_object* v_fvars_905_, lean_object* v_pre_906_, lean_object* v_post_907_, uint8_t v_usedLetOnly_908_, uint8_t v_skipConstInApp_909_, uint8_t v_skipInstances_910_, lean_object* v_body_911_, lean_object* v_x_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = lean_array_push(v_fvars_905_, v_x_912_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6(v_pre_906_, v_post_907_, v_usedLetOnly_908_, v_skipConstInApp_909_, v_skipInstances_910_, v___x_919_, v_body_911_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___lam__0___boxed(lean_object* v_fvars_922_, lean_object* v_pre_923_, lean_object* v_post_924_, lean_object* v_usedLetOnly_925_, lean_object* v_skipConstInApp_926_, lean_object* v_skipInstances_927_, lean_object* v_body_928_, lean_object* v_x_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
uint8_t v_usedLetOnly_boxed_936_; uint8_t v_skipConstInApp_boxed_937_; uint8_t v_skipInstances_boxed_938_; lean_object* v_res_939_; 
v_usedLetOnly_boxed_936_ = lean_unbox(v_usedLetOnly_925_);
v_skipConstInApp_boxed_937_ = lean_unbox(v_skipConstInApp_926_);
v_skipInstances_boxed_938_ = lean_unbox(v_skipInstances_927_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___lam__0(v_fvars_922_, v_pre_923_, v_post_924_, v_usedLetOnly_boxed_936_, v_skipConstInApp_boxed_937_, v_skipInstances_boxed_938_, v_body_928_, v_x_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec(v___y_930_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6(lean_object* v_pre_940_, lean_object* v_post_941_, uint8_t v_usedLetOnly_942_, uint8_t v_skipConstInApp_943_, uint8_t v_skipInstances_944_, lean_object* v_fvars_945_, lean_object* v_e_946_, lean_object* v_a_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
if (lean_ptr_tag(v_e_946_) == 6)
{
lean_object* v_binderName_953_; lean_object* v_binderType_954_; lean_object* v_body_955_; uint8_t v_binderInfo_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___f_960_; lean_object* v___x_961_; lean_object* v___y_962_; uint8_t v___y_963_; 
v_binderName_953_ = lean_ctor_get(v_e_946_, 0);
lean_inc(v_binderName_953_);
v_binderType_954_ = lean_ctor_get(v_e_946_, 1);
lean_inc_ref(v_binderType_954_);
v_body_955_ = lean_ctor_get(v_e_946_, 2);
lean_inc_ref(v_body_955_);
v_binderInfo_956_ = lean_ctor_get_uint8(v_e_946_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_946_, 3);
v___x_957_ = lean_box(v_usedLetOnly_942_);
v___x_958_ = lean_box(v_skipConstInApp_943_);
v___x_959_ = lean_box(v_skipInstances_944_);
lean_inc_ref(v_post_941_);
lean_inc_ref(v_pre_940_);
lean_inc_ref(v_fvars_945_);
v___f_960_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___lam__0___boxed), 14, 7);
lean_closure_set(v___f_960_, 0, v_fvars_945_);
lean_closure_set(v___f_960_, 1, v_pre_940_);
lean_closure_set(v___f_960_, 2, v_post_941_);
lean_closure_set(v___f_960_, 3, v___x_957_);
lean_closure_set(v___f_960_, 4, v___x_958_);
lean_closure_set(v___f_960_, 5, v___x_959_);
lean_closure_set(v___f_960_, 6, v_body_955_);
v___x_961_ = lean_expr_instantiate_rev(v_binderType_954_, v_fvars_945_);
lean_dec_ref(v_fvars_945_);
lean_dec_ref(v_binderType_954_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_940_, v_post_941_, v_usedLetOnly_942_, v_skipConstInApp_943_, v_skipInstances_944_, v___x_961_, v_a_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
uint8_t v___x_964_; 
v___x_964_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg(v_binderName_953_, v_binderInfo_956_, v___y_962_, v___f_960_, v___x_964_, v_a_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_);
}
else
{
lean_dec_ref(v___f_960_);
lean_dec(v_binderName_953_);
struct lean_results_1 _res = {v___y_962_, v___y_963_};
return _res;
}
}
else
{
lean_object* v___x_967_; lean_object* v___y_968_; uint8_t v___y_969_; 
v___x_967_ = lean_expr_instantiate_rev(v_e_946_, v_fvars_945_);
lean_dec_ref(v_e_946_);
lean_inc_ref(v_post_941_);
lean_inc_ref(v_pre_940_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_940_, v_post_941_, v_usedLetOnly_942_, v_skipConstInApp_943_, v_skipInstances_944_, v___x_967_, v_a_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_);
v___y_968_ = _res.v0;
v___y_969_ = _res.v1;
}
if (v___y_969_ == 0)
{
uint8_t v___x_970_; uint8_t v___x_971_; uint8_t v___x_972_; lean_object* v___y_973_; uint8_t v___y_974_; 
v___x_970_ = 0;
v___x_971_ = 1;
v___x_972_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_945_, v___y_968_, v___x_970_, v_usedLetOnly_942_, v___x_970_, v___x_971_, v___x_972_, v___y_948_, v___y_949_, v___y_950_, v___y_951_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
lean_dec_ref(v_fvars_945_);
if (v___y_974_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_940_, v_post_941_, v_usedLetOnly_942_, v_skipConstInApp_943_, v_skipInstances_944_, v___y_973_, v_a_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_);
}
else
{
lean_dec_ref(v_post_941_);
lean_dec_ref(v_pre_940_);
struct lean_results_1 _res = {v___y_973_, v___y_974_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_945_);
lean_dec_ref(v_post_941_);
lean_dec_ref(v_pre_940_);
struct lean_results_1 _res = {v___y_968_, v___y_969_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___lam__0(lean_object* v_fvars_977_, lean_object* v_pre_978_, lean_object* v_post_979_, uint8_t v_usedLetOnly_980_, uint8_t v_skipConstInApp_981_, uint8_t v_skipInstances_982_, lean_object* v_body_983_, lean_object* v_x_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = lean_array_push(v_fvars_977_, v_x_984_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7(v_pre_978_, v_post_979_, v_usedLetOnly_980_, v_skipConstInApp_981_, v_skipInstances_982_, v___x_991_, v_body_983_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___lam__0___boxed(lean_object* v_fvars_994_, lean_object* v_pre_995_, lean_object* v_post_996_, lean_object* v_usedLetOnly_997_, lean_object* v_skipConstInApp_998_, lean_object* v_skipInstances_999_, lean_object* v_body_1000_, lean_object* v_x_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
uint8_t v_usedLetOnly_boxed_1008_; uint8_t v_skipConstInApp_boxed_1009_; uint8_t v_skipInstances_boxed_1010_; lean_object* v_res_1011_; 
v_usedLetOnly_boxed_1008_ = lean_unbox(v_usedLetOnly_997_);
v_skipConstInApp_boxed_1009_ = lean_unbox(v_skipConstInApp_998_);
v_skipInstances_boxed_1010_ = lean_unbox(v_skipInstances_999_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___lam__0(v_fvars_994_, v_pre_995_, v_post_996_, v_usedLetOnly_boxed_1008_, v_skipConstInApp_boxed_1009_, v_skipInstances_boxed_1010_, v_body_1000_, v_x_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
return v_res_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7(lean_object* v_pre_1012_, lean_object* v_post_1013_, uint8_t v_usedLetOnly_1014_, uint8_t v_skipConstInApp_1015_, uint8_t v_skipInstances_1016_, lean_object* v_fvars_1017_, lean_object* v_e_1018_, lean_object* v_a_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_){
_start:
{
if (lean_ptr_tag(v_e_1018_) == 8)
{
lean_object* v_declName_1025_; lean_object* v_type_1026_; lean_object* v_value_1027_; lean_object* v_body_1028_; uint8_t v_nondep_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___f_1033_; lean_object* v___x_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_declName_1025_ = lean_ctor_get(v_e_1018_, 0);
lean_inc(v_declName_1025_);
v_type_1026_ = lean_ctor_get(v_e_1018_, 1);
lean_inc_ref(v_type_1026_);
v_value_1027_ = lean_ctor_get(v_e_1018_, 2);
lean_inc_ref(v_value_1027_);
v_body_1028_ = lean_ctor_get(v_e_1018_, 3);
lean_inc_ref(v_body_1028_);
v_nondep_1029_ = lean_ctor_get_uint8(v_e_1018_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1018_, 4);
v___x_1030_ = lean_box(v_usedLetOnly_1014_);
v___x_1031_ = lean_box(v_skipConstInApp_1015_);
v___x_1032_ = lean_box(v_skipInstances_1016_);
lean_inc_ref_n(v_post_1013_, 2);
lean_inc_ref_n(v_pre_1012_, 2);
lean_inc_ref(v_fvars_1017_);
v___f_1033_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1033_, 0, v_fvars_1017_);
lean_closure_set(v___f_1033_, 1, v_pre_1012_);
lean_closure_set(v___f_1033_, 2, v_post_1013_);
lean_closure_set(v___f_1033_, 3, v___x_1030_);
lean_closure_set(v___f_1033_, 4, v___x_1031_);
lean_closure_set(v___f_1033_, 5, v___x_1032_);
lean_closure_set(v___f_1033_, 6, v_body_1028_);
v___x_1034_ = lean_expr_instantiate_rev(v_type_1026_, v_fvars_1017_);
lean_dec_ref(v_type_1026_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1012_, v_post_1013_, v_usedLetOnly_1014_, v_skipConstInApp_1015_, v_skipInstances_1016_, v___x_1034_, v_a_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v___x_1037_ = lean_expr_instantiate_rev(v_value_1027_, v_fvars_1017_);
lean_dec_ref(v_fvars_1017_);
lean_dec_ref(v_value_1027_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1012_, v_post_1013_, v_usedLetOnly_1014_, v_skipConstInApp_1015_, v_skipInstances_1016_, v___x_1037_, v_a_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
uint8_t v___x_1040_; 
v___x_1040_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg(v_declName_1025_, v___y_1035_, v___y_1038_, v___f_1033_, v_nondep_1029_, v___x_1040_, v_a_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
}
else
{
lean_dec(v___y_1035_);
lean_dec_ref(v___f_1033_);
lean_dec(v_declName_1025_);
struct lean_results_1 _res = {v___y_1038_, v___y_1039_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1033_);
lean_dec_ref(v_value_1027_);
lean_dec(v_declName_1025_);
lean_dec_ref(v_fvars_1017_);
lean_dec_ref(v_post_1013_);
lean_dec_ref(v_pre_1012_);
struct lean_results_1 _res = {v___y_1035_, v___y_1036_};
return _res;
}
}
else
{
lean_object* v___x_1043_; lean_object* v___y_1044_; uint8_t v___y_1045_; 
v___x_1043_ = lean_expr_instantiate_rev(v_e_1018_, v_fvars_1017_);
lean_dec_ref(v_e_1018_);
lean_inc_ref(v_post_1013_);
lean_inc_ref(v_pre_1012_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1012_, v_post_1013_, v_usedLetOnly_1014_, v_skipConstInApp_1015_, v_skipInstances_1016_, v___x_1043_, v_a_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
uint8_t v___x_1046_; uint8_t v___x_1047_; lean_object* v___y_1048_; uint8_t v___y_1049_; 
v___x_1046_ = 0;
v___x_1047_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_1017_, v___y_1044_, v_usedLetOnly_1014_, v___x_1046_, v___x_1047_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
lean_dec_ref(v_fvars_1017_);
if (v___y_1049_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1012_, v_post_1013_, v_usedLetOnly_1014_, v_skipConstInApp_1015_, v_skipInstances_1016_, v___y_1048_, v_a_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
}
else
{
lean_dec_ref(v_post_1013_);
lean_dec_ref(v_pre_1012_);
struct lean_results_1 _res = {v___y_1048_, v___y_1049_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1017_);
lean_dec_ref(v_post_1013_);
lean_dec_ref(v_pre_1012_);
struct lean_results_1 _res = {v___y_1044_, v___y_1045_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1(uint8_t v_skipInstances_1052_, lean_object* v_pre_1053_, lean_object* v_post_1054_, uint8_t v_usedLetOnly_1055_, uint8_t v_skipConstInApp_1056_, lean_object* v___x_1057_, lean_object* v_e_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v___y_1066_; lean_object* v_f_1067_; lean_object* v___y_1068_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1057_, v___y_1062_, v___y_1063_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
lean_object* v___x_1091_; 
lean_dec(v___y_1089_);
lean_inc_ref(v_pre_1053_);
lean_inc(v___y_1063_);
lean_inc_ref(v___y_1062_);
lean_inc(v___y_1061_);
lean_inc_ref(v___y_1060_);
lean_inc_ref(v_e_1058_);
v___x_1091_ = lean_apply_6(v_pre_1053_, v_e_1058_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, lean_box(0));
if (lean_ptr_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v_f_1100_; lean_object* v_args_1101_; lean_object* v___y_1102_; lean_object* v___y_1105_; 
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_a_1092_);
lean_dec_ref_known(v___x_1091_, 1);
switch(lean_obj_tag(v_a_1092_))
{
case 0:
{
lean_object* v_e_1147_; uint8_t v_tag_1148_; 
lean_dec_ref(v_e_1058_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
v_e_1147_ = lean_ctor_get(v_a_1092_, 0);
lean_inc_ref(v_e_1147_);
lean_dec_ref_known(v_a_1092_, 1);
v_tag_1148_ = 0;
struct lean_results_1 _res = {v_e_1147_, v_tag_1148_};
return _res;
}
case 1:
{
lean_object* v_e_1149_; 
lean_dec_ref(v_e_1058_);
v_e_1149_ = lean_ctor_get(v_a_1092_, 0);
lean_inc_ref(v_e_1149_);
lean_dec_ref_known(v_a_1092_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v_e_1149_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
case 2:
{
lean_object* v_e_x3f_1152_; 
v_e_x3f_1152_ = lean_ctor_get(v_a_1092_, 0);
lean_inc(v_e_x3f_1152_);
lean_dec_ref_known(v_a_1092_, 1);
if (!lean_is_scalar(v_e_x3f_1152_))
{
lean_object* v_val_1153_; 
lean_dec_ref(v_e_1058_);
v_val_1153_ = lean_ctor_get(v_e_x3f_1152_, 0);
lean_inc(v_val_1153_);
lean_dec_ref_known(v_e_x3f_1152_, 1);
v___y_1105_ = v_val_1153_;
goto v___jp_1104_;
}
else
{
v___y_1105_ = v_e_1058_;
goto v___jp_1104_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1093_:
{
lean_object* v___y_1097_; uint8_t v___y_1098_; 
lean_inc_ref(v_post_1054_);
lean_inc_ref(v_pre_1053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___y_1094_, v___y_1096_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
v___y_1066_ = v___y_1095_;
v_f_1067_ = v___y_1097_;
v___y_1068_ = v___y_1096_;
goto v___jp_1065_;
}
else
{
lean_dec_ref(v___y_1095_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
struct lean_results_1 _res = {v___y_1097_, v___y_1098_};
return _res;
}
}
v___jp_1099_:
{
if (v_skipConstInApp_1056_ == 0)
{
v___y_1094_ = v_f_1100_;
v___y_1095_ = v_args_1101_;
v___y_1096_ = v___y_1102_;
goto v___jp_1093_;
}
else
{
uint8_t v___x_1103_; 
v___x_1103_ = l_Lean_Expr_isConst(v_f_1100_);
if (v___x_1103_ == 0)
{
v___y_1094_ = v_f_1100_;
v___y_1095_ = v_args_1101_;
v___y_1096_ = v___y_1102_;
goto v___jp_1093_;
}
else
{
v___y_1066_ = v_args_1101_;
v_f_1067_ = v_f_1100_;
v___y_1068_ = v___y_1102_;
goto v___jp_1065_;
}
}
}
v___jp_1104_:
{
switch(lean_ptr_tag(v___y_1105_))
{
case 7:
{
lean_object* v___x_1106_; 
v___x_1106_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1106_, v___y_1105_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
case 6:
{
lean_object* v___x_1109_; 
v___x_1109_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1109_, v___y_1105_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
case 8:
{
lean_object* v___x_1112_; 
v___x_1112_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1112_, v___y_1105_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
case 5:
{
lean_object* v___x_1115_; uint8_t v___x_1116_; 
v___x_1115_ = l_Lean_Expr_getAppFn(v___y_1105_);
v___x_1116_ = l_Lean_Expr_isApp(v___y_1105_);
if (v___x_1116_ == 0)
{
lean_object* v___x_1117_; 
lean_dec_ref_known(v___y_1105_, 2);
v___x_1117_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___closed__0));
v_f_1100_ = v___x_1115_;
v_args_1101_ = v___x_1117_;
v___y_1102_ = v___y_1059_;
goto v___jp_1099_;
}
else
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1118_ = l_Lean_Expr_getAppNumArgs(v___y_1105_);
v___x_1119_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1118_, v___y_1105_);
lean_dec_ref_known(v___y_1105_, 2);
lean_dec(v___x_1118_);
v_f_1100_ = v___x_1115_;
v_args_1101_ = v___x_1119_;
v___y_1102_ = v___y_1059_;
goto v___jp_1099_;
}
}
case 10:
{
lean_object* v_data_1120_; lean_object* v_expr_1121_; lean_object* v___y_1122_; uint8_t v___y_1123_; 
v_data_1120_ = lean_ctor_get(v___y_1105_, 0);
v_expr_1121_ = lean_ctor_get(v___y_1105_, 1);
lean_inc_ref(v_expr_1121_);
lean_inc_ref(v_post_1054_);
lean_inc_ref(v_pre_1053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v_expr_1121_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
size_t v___x_1124_; size_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = lean_ptr_addr(v_expr_1121_);
v___x_1125_ = lean_ptr_addr(v___y_1122_);
v___x_1126_ = lean_usize_dec_eq(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; 
lean_inc(v_data_1120_);
lean_dec_ref_known(v___y_1105_, 2);
v___x_1127_ = l_Lean_Expr_mdata___override(v_data_1120_, v___y_1122_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1127_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
else
{
lean_dec(v___y_1122_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___y_1105_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
}
else
{
lean_dec_ref_known(v___y_1105_, 2);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
struct lean_results_1 _res = {v___y_1122_, v___y_1123_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1132_; lean_object* v_idx_1133_; lean_object* v_struct_1134_; lean_object* v___y_1135_; uint8_t v___y_1136_; 
v_typeName_1132_ = lean_ctor_get(v___y_1105_, 0);
v_idx_1133_ = lean_ctor_get(v___y_1105_, 1);
v_struct_1134_ = lean_ctor_get(v___y_1105_, 2);
lean_inc_ref(v_struct_1134_);
lean_inc_ref(v_post_1054_);
lean_inc_ref(v_pre_1053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v_struct_1134_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
if (v___y_1136_ == 0)
{
size_t v___x_1137_; size_t v___x_1138_; uint8_t v___x_1139_; 
v___x_1137_ = lean_ptr_addr(v_struct_1134_);
v___x_1138_ = lean_ptr_addr(v___y_1135_);
v___x_1139_ = lean_usize_dec_eq(v___x_1137_, v___x_1138_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; 
lean_inc(v_idx_1133_);
lean_inc(v_typeName_1132_);
lean_dec_ref_known(v___y_1105_, 3);
v___x_1140_ = l_Lean_Expr_proj___override(v_typeName_1132_, v_idx_1133_, v___y_1135_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1140_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
else
{
lean_dec(v___y_1135_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___y_1105_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
}
else
{
lean_dec_ref_known(v___y_1105_, 3);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
struct lean_results_1 _res = {v___y_1135_, v___y_1136_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___y_1105_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
}
}
}
else
{
lean_object* v_a_1154_; uint8_t v_tag_1155_; 
lean_dec_ref(v_e_1058_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
v_a_1154_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_a_1154_);
lean_dec_ref_known(v___x_1091_, 1);
v_tag_1155_ = 1;
struct lean_results_1 _res = {v_a_1154_, v_tag_1155_};
return _res;
}
}
else
{
uint8_t v_tag_1156_; 
lean_dec_ref(v_e_1058_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
v_tag_1156_ = 1;
struct lean_results_1 _res = {v___y_1089_, v_tag_1156_};
return _res;
}
v___jp_1065_:
{
if (v_skipInstances_1052_ == 0)
{
size_t v_sz_1069_; size_t v___x_1070_; lean_object* v___y_1071_; uint8_t v___y_1072_; 
v_sz_1069_ = lean_array_size(v___y_1066_);
v___x_1070_ = ((size_t)0ULL);
lean_inc_ref(v_post_1054_);
lean_inc_ref(v_pre_1053_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__2(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v_sz_1069_, v___x_1070_, v___y_1066_, v___y_1068_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
lean_object* v___x_1073_; 
v___x_1073_ = l_Lean_mkAppN(v_f_1067_, v___y_1071_);
lean_dec(v___y_1071_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1073_, v___y_1068_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
else
{
uint8_t v_tag_1076_; 
lean_dec_ref(v_f_1067_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1071_, v_tag_1076_};
return _res;
}
}
else
{
lean_object* v___x_1077_; lean_object* v___y_1078_; uint8_t v___y_1079_; 
v___x_1077_ = lean_array_get_size(v___y_1066_);
lean_inc_ref(v_f_1067_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_1067_, v___x_1077_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
if (v___y_1079_ == 0)
{
lean_object* v_paramInfo_1080_; lean_object* v___x_1081_; lean_object* v___y_1082_; uint8_t v___y_1083_; 
v_paramInfo_1080_ = lean_ctor_get(v___y_1078_, 0);
lean_inc_ref(v_paramInfo_1080_);
lean_dec(v___y_1078_);
v___x_1081_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_1054_);
lean_inc_ref(v_pre_1053_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg(v___x_1077_, v_paramInfo_1080_, v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1081_, v___y_1066_, v___y_1068_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
lean_dec_ref(v_paramInfo_1080_);
if (v___y_1083_ == 0)
{
lean_object* v___x_1084_; 
v___x_1084_ = l_Lean_mkAppN(v_f_1067_, v___y_1082_);
lean_dec(v___y_1082_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1053_, v_post_1054_, v_usedLetOnly_1055_, v_skipConstInApp_1056_, v_skipInstances_1052_, v___x_1084_, v___y_1068_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
else
{
uint8_t v_tag_1087_; 
lean_dec_ref(v_f_1067_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
v_tag_1087_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1087_};
return _res;
}
}
else
{
uint8_t v_tag_1088_; 
lean_dec_ref(v_f_1067_);
lean_dec_ref(v___y_1066_);
lean_dec_ref(v_post_1054_);
lean_dec_ref(v_pre_1053_);
v_tag_1088_ = 1;
struct lean_results_1 _res = {v___y_1078_, v_tag_1088_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___boxed(lean_object* v_skipInstances_1157_, lean_object* v_pre_1158_, lean_object* v_post_1159_, lean_object* v_usedLetOnly_1160_, lean_object* v_skipConstInApp_1161_, lean_object* v___x_1162_, lean_object* v_e_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
uint8_t v_skipInstances_boxed_1170_; uint8_t v_usedLetOnly_boxed_1171_; uint8_t v_skipConstInApp_boxed_1172_; lean_object* v_res_1173_; 
v_skipInstances_boxed_1170_ = lean_unbox(v_skipInstances_1157_);
v_usedLetOnly_boxed_1171_ = lean_unbox(v_usedLetOnly_1160_);
v_skipConstInApp_boxed_1172_ = lean_unbox(v_skipConstInApp_1161_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1(v_skipInstances_boxed_1170_, v_pre_1158_, v_post_1159_, v_usedLetOnly_boxed_1171_, v_skipConstInApp_boxed_1172_, v___x_1162_, v_e_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
return v_res_1173_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(lean_object* v_pre_1174_, lean_object* v_post_1175_, uint8_t v_usedLetOnly_1176_, uint8_t v_skipConstInApp_1177_, uint8_t v_skipInstances_1178_, lean_object* v_e_1179_, lean_object* v_a_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v___x_1186_; lean_object* v___y_1187_; uint8_t v___y_1188_; 
lean_inc(v_a_1180_);
v___x_1186_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1186_, 0, lean_box(0));
lean_closure_set(v___x_1186_, 1, lean_box(0));
lean_closure_set(v___x_1186_, 2, v_a_1180_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0(lean_box(0), v___x_1186_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
if (v___y_1188_ == 0)
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg(v___y_1187_, v_e_1179_);
lean_dec(v___y_1187_);
if (!lean_is_scalar(v___x_1189_))
{
lean_object* v_val_1202_; uint8_t v_tag_1203_; 
lean_dec_ref(v_e_1179_);
lean_dec_ref(v_post_1175_);
lean_dec_ref(v_pre_1174_);
v_val_1202_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_val_1202_);
lean_dec_ref_known(v___x_1189_, 1);
v_tag_1203_ = 0;
struct lean_results_1 _res = {v_val_1202_, v_tag_1203_};
return _res;
}
else
{
lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___f_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
v___x_1190_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___closed__0));
v___x_1191_ = lean_box(v_skipInstances_1178_);
v___x_1192_ = lean_box(v_usedLetOnly_1176_);
v___x_1193_ = lean_box(v_skipConstInApp_1177_);
lean_inc_ref(v_e_1179_);
v___f_1194_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__1___boxed), 13, 7);
lean_closure_set(v___f_1194_, 0, v___x_1191_);
lean_closure_set(v___f_1194_, 1, v_pre_1174_);
lean_closure_set(v___f_1194_, 2, v_post_1175_);
lean_closure_set(v___f_1194_, 3, v___x_1192_);
lean_closure_set(v___f_1194_, 4, v___x_1193_);
lean_closure_set(v___f_1194_, 5, v___x_1190_);
lean_closure_set(v___f_1194_, 6, v_e_1179_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg(v___f_1194_, v_a_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_object* v___f_1197_; lean_object* v___y_1198_; uint8_t v___y_1199_; 
lean_inc(v___y_1195_);
lean_inc(v_a_1180_);
v___f_1197_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1197_, 0, v_a_1180_);
lean_closure_set(v___f_1197_, 1, v_e_1179_);
lean_closure_set(v___f_1197_, 2, v___y_1195_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___lam__0(lean_box(0), v___f_1197_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1198_ = _res.v0;
v___y_1199_ = _res.v1;
}
if (v___y_1199_ == 0)
{
uint8_t v_tag_1200_; 
lean_dec(v___y_1198_);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v___y_1195_, v_tag_1200_};
return _res;
}
else
{
uint8_t v_tag_1201_; 
lean_dec(v___y_1195_);
v_tag_1201_ = 1;
struct lean_results_1 _res = {v___y_1198_, v_tag_1201_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1179_);
struct lean_results_1 _res = {v___y_1195_, v___y_1196_};
return _res;
}
}
}
else
{
uint8_t v_tag_1204_; 
lean_dec_ref(v_e_1179_);
lean_dec_ref(v_post_1175_);
lean_dec_ref(v_pre_1174_);
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___y_1187_, v_tag_1204_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5(lean_object* v_pre_1205_, lean_object* v_post_1206_, uint8_t v_usedLetOnly_1207_, uint8_t v_skipConstInApp_1208_, uint8_t v_skipInstances_1209_, lean_object* v_fvars_1210_, lean_object* v_e_1211_, lean_object* v_a_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
if (lean_ptr_tag(v_e_1211_) == 7)
{
lean_object* v_binderName_1218_; lean_object* v_binderType_1219_; lean_object* v_body_1220_; uint8_t v_binderInfo_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___f_1225_; lean_object* v___x_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; 
v_binderName_1218_ = lean_ctor_get(v_e_1211_, 0);
lean_inc(v_binderName_1218_);
v_binderType_1219_ = lean_ctor_get(v_e_1211_, 1);
lean_inc_ref(v_binderType_1219_);
v_body_1220_ = lean_ctor_get(v_e_1211_, 2);
lean_inc_ref(v_body_1220_);
v_binderInfo_1221_ = lean_ctor_get_uint8(v_e_1211_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1211_, 3);
v___x_1222_ = lean_box(v_usedLetOnly_1207_);
v___x_1223_ = lean_box(v_skipConstInApp_1208_);
v___x_1224_ = lean_box(v_skipInstances_1209_);
lean_inc_ref(v_post_1206_);
lean_inc_ref(v_pre_1205_);
lean_inc_ref(v_fvars_1210_);
v___f_1225_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1225_, 0, v_fvars_1210_);
lean_closure_set(v___f_1225_, 1, v_pre_1205_);
lean_closure_set(v___f_1225_, 2, v_post_1206_);
lean_closure_set(v___f_1225_, 3, v___x_1222_);
lean_closure_set(v___f_1225_, 4, v___x_1223_);
lean_closure_set(v___f_1225_, 5, v___x_1224_);
lean_closure_set(v___f_1225_, 6, v_body_1220_);
v___x_1226_ = lean_expr_instantiate_rev(v_binderType_1219_, v_fvars_1210_);
lean_dec_ref(v_fvars_1210_);
lean_dec_ref(v_binderType_1219_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1205_, v_post_1206_, v_usedLetOnly_1207_, v_skipConstInApp_1208_, v_skipInstances_1209_, v___x_1226_, v_a_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
if (v___y_1228_ == 0)
{
uint8_t v___x_1229_; 
v___x_1229_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg(v_binderName_1218_, v_binderInfo_1221_, v___y_1227_, v___f_1225_, v___x_1229_, v_a_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
}
else
{
lean_dec_ref(v___f_1225_);
lean_dec(v_binderName_1218_);
struct lean_results_1 _res = {v___y_1227_, v___y_1228_};
return _res;
}
}
else
{
lean_object* v___x_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
v___x_1232_ = lean_expr_instantiate_rev(v_e_1211_, v_fvars_1210_);
lean_dec_ref(v_e_1211_);
lean_inc_ref(v_post_1206_);
lean_inc_ref(v_pre_1205_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1205_, v_post_1206_, v_usedLetOnly_1207_, v_skipConstInApp_1208_, v_skipInstances_1209_, v___x_1232_, v_a_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
if (v___y_1234_ == 0)
{
uint8_t v___x_1235_; uint8_t v___x_1236_; uint8_t v___x_1237_; lean_object* v___y_1238_; uint8_t v___y_1239_; 
v___x_1235_ = 0;
v___x_1236_ = 1;
v___x_1237_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_1210_, v___y_1233_, v___x_1235_, v_usedLetOnly_1207_, v___x_1236_, v___x_1237_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1238_ = _res.v0;
v___y_1239_ = _res.v1;
}
lean_dec_ref(v_fvars_1210_);
if (v___y_1239_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1205_, v_post_1206_, v_usedLetOnly_1207_, v_skipConstInApp_1208_, v_skipInstances_1209_, v___y_1238_, v_a_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
}
else
{
lean_dec_ref(v_post_1206_);
lean_dec_ref(v_pre_1205_);
struct lean_results_1 _res = {v___y_1238_, v___y_1239_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1210_);
lean_dec_ref(v_post_1206_);
lean_dec_ref(v_pre_1205_);
struct lean_results_1 _res = {v___y_1233_, v___y_1234_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___lam__0(lean_object* v_fvars_1242_, lean_object* v_pre_1243_, lean_object* v_post_1244_, uint8_t v_usedLetOnly_1245_, uint8_t v_skipConstInApp_1246_, uint8_t v_skipInstances_1247_, lean_object* v_body_1248_, lean_object* v_x_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_array_push(v_fvars_1242_, v_x_1249_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5(v_pre_1243_, v_post_1244_, v_usedLetOnly_1245_, v_skipConstInApp_1246_, v_skipInstances_1247_, v___x_1256_, v_body_1248_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1259_, lean_object* v_post_1260_, lean_object* v_usedLetOnly_1261_, lean_object* v_skipConstInApp_1262_, lean_object* v_skipInstances_1263_, lean_object* v_e_1264_, lean_object* v_a_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
uint8_t v_usedLetOnly_boxed_1271_; uint8_t v_skipConstInApp_boxed_1272_; uint8_t v_skipInstances_boxed_1273_; lean_object* v_res_1274_; 
v_usedLetOnly_boxed_1271_ = lean_unbox(v_usedLetOnly_1261_);
v_skipConstInApp_boxed_1272_ = lean_unbox(v_skipConstInApp_1262_);
v_skipInstances_boxed_1273_ = lean_unbox(v_skipInstances_1263_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__3(v_pre_1259_, v_post_1260_, v_usedLetOnly_boxed_1271_, v_skipConstInApp_boxed_1272_, v_skipInstances_boxed_1273_, v_e_1264_, v_a_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
v_res_1274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1274_, 0, _res.v0);
}
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v_a_1265_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1275_, lean_object* v_post_1276_, lean_object* v_usedLetOnly_1277_, lean_object* v_skipConstInApp_1278_, lean_object* v_skipInstances_1279_, lean_object* v_sz_1280_, lean_object* v_i_1281_, lean_object* v_bs_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_){
_start:
{
uint8_t v_usedLetOnly_boxed_1289_; uint8_t v_skipConstInApp_boxed_1290_; uint8_t v_skipInstances_boxed_1291_; size_t v_sz_boxed_1292_; size_t v_i_boxed_1293_; lean_object* v_res_1294_; 
v_usedLetOnly_boxed_1289_ = lean_unbox(v_usedLetOnly_1277_);
v_skipConstInApp_boxed_1290_ = lean_unbox(v_skipConstInApp_1278_);
v_skipInstances_boxed_1291_ = lean_unbox(v_skipInstances_1279_);
v_sz_boxed_1292_ = lean_unbox_usize(v_sz_1280_);
lean_dec(v_sz_1280_);
v_i_boxed_1293_ = lean_unbox_usize(v_i_1281_);
lean_dec(v_i_1281_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__2(v_pre_1275_, v_post_1276_, v_usedLetOnly_boxed_1289_, v_skipConstInApp_boxed_1290_, v_skipInstances_boxed_1291_, v_sz_boxed_1292_, v_i_boxed_1293_, v_bs_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
v_res_1294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1294_, 0, _res.v0);
}
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0___boxed(lean_object* v_pre_1295_, lean_object* v_post_1296_, lean_object* v_usedLetOnly_1297_, lean_object* v_skipConstInApp_1298_, lean_object* v_skipInstances_1299_, lean_object* v_e_1300_, lean_object* v_a_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
uint8_t v_usedLetOnly_boxed_1307_; uint8_t v_skipConstInApp_boxed_1308_; uint8_t v_skipInstances_boxed_1309_; lean_object* v_res_1310_; 
v_usedLetOnly_boxed_1307_ = lean_unbox(v_usedLetOnly_1297_);
v_skipConstInApp_boxed_1308_ = lean_unbox(v_skipConstInApp_1298_);
v_skipInstances_boxed_1309_ = lean_unbox(v_skipInstances_1299_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1295_, v_post_1296_, v_usedLetOnly_boxed_1307_, v_skipConstInApp_boxed_1308_, v_skipInstances_boxed_1309_, v_e_1300_, v_a_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v_a_1301_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5___boxed(lean_object* v_pre_1311_, lean_object* v_post_1312_, lean_object* v_usedLetOnly_1313_, lean_object* v_skipConstInApp_1314_, lean_object* v_skipInstances_1315_, lean_object* v_fvars_1316_, lean_object* v_e_1317_, lean_object* v_a_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
uint8_t v_usedLetOnly_boxed_1324_; uint8_t v_skipConstInApp_boxed_1325_; uint8_t v_skipInstances_boxed_1326_; lean_object* v_res_1327_; 
v_usedLetOnly_boxed_1324_ = lean_unbox(v_usedLetOnly_1313_);
v_skipConstInApp_boxed_1325_ = lean_unbox(v_skipConstInApp_1314_);
v_skipInstances_boxed_1326_ = lean_unbox(v_skipInstances_1315_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5(v_pre_1311_, v_post_1312_, v_usedLetOnly_boxed_1324_, v_skipConstInApp_boxed_1325_, v_skipInstances_boxed_1326_, v_fvars_1316_, v_e_1317_, v_a_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec(v_a_1318_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6___boxed(lean_object* v_pre_1328_, lean_object* v_post_1329_, lean_object* v_usedLetOnly_1330_, lean_object* v_skipConstInApp_1331_, lean_object* v_skipInstances_1332_, lean_object* v_fvars_1333_, lean_object* v_e_1334_, lean_object* v_a_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
uint8_t v_usedLetOnly_boxed_1341_; uint8_t v_skipConstInApp_boxed_1342_; uint8_t v_skipInstances_boxed_1343_; lean_object* v_res_1344_; 
v_usedLetOnly_boxed_1341_ = lean_unbox(v_usedLetOnly_1330_);
v_skipConstInApp_boxed_1342_ = lean_unbox(v_skipConstInApp_1331_);
v_skipInstances_boxed_1343_ = lean_unbox(v_skipInstances_1332_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__6(v_pre_1328_, v_post_1329_, v_usedLetOnly_boxed_1341_, v_skipConstInApp_boxed_1342_, v_skipInstances_boxed_1343_, v_fvars_1333_, v_e_1334_, v_a_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v_res_1344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1344_, 0, _res.v0);
}
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
lean_dec(v___y_1337_);
lean_dec_ref(v___y_1336_);
lean_dec(v_a_1335_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7___boxed(lean_object* v_pre_1345_, lean_object* v_post_1346_, lean_object* v_usedLetOnly_1347_, lean_object* v_skipConstInApp_1348_, lean_object* v_skipInstances_1349_, lean_object* v_fvars_1350_, lean_object* v_e_1351_, lean_object* v_a_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
uint8_t v_usedLetOnly_boxed_1358_; uint8_t v_skipConstInApp_boxed_1359_; uint8_t v_skipInstances_boxed_1360_; lean_object* v_res_1361_; 
v_usedLetOnly_boxed_1358_ = lean_unbox(v_usedLetOnly_1347_);
v_skipConstInApp_boxed_1359_ = lean_unbox(v_skipConstInApp_1348_);
v_skipInstances_boxed_1360_ = lean_unbox(v_skipInstances_1349_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7(v_pre_1345_, v_post_1346_, v_usedLetOnly_boxed_1358_, v_skipConstInApp_boxed_1359_, v_skipInstances_boxed_1360_, v_fvars_1350_, v_e_1351_, v_a_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v_a_1352_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_upperBound_1362_, lean_object* v___x_1363_, lean_object* v_pre_1364_, lean_object* v_post_1365_, lean_object* v_usedLetOnly_1366_, lean_object* v_skipConstInApp_1367_, lean_object* v_skipInstances_1368_, lean_object* v_a_1369_, lean_object* v_b_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
uint8_t v_usedLetOnly_boxed_1377_; uint8_t v_skipConstInApp_boxed_1378_; uint8_t v_skipInstances_boxed_1379_; lean_object* v_res_1380_; 
v_usedLetOnly_boxed_1377_ = lean_unbox(v_usedLetOnly_1366_);
v_skipConstInApp_boxed_1378_ = lean_unbox(v_skipConstInApp_1367_);
v_skipInstances_boxed_1379_ = lean_unbox(v_skipInstances_1368_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg(v_upperBound_1362_, v___x_1363_, v_pre_1364_, v_post_1365_, v_usedLetOnly_boxed_1377_, v_skipConstInApp_boxed_1378_, v_skipInstances_boxed_1379_, v_a_1369_, v_b_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1371_);
lean_dec_ref(v___x_1363_);
lean_dec(v_upperBound_1362_);
return v_res_1380_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1381_ = lean_box(0);
v___x_1382_ = lean_unsigned_to_nat(16u);
v___x_1383_ = lean_mk_array(v___x_1382_, v___x_1381_);
return v___x_1383_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1384_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__0, &l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__0);
v___x_1385_ = lean_unsigned_to_nat(0u);
v___x_1386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
lean_ctor_set(v___x_1386_, 1, v___x_1384_);
return v___x_1386_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1387_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1);
v___x_1388_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1388_, 0, lean_box(0));
lean_closure_set(v___x_1388_, 1, lean_box(0));
lean_closure_set(v___x_1388_, 2, v___x_1387_);
return v___x_1388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0(lean_object* v_input_1389_, lean_object* v_pre_1390_, lean_object* v_post_1391_, uint8_t v_usedLetOnly_1392_, uint8_t v_skipConstInApp_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
uint8_t v___x_1399_; lean_object* v___x_1400_; lean_object* v___y_1401_; uint8_t v___y_1402_; lean_object* v___y_1403_; uint8_t v___y_1404_; 
v___x_1399_ = 0;
v___x_1400_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__2, &l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__2_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0(lean_box(0), v___x_1400_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v___y_1401_ = _res.v0;
v___y_1402_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0(v_pre_1390_, v_post_1391_, v_usedLetOnly_1392_, v_skipConstInApp_1393_, v___x_1399_, v_input_1389_, v___y_1401_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v___y_1403_ = _res.v0;
v___y_1404_ = _res.v1;
}
if (v___y_1404_ == 0)
{
lean_object* v___x_1405_; lean_object* v___y_1406_; uint8_t v___y_1407_; uint8_t v_tag_1408_; 
v___x_1405_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1405_, 0, lean_box(0));
lean_closure_set(v___x_1405_, 1, lean_box(0));
lean_closure_set(v___x_1405_, 2, v___y_1401_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___lam__0(lean_box(0), v___x_1405_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
lean_dec(v___y_1406_);
v_tag_1408_ = 0;
struct lean_results_1 _res = {v___y_1403_, v_tag_1408_};
return _res;
}
else
{
lean_dec(v___y_1401_);
struct lean_results_1 _res = {v___y_1403_, v___y_1404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___boxed(lean_object* v_input_1409_, lean_object* v_pre_1410_, lean_object* v_post_1411_, lean_object* v_usedLetOnly_1412_, lean_object* v_skipConstInApp_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
uint8_t v_usedLetOnly_boxed_1419_; uint8_t v_skipConstInApp_boxed_1420_; lean_object* v_res_1421_; 
v_usedLetOnly_boxed_1419_ = lean_unbox(v_usedLetOnly_1412_);
v_skipConstInApp_boxed_1420_ = lean_unbox(v_skipConstInApp_1413_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0(v_input_1409_, v_pre_1410_, v_post_1411_, v_usedLetOnly_boxed_1419_, v_skipConstInApp_boxed_1420_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object* v_e_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_){
_start:
{
lean_object* v___f_1430_; lean_object* v___y_1431_; uint8_t v___y_1432_; uint8_t v___x_1433_; 
v___f_1430_ = ((lean_object*)(l_Lean_Meta_Sym_unfoldReducible___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isUnfoldReducibleTarget___redArg(v_e_1424_, v_a_1428_);
v___y_1431_ = _res.v0;
v___y_1432_ = _res.v1;
}
v___x_1433_ = lean_unbox(v___y_1431_);
lean_dec(v___y_1431_);
if (v___x_1433_ == 0)
{
uint8_t v_tag_1434_; 
v_tag_1434_ = 0;
struct lean_results_1 _res = {v_e_1424_, v_tag_1434_};
return _res;
}
else
{
uint8_t v___x_1435_; lean_object* v___x_1436_; 
v___x_1435_ = 0;
v___x_1436_ = ((lean_object*)(l_Lean_Meta_Sym_unfoldReducible___closed__1));
return l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0(v_e_1424_, v___x_1436_, v___f_1430_, v___x_1435_, v___x_1435_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_unfoldReducible___boxed(lean_object* v_e_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_){
_start:
{
lean_object* v_res_1445_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_e_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1442_);
lean_dec(v_a_1441_);
lean_dec_ref(v_a_1440_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1446_, lean_object* v_m_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___redArg(v_m_1447_, v_a_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1450_, lean_object* v_m_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1(v_00_u03b2_1450_, v_m_1451_, v_a_1452_);
lean_dec_ref(v_a_1452_);
lean_dec_ref(v_m_1451_);
return v_res_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4(lean_object* v_upperBound_1454_, lean_object* v___x_1455_, lean_object* v_pre_1456_, lean_object* v_post_1457_, uint8_t v_usedLetOnly_1458_, uint8_t v_skipConstInApp_1459_, uint8_t v_skipInstances_1460_, lean_object* v___x_1461_, lean_object* v_inst_1462_, lean_object* v_R_1463_, lean_object* v_a_1464_, lean_object* v_b_1465_, lean_object* v_c_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___redArg(v_upperBound_1454_, v___x_1455_, v_pre_1456_, v_post_1457_, v_usedLetOnly_1458_, v_skipConstInApp_1459_, v_skipInstances_1460_, v_a_1464_, v_b_1465_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_1475_ = _args[0];
lean_object* v___x_1476_ = _args[1];
lean_object* v_pre_1477_ = _args[2];
lean_object* v_post_1478_ = _args[3];
lean_object* v_usedLetOnly_1479_ = _args[4];
lean_object* v_skipConstInApp_1480_ = _args[5];
lean_object* v_skipInstances_1481_ = _args[6];
lean_object* v___x_1482_ = _args[7];
lean_object* v_inst_1483_ = _args[8];
lean_object* v_R_1484_ = _args[9];
lean_object* v_a_1485_ = _args[10];
lean_object* v_b_1486_ = _args[11];
lean_object* v_c_1487_ = _args[12];
lean_object* v___y_1488_ = _args[13];
lean_object* v___y_1489_ = _args[14];
lean_object* v___y_1490_ = _args[15];
lean_object* v___y_1491_ = _args[16];
lean_object* v___y_1492_ = _args[17];
lean_object* v___y_1493_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_1494_; uint8_t v_skipConstInApp_boxed_1495_; uint8_t v_skipInstances_boxed_1496_; lean_object* v_res_1497_; 
v_usedLetOnly_boxed_1494_ = lean_unbox(v_usedLetOnly_1479_);
v_skipConstInApp_boxed_1495_ = lean_unbox(v_skipConstInApp_1480_);
v_skipInstances_boxed_1496_ = lean_unbox(v_skipInstances_1481_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__4(v_upperBound_1475_, v___x_1476_, v_pre_1477_, v_post_1478_, v_usedLetOnly_boxed_1494_, v_skipConstInApp_boxed_1495_, v_skipInstances_boxed_1496_, v___x_1482_, v_inst_1483_, v_R_1484_, v_a_1485_, v_b_1486_, v_c_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
lean_dec(v___y_1488_);
lean_dec(v___x_1482_);
lean_dec_ref(v___x_1476_);
lean_dec(v_upperBound_1475_);
return v_res_1497_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7(lean_object* v_00_u03b1_1498_, lean_object* v_name_1499_, uint8_t v_bi_1500_, lean_object* v_type_1501_, lean_object* v_k_1502_, uint8_t v_kind_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___redArg(v_name_1499_, v_bi_1500_, v_type_1501_, v_k_1502_, v_kind_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1512_, lean_object* v_name_1513_, lean_object* v_bi_1514_, lean_object* v_type_1515_, lean_object* v_k_1516_, lean_object* v_kind_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
uint8_t v_bi_boxed_1524_; uint8_t v_kind_boxed_1525_; lean_object* v_res_1526_; 
v_bi_boxed_1524_ = lean_unbox(v_bi_1514_);
v_kind_boxed_1525_ = lean_unbox(v_kind_1517_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__5_spec__7(v_00_u03b1_1512_, v_name_1513_, v_bi_boxed_1524_, v_type_1515_, v_k_1516_, v_kind_boxed_1525_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_);
v_res_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1526_, 0, _res.v0);
}
lean_dec(v___y_1522_);
lean_dec_ref(v___y_1521_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec(v___y_1518_);
return v_res_1526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10(lean_object* v_00_u03b1_1527_, lean_object* v_name_1528_, lean_object* v_type_1529_, lean_object* v_val_1530_, lean_object* v_k_1531_, uint8_t v_nondep_1532_, uint8_t v_kind_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___redArg(v_name_1528_, v_type_1529_, v_val_1530_, v_k_1531_, v_nondep_1532_, v_kind_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1542_, lean_object* v_name_1543_, lean_object* v_type_1544_, lean_object* v_val_1545_, lean_object* v_k_1546_, lean_object* v_nondep_1547_, lean_object* v_kind_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
uint8_t v_nondep_boxed_1555_; uint8_t v_kind_boxed_1556_; lean_object* v_res_1557_; 
v_nondep_boxed_1555_ = lean_unbox(v_nondep_1547_);
v_kind_boxed_1556_ = lean_unbox(v_kind_1548_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__7_spec__10(v_00_u03b1_1542_, v_name_1543_, v_type_1544_, v_val_1545_, v_k_1546_, v_nondep_boxed_1555_, v_kind_boxed_1556_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12(lean_object* v_00_u03b1_1558_, lean_object* v_ref_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___redArg(v_ref_1559_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12___boxed(lean_object* v_00_u03b1_1567_, lean_object* v_ref_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8_spec__12(v_00_u03b1_1567_, v_ref_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
return v_res_1574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8(lean_object* v_00_u03b1_1575_, lean_object* v_x_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___redArg(v_x_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8___boxed(lean_object* v_00_u03b1_1585_, lean_object* v_x_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_){
_start:
{
lean_object* v_res_1593_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__8(v_00_u03b1_1585_, v_x_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v_res_1593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1593_, 0, _res.v0);
}
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
lean_dec(v___y_1587_);
return v_res_1593_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9(lean_object* v_00_u03b2_1594_, lean_object* v_m_1595_, lean_object* v_a_1596_, lean_object* v_b_1597_){
_start:
{
lean_object* v___x_1598_; 
v___x_1598_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9___redArg(v_m_1595_, v_a_1596_, v_b_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1599_, lean_object* v_a_1600_, lean_object* v_x_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1600_, v_x_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1603_, lean_object* v_a_1604_, lean_object* v_x_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1603_, v_a_1604_, v_x_1605_);
lean_dec(v_x_1605_);
lean_dec_ref(v_a_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14(lean_object* v_00_u03b2_1607_, lean_object* v_a_1608_, lean_object* v_x_1609_){
_start:
{
uint8_t v___x_1610_; 
v___x_1610_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___redArg(v_a_1608_, v_x_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14___boxed(lean_object* v_00_u03b2_1611_, lean_object* v_a_1612_, lean_object* v_x_1613_){
_start:
{
uint8_t v_res_1614_; lean_object* v_r_1615_; 
v_res_1614_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__14(v_00_u03b2_1611_, v_a_1612_, v_x_1613_);
lean_dec(v_x_1613_);
lean_dec_ref(v_a_1612_);
v_r_1615_ = lean_box(v_res_1614_);
return v_r_1615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15(lean_object* v_00_u03b2_1616_, lean_object* v_data_1617_){
_start:
{
lean_object* v___x_1618_; 
v___x_1618_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15___redArg(v_data_1617_);
return v___x_1618_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16(lean_object* v_00_u03b2_1619_, lean_object* v_a_1620_, lean_object* v_b_1621_, lean_object* v_x_1622_){
_start:
{
lean_object* v___x_1623_; 
v___x_1623_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__16___redArg(v_a_1620_, v_b_1621_, v_x_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16(lean_object* v_00_u03b2_1624_, lean_object* v_i_1625_, lean_object* v_source_1626_, lean_object* v_target_1627_){
_start:
{
lean_object* v___x_1628_; 
v___x_1628_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(v_i_1625_, v_source_1626_, v_target_1627_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17(lean_object* v_00_u03b2_1629_, lean_object* v_x_1630_, lean_object* v_x_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(v_x_1630_, v_x_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_foldProjs___lam__0(lean_object* v_x_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v___x_1639_; uint8_t v_tag_1640_; 
v___x_1639_ = ((lean_object*)(l_Lean_Meta_Sym_unfoldReducibleStep___closed__0));
v_tag_1640_ = 0;
struct lean_results_1 _res = {v___x_1639_, v_tag_1640_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_foldProjs___lam__0___boxed(lean_object* v_x_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v_res_1647_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_foldProjs___lam__0(v_x_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
v_res_1647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1647_, 0, _res.v0);
}
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v_x_1641_);
return v_res_1647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(lean_object* v_msgData_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v___x_1654_; lean_object* v_env_1655_; uint8_t v___x_1656_; lean_object* v_env_1657_; lean_object* v___x_1658_; lean_object* v_toCold_1659_; lean_object* v_mctx_1660_; lean_object* v_lctx_1661_; lean_object* v_options_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; uint8_t v_tag_1665_; 
v___x_1654_ = lean_st_ref_get(v___y_1652_);
v_env_1655_ = lean_ctor_get(v___x_1654_, 0);
lean_inc_ref(v_env_1655_);
lean_dec(v___x_1654_);
v___x_1656_ = 0;
v_env_1657_ = l_Lean_Environment_setRecordingDeps(v_env_1655_, v___x_1656_);
v___x_1658_ = lean_st_ref_get(v___y_1650_);
v_toCold_1659_ = lean_ctor_get(v___y_1651_, 0);
v_mctx_1660_ = lean_ctor_get(v___x_1658_, 0);
lean_inc_ref(v_mctx_1660_);
lean_dec(v___x_1658_);
v_lctx_1661_ = lean_ctor_get(v___y_1649_, 2);
v_options_1662_ = lean_ctor_get(v_toCold_1659_, 2);
lean_inc_ref(v_options_1662_);
lean_inc_ref(v_lctx_1661_);
v___x_1663_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1663_, 0, v_env_1657_);
lean_ctor_set(v___x_1663_, 1, v_mctx_1660_);
lean_ctor_set(v___x_1663_, 2, v_lctx_1661_);
lean_ctor_set(v___x_1663_, 3, v_options_1662_);
v___x_1664_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
lean_ctor_set(v___x_1664_, 1, v_msgData_1648_);
v_tag_1665_ = 0;
struct lean_results_1 _res = {v___x_1664_, v_tag_1665_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0___boxed(lean_object* v_msgData_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_){
_start:
{
lean_object* v_res_1672_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(v_msgData_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_);
v_res_1672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1672_, 0, _res.v0);
}
lean_dec(v___y_1670_);
lean_dec_ref(v___y_1669_);
lean_dec(v___y_1668_);
lean_dec_ref(v___y_1667_);
return v_res_1672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0(lean_object* v_cls_1676_, lean_object* v_msg_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v_ref_1683_; lean_object* v___y_1684_; uint8_t v___y_1685_; lean_object* v___x_1686_; lean_object* v_traceState_1687_; lean_object* v_env_1688_; lean_object* v_nextMacroScope_1689_; lean_object* v_ngen_1690_; lean_object* v_auxDeclNGen_1691_; lean_object* v_cache_1692_; lean_object* v_recordedDeps_1693_; lean_object* v_messages_1694_; lean_object* v_infoState_1695_; lean_object* v_snapshotTasks_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1724_; 
v_ref_1683_ = lean_ctor_get(v___y_1680_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(v_msg_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
v___x_1686_ = lean_st_ref_take(v___y_1681_);
v_traceState_1687_ = lean_ctor_get(v___x_1686_, 4);
v_env_1688_ = lean_ctor_get(v___x_1686_, 0);
v_nextMacroScope_1689_ = lean_ctor_get(v___x_1686_, 1);
v_ngen_1690_ = lean_ctor_get(v___x_1686_, 2);
v_auxDeclNGen_1691_ = lean_ctor_get(v___x_1686_, 3);
v_cache_1692_ = lean_ctor_get(v___x_1686_, 5);
v_recordedDeps_1693_ = lean_ctor_get(v___x_1686_, 6);
v_messages_1694_ = lean_ctor_get(v___x_1686_, 7);
v_infoState_1695_ = lean_ctor_get(v___x_1686_, 8);
v_snapshotTasks_1696_ = lean_ctor_get(v___x_1686_, 9);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___x_1686_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1698_ = v___x_1686_;
v_isShared_1699_ = v_isSharedCheck_1724_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_snapshotTasks_1696_);
lean_inc(v_infoState_1695_);
lean_inc(v_messages_1694_);
lean_inc(v_recordedDeps_1693_);
lean_inc(v_cache_1692_);
lean_inc(v_traceState_1687_);
lean_inc(v_auxDeclNGen_1691_);
lean_inc(v_ngen_1690_);
lean_inc(v_nextMacroScope_1689_);
lean_inc(v_env_1688_);
lean_dec(v___x_1686_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1724_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
uint64_t v_tid_1700_; lean_object* v_traces_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1723_; 
v_tid_1700_ = lean_ctor_get_uint64(v_traceState_1687_, sizeof(void*)*1);
v_traces_1701_ = lean_ctor_get(v_traceState_1687_, 0);
v_isSharedCheck_1723_ = !lean_is_exclusive(v_traceState_1687_);
if (v_isSharedCheck_1723_ == 0)
{
v___x_1703_ = v_traceState_1687_;
v_isShared_1704_ = v_isSharedCheck_1723_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_traces_1701_);
lean_dec(v_traceState_1687_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1723_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; double v___x_1707_; uint8_t v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1716_; 
v___x_1705_ = lean_box(0);
v___x_1706_ = lean_box(0);
v___x_1707_ = lean_float_of_bits(0ULL);
v___x_1708_ = 0;
v___x_1709_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0));
v___x_1710_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1710_, 0, v_cls_1676_);
lean_ctor_set(v___x_1710_, 1, v___x_1706_);
lean_ctor_set(v___x_1710_, 2, v___x_1709_);
lean_ctor_set_float(v___x_1710_, sizeof(void*)*3, v___x_1707_);
lean_ctor_set_float(v___x_1710_, sizeof(void*)*3 + 8, v___x_1707_);
lean_ctor_set_uint8(v___x_1710_, sizeof(void*)*3 + 16, v___x_1708_);
v___x_1711_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__1));
v___x_1712_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1710_);
lean_ctor_set(v___x_1712_, 1, v___y_1684_);
lean_ctor_set(v___x_1712_, 2, v___x_1711_);
lean_inc(v_ref_1683_);
v___x_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1713_, 0, v_ref_1683_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
v___x_1714_ = l_Lean_PersistentArray_push___redArg(v_traces_1701_, v___x_1713_);
if (v_isShared_1704_ == 0)
{
lean_ctor_set(v___x_1703_, 0, v___x_1714_);
v___x_1716_ = v___x_1703_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v___x_1714_);
lean_ctor_set_uint64(v_reuseFailAlloc_1722_, sizeof(void*)*1, v_tid_1700_);
v___x_1716_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_object* v___x_1718_; 
if (v_isShared_1699_ == 0)
{
lean_ctor_set(v___x_1698_, 4, v___x_1716_);
v___x_1718_ = v___x_1698_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v_env_1688_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_nextMacroScope_1689_);
lean_ctor_set(v_reuseFailAlloc_1721_, 2, v_ngen_1690_);
lean_ctor_set(v_reuseFailAlloc_1721_, 3, v_auxDeclNGen_1691_);
lean_ctor_set(v_reuseFailAlloc_1721_, 4, v___x_1716_);
lean_ctor_set(v_reuseFailAlloc_1721_, 5, v_cache_1692_);
lean_ctor_set(v_reuseFailAlloc_1721_, 6, v_recordedDeps_1693_);
lean_ctor_set(v_reuseFailAlloc_1721_, 7, v_messages_1694_);
lean_ctor_set(v_reuseFailAlloc_1721_, 8, v_infoState_1695_);
lean_ctor_set(v_reuseFailAlloc_1721_, 9, v_snapshotTasks_1696_);
v___x_1718_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
lean_object* v___x_1719_; uint8_t v_tag_1720_; 
v___x_1719_ = lean_st_ref_put(v___y_1681_, v___x_1718_);
v_tag_1720_ = 0;
struct lean_results_1 _res = {v___x_1705_, v_tag_1720_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___boxed(lean_object* v_cls_1725_, lean_object* v_msg_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v_res_1732_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0(v_cls_1725_, v_msg_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
v_res_1732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1732_, 0, _res.v0);
}
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
return v_res_1732_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1736_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_1737_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___lam__1___closed__1));
v___x_1738_ = l_Lean_Name_append(v___x_1737_, v___x_1736_);
return v___x_1738_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__4(void){
_start:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___lam__1___closed__3));
v___x_1741_ = l_Lean_stringToMessageData(v___x_1740_);
return v___x_1741_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__6(void){
_start:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1743_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___lam__1___closed__5));
v___x_1744_ = l_Lean_stringToMessageData(v___x_1743_);
return v___x_1744_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__8(void){
_start:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1746_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___lam__1___closed__7));
v___x_1747_ = l_Lean_stringToMessageData(v___x_1746_);
return v___x_1747_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__10(void){
_start:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1749_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___lam__1___closed__9));
v___x_1750_ = l_Lean_stringToMessageData(v___x_1749_);
return v___x_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_foldProjs___lam__1(lean_object* v_e_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
lean_object* v___y_1758_; 
if (lean_ptr_tag(v_e_1751_) == 11)
{
lean_object* v_typeName_1776_; lean_object* v_idx_1777_; lean_object* v_struct_1778_; lean_object* v___x_1779_; lean_object* v_env_1780_; lean_object* v___x_1781_; 
v_typeName_1776_ = lean_ctor_get(v_e_1751_, 0);
v_idx_1777_ = lean_ctor_get(v_e_1751_, 1);
v_struct_1778_ = lean_ctor_get(v_e_1751_, 2);
v___x_1779_ = lean_st_ref_get(v___y_1755_);
v_env_1780_ = lean_ctor_get(v___x_1779_, 0);
lean_inc_ref(v_env_1780_);
lean_dec(v___x_1779_);
lean_inc(v_typeName_1776_);
v___x_1781_ = l_Lean_getStructureInfo_x3f(v_env_1780_, v_typeName_1776_);
lean_dec_ref(v_env_1780_);
if (lean_obj_tag(v___x_1781_) == 1)
{
lean_object* v_val_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1830_; 
v_val_1782_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1830_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1830_ == 0)
{
v___x_1784_ = v___x_1781_;
v_isShared_1785_ = v_isSharedCheck_1830_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_val_1782_);
lean_dec(v___x_1781_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1830_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v_fieldNames_1786_; lean_object* v___x_1787_; uint8_t v___x_1788_; 
v_fieldNames_1786_ = lean_ctor_get(v_val_1782_, 1);
lean_inc_ref(v_fieldNames_1786_);
lean_dec(v_val_1782_);
v___x_1787_ = lean_array_get_size(v_fieldNames_1786_);
v___x_1788_ = lean_nat_dec_lt(v_idx_1777_, v___x_1787_);
if (v___x_1788_ == 0)
{
lean_object* v_toCold_1789_; lean_object* v_options_1790_; uint8_t v_hasTrace_1791_; 
lean_dec_ref(v_fieldNames_1786_);
v_toCold_1789_ = lean_ctor_get(v___y_1754_, 0);
v_options_1790_ = lean_ctor_get(v_toCold_1789_, 2);
v_hasTrace_1791_ = lean_ctor_get_uint8(v_options_1790_, sizeof(void*)*1);
if (v_hasTrace_1791_ == 0)
{
lean_del_object(v___x_1784_);
goto v___jp_1773_;
}
else
{
lean_object* v_inheritedTraceOptions_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v_inheritedTraceOptions_1792_ = lean_ctor_get(v_toCold_1789_, 11);
v___x_1793_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_1794_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__2, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__2_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__2);
v___x_1795_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1792_, v_options_1790_, v___x_1794_);
if (v___x_1795_ == 0)
{
lean_del_object(v___x_1784_);
goto v___jp_1773_;
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1799_; 
v___x_1796_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__4, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__4_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__4);
v___x_1797_ = l_Nat_reprFast(v_idx_1777_);
if (v_isShared_1785_ == 0)
{
lean_ctor_set_tag(v___x_1784_, 3);
lean_ctor_set(v___x_1784_, 0, v___x_1797_);
v___x_1799_ = v___x_1784_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1797_);
v___x_1799_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___y_1806_; uint8_t v___y_1807_; 
v___x_1800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1799_);
v___x_1801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1796_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__6, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__6_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__6);
v___x_1803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
lean_inc_ref(v_e_1751_);
v___x_1804_ = l_Lean_indentExpr(v_e_1751_);
v___x_1805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1803_);
lean_ctor_set(v___x_1805_, 1, v___x_1804_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0(v___x_1793_, v___x_1805_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
v___y_1806_ = _res.v0;
v___y_1807_ = _res.v1;
}
if (v___y_1807_ == 0)
{
lean_dec(v___y_1806_);
goto v___jp_1773_;
}
else
{
uint8_t v_tag_1808_; 
lean_dec_ref_known(v_e_1751_, 3);
v_tag_1808_ = 1;
struct lean_results_1 _res = {v___y_1806_, v_tag_1808_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1810_; uint8_t v_transparency_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; uint8_t v___x_1814_; 
lean_inc_ref(v_struct_1778_);
lean_inc(v_idx_1777_);
lean_del_object(v___x_1784_);
lean_dec_ref_known(v_e_1751_, 3);
v___x_1810_ = l_Lean_Meta_Context_config(v___y_1752_);
v_transparency_1811_ = lean_ctor_get_uint8(v___x_1810_, 9);
lean_dec_ref(v___x_1810_);
v___x_1812_ = lean_array_fget(v_fieldNames_1786_, v_idx_1777_);
lean_dec(v_idx_1777_);
lean_dec_ref(v_fieldNames_1786_);
v___x_1813_ = 1;
v___x_1814_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1811_, v___x_1813_);
if (v___x_1814_ == 0)
{
lean_object* v_keyedConfig_1815_; uint8_t v_trackZetaDelta_1816_; lean_object* v_zetaDeltaSet_1817_; lean_object* v_lctx_1818_; lean_object* v_localInstances_1819_; lean_object* v_defEqCtx_x3f_1820_; lean_object* v_synthPendingDepth_1821_; lean_object* v_customCanUnfoldPredicate_x3f_1822_; uint8_t v_univApprox_1823_; uint8_t v_inTypeClassResolution_1824_; uint8_t v_cacheInferType_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
v_keyedConfig_1815_ = lean_ctor_get(v___y_1752_, 0);
v_trackZetaDelta_1816_ = lean_ctor_get_uint8(v___y_1752_, sizeof(void*)*7);
v_zetaDeltaSet_1817_ = lean_ctor_get(v___y_1752_, 1);
v_lctx_1818_ = lean_ctor_get(v___y_1752_, 2);
v_localInstances_1819_ = lean_ctor_get(v___y_1752_, 3);
v_defEqCtx_x3f_1820_ = lean_ctor_get(v___y_1752_, 4);
v_synthPendingDepth_1821_ = lean_ctor_get(v___y_1752_, 5);
v_customCanUnfoldPredicate_x3f_1822_ = lean_ctor_get(v___y_1752_, 6);
v_univApprox_1823_ = lean_ctor_get_uint8(v___y_1752_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1824_ = lean_ctor_get_uint8(v___y_1752_, sizeof(void*)*7 + 2);
v_cacheInferType_1825_ = lean_ctor_get_uint8(v___y_1752_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1815_);
v___x_1826_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1813_, v_keyedConfig_1815_);
lean_inc(v_customCanUnfoldPredicate_x3f_1822_);
lean_inc(v_synthPendingDepth_1821_);
lean_inc(v_defEqCtx_x3f_1820_);
lean_inc_ref(v_localInstances_1819_);
lean_inc_ref(v_lctx_1818_);
lean_inc(v_zetaDeltaSet_1817_);
v___x_1827_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1827_, 0, v___x_1826_);
lean_ctor_set(v___x_1827_, 1, v_zetaDeltaSet_1817_);
lean_ctor_set(v___x_1827_, 2, v_lctx_1818_);
lean_ctor_set(v___x_1827_, 3, v_localInstances_1819_);
lean_ctor_set(v___x_1827_, 4, v_defEqCtx_x3f_1820_);
lean_ctor_set(v___x_1827_, 5, v_synthPendingDepth_1821_);
lean_ctor_set(v___x_1827_, 6, v_customCanUnfoldPredicate_x3f_1822_);
lean_ctor_set_uint8(v___x_1827_, sizeof(void*)*7, v_trackZetaDelta_1816_);
lean_ctor_set_uint8(v___x_1827_, sizeof(void*)*7 + 1, v_univApprox_1823_);
lean_ctor_set_uint8(v___x_1827_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1824_);
lean_ctor_set_uint8(v___x_1827_, sizeof(void*)*7 + 3, v_cacheInferType_1825_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_struct_1778_, v___x_1812_, v___x_1827_, v___y_1753_, v___y_1754_, v___y_1755_);
v___x_1828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1828_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1827_, 7);
v___y_1758_ = v___x_1828_;
goto v___jp_1757_;
}
else
{
lean_object* v___x_1829_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_struct_1778_, v___x_1812_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
v___x_1829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1829_, 0, _res.v0);
}
v___y_1758_ = v___x_1829_;
goto v___jp_1757_;
}
}
}
}
else
{
lean_object* v_toCold_1831_; lean_object* v_options_1832_; uint8_t v_hasTrace_1833_; 
lean_dec(v___x_1781_);
v_toCold_1831_ = lean_ctor_get(v___y_1754_, 0);
v_options_1832_ = lean_ctor_get(v_toCold_1831_, 2);
v_hasTrace_1833_ = lean_ctor_get_uint8(v_options_1832_, sizeof(void*)*1);
if (v_hasTrace_1833_ == 0)
{
goto v___jp_1770_;
}
else
{
lean_object* v_inheritedTraceOptions_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; uint8_t v___x_1837_; 
v_inheritedTraceOptions_1834_ = lean_ctor_get(v_toCold_1831_, 11);
v___x_1835_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_1836_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__2, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__2_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__2);
v___x_1837_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1834_, v_options_1832_, v___x_1836_);
if (v___x_1837_ == 0)
{
goto v___jp_1770_;
}
else
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___y_1845_; uint8_t v___y_1846_; 
v___x_1838_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__8, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__8_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__8);
lean_inc(v_typeName_1776_);
v___x_1839_ = l_Lean_MessageData_ofName(v_typeName_1776_);
v___x_1840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1838_);
lean_ctor_set(v___x_1840_, 1, v___x_1839_);
v___x_1841_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__10, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__10_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__10);
v___x_1842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1840_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
lean_inc_ref(v_e_1751_);
v___x_1843_ = l_Lean_indentExpr(v_e_1751_);
v___x_1844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v___x_1843_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0(v___x_1835_, v___x_1844_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
lean_dec(v___y_1845_);
goto v___jp_1770_;
}
else
{
uint8_t v_tag_1847_; 
lean_dec_ref_known(v_e_1751_, 3);
v_tag_1847_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1847_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1848_; uint8_t v_tag_1849_; 
v___x_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1848_, 0, v_e_1751_);
v_tag_1849_ = 0;
struct lean_results_1 _res = {v___x_1848_, v_tag_1849_};
return _res;
}
v___jp_1757_:
{
if (lean_ptr_tag(v___y_1758_) == 0)
{
lean_object* v_a_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1767_; 
v_a_1759_ = lean_ctor_get(v___y_1758_, 0);
v_isSharedCheck_1767_ = !lean_is_exclusive(v___y_1758_);
if (v_isSharedCheck_1767_ == 0)
{
v___x_1761_ = v___y_1758_;
v_isShared_1762_ = v_isSharedCheck_1767_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_a_1759_);
lean_dec(v___y_1758_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1767_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1764_; 
if (v_isShared_1762_ == 0)
{
lean_ctor_set_tag(v___x_1761_, 1);
v___x_1764_ = v___x_1761_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v_a_1759_);
v___x_1764_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
uint8_t v_tag_1765_; 
v_tag_1765_ = 0;
struct lean_results_1 _res = {v___x_1764_, v_tag_1765_};
return _res;
}
}
}
else
{
lean_object* v_a_1768_; uint8_t v_tag_1769_; 
v_a_1768_ = lean_ctor_get(v___y_1758_, 0);
lean_inc(v_a_1768_);
lean_dec_ref_known(v___y_1758_, 1);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v_a_1768_, v_tag_1769_};
return _res;
}
}
v___jp_1770_:
{
lean_object* v___x_1771_; uint8_t v_tag_1772_; 
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v_e_1751_);
v_tag_1772_ = 0;
struct lean_results_1 _res = {v___x_1771_, v_tag_1772_};
return _res;
}
v___jp_1773_:
{
lean_object* v___x_1774_; uint8_t v_tag_1775_; 
v___x_1774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1774_, 0, v_e_1751_);
v_tag_1775_ = 0;
struct lean_results_1 _res = {v___x_1774_, v_tag_1775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_foldProjs___lam__1___boxed(lean_object* v_e_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_){
_start:
{
lean_object* v_res_1856_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_foldProjs___lam__1(v_e_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec(v___y_1854_);
lean_dec_ref(v___y_1853_);
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
return v_res_1856_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_foldProjs(lean_object* v_e_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_){
_start:
{
lean_object* v___f_1866_; lean_object* v___x_1867_; 
v___f_1866_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___closed__0));
v___x_1867_ = lean_find_expr(v___f_1866_, v_e_1860_);
if (!lean_is_scalar(v___x_1867_))
{
lean_object* v___f_1869_; lean_object* v_post_1870_; uint8_t v___x_1871_; 
lean_dec_ref_known(v___x_1867_, 1);
v___f_1869_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___closed__1));
v_post_1870_ = ((lean_object*)(l_Lean_Meta_Sym_foldProjs___closed__2));
v___x_1871_ = 0;
return l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0(v_e_1860_, v___f_1869_, v_post_1870_, v___x_1871_, v___x_1871_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_);
}
else
{
uint8_t v_tag_1868_; 
v_tag_1868_ = 0;
struct lean_results_1 _res = {v_e_1860_, v_tag_1868_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_foldProjs___boxed(lean_object* v_e_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_foldProjs(v_e_1874_, v_a_1875_, v_a_1876_, v_a_1877_, v_a_1878_);
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
lean_dec(v_a_1878_);
lean_dec_ref(v_a_1877_);
lean_dec(v_a_1876_);
lean_dec_ref(v_a_1875_);
return v_res_1880_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__2(void){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = lean_box(0);
v___x_1885_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__1));
v___x_1886_ = l_Lean_mkConst(v___x_1885_, v___x_1884_);
return v___x_1886_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__5(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1890_ = lean_box(0);
v___x_1891_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__4));
v___x_1892_ = l_Lean_mkConst(v___x_1891_, v___x_1890_);
return v___x_1892_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__9(void){
_start:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___x_1898_ = lean_box(0);
v___x_1899_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__8));
v___x_1900_ = l_Lean_mkConst(v___x_1899_, v___x_1898_);
return v___x_1900_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__12(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1905_ = lean_box(0);
v___x_1906_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__11));
v___x_1907_ = l_Lean_mkConst(v___x_1906_, v___x_1905_);
return v___x_1907_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__13(void){
_start:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1908_ = lean_unsigned_to_nat(0u);
v___x_1909_ = l_Lean_mkNatLit(v___x_1908_);
return v___x_1909_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__17(void){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1915_ = lean_box(0);
v___x_1916_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__16));
v___x_1917_ = l_Lean_mkConst(v___x_1916_, v___x_1915_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs(lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1920_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__2, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__2_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__2);
v___x_1921_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1920_, v_a_1918_, v_a_1919_);
if (lean_ptr_tag(v___x_1921_) == 0)
{
lean_object* v_a_1922_; lean_object* v_a_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
v_a_1922_ = lean_ctor_get(v___x_1921_, 0);
lean_inc(v_a_1922_);
v_a_1923_ = lean_ctor_get(v___x_1921_, 1);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___x_1921_, 2);
v___x_1924_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__5, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__5_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__5);
v___x_1925_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1924_, v_a_1918_, v_a_1923_);
if (lean_ptr_tag(v___x_1925_) == 0)
{
lean_object* v_a_1926_; lean_object* v_a_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
v_a_1926_ = lean_ctor_get(v___x_1925_, 0);
lean_inc(v_a_1926_);
v_a_1927_ = lean_ctor_get(v___x_1925_, 1);
lean_inc(v_a_1927_);
lean_dec_ref_known(v___x_1925_, 2);
v___x_1928_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__9, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__9_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__9);
v___x_1929_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1928_, v_a_1918_, v_a_1927_);
if (lean_ptr_tag(v___x_1929_) == 0)
{
lean_object* v_a_1930_; lean_object* v_a_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v_a_1930_ = lean_ctor_get(v___x_1929_, 0);
lean_inc(v_a_1930_);
v_a_1931_ = lean_ctor_get(v___x_1929_, 1);
lean_inc(v_a_1931_);
lean_dec_ref_known(v___x_1929_, 2);
v___x_1932_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__12, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__12_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__12);
v___x_1933_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1932_, v_a_1918_, v_a_1931_);
if (lean_ptr_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v_a_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_a_1934_);
v_a_1935_ = lean_ctor_get(v___x_1933_, 1);
lean_inc(v_a_1935_);
lean_dec_ref_known(v___x_1933_, 2);
v___x_1936_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__13, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__13_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__13);
v___x_1937_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1936_, v_a_1918_, v_a_1935_);
if (lean_ptr_tag(v___x_1937_) == 0)
{
lean_object* v_a_1938_; lean_object* v_a_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v_a_1938_ = lean_ctor_get(v___x_1937_, 0);
lean_inc(v_a_1938_);
v_a_1939_ = lean_ctor_get(v___x_1937_, 1);
lean_inc(v_a_1939_);
lean_dec_ref_known(v___x_1937_, 2);
v___x_1940_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__17, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__17_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___closed__17);
v___x_1941_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1940_, v_a_1918_, v_a_1939_);
if (lean_ptr_tag(v___x_1941_) == 0)
{
lean_object* v_a_1942_; lean_object* v_a_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v_a_1942_ = lean_ctor_get(v___x_1941_, 0);
lean_inc(v_a_1942_);
v_a_1943_ = lean_ctor_get(v___x_1941_, 1);
lean_inc(v_a_1943_);
lean_dec_ref_known(v___x_1941_, 2);
v___x_1944_ = l_Lean_Int_mkType;
v___x_1945_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v___x_1944_, v_a_1918_, v_a_1943_);
if (lean_ptr_tag(v___x_1945_) == 0)
{
lean_object* v_a_1946_; lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1955_; 
v_a_1946_ = lean_ctor_get(v___x_1945_, 0);
v_a_1947_ = lean_ctor_get(v___x_1945_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1949_ = v___x_1945_;
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_inc(v_a_1946_);
lean_dec(v___x_1945_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1951_; lean_object* v___x_1953_; 
v___x_1951_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1951_, 0, v_a_1926_);
lean_ctor_set(v___x_1951_, 1, v_a_1922_);
lean_ctor_set(v___x_1951_, 2, v_a_1938_);
lean_ctor_set(v___x_1951_, 3, v_a_1934_);
lean_ctor_set(v___x_1951_, 4, v_a_1930_);
lean_ctor_set(v___x_1951_, 5, v_a_1942_);
lean_ctor_set(v___x_1951_, 6, v_a_1946_);
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 0, v___x_1951_);
v___x_1953_ = v___x_1949_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1951_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_a_1947_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
else
{
lean_object* v_a_1956_; lean_object* v_a_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1964_; 
lean_dec(v_a_1942_);
lean_dec(v_a_1938_);
lean_dec(v_a_1934_);
lean_dec(v_a_1930_);
lean_dec(v_a_1926_);
lean_dec(v_a_1922_);
v_a_1956_ = lean_ctor_get(v___x_1945_, 0);
v_a_1957_ = lean_ctor_get(v___x_1945_, 1);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1959_ = v___x_1945_;
v_isShared_1960_ = v_isSharedCheck_1964_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_a_1957_);
lean_inc(v_a_1956_);
lean_dec(v___x_1945_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1964_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1962_; 
if (v_isShared_1960_ == 0)
{
v___x_1962_ = v___x_1959_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v_a_1956_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v_a_1957_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
return v___x_1962_;
}
}
}
}
else
{
lean_object* v_a_1965_; lean_object* v_a_1966_; lean_object* v___x_1968_; uint8_t v_isShared_1969_; uint8_t v_isSharedCheck_1973_; 
lean_dec(v_a_1938_);
lean_dec(v_a_1934_);
lean_dec(v_a_1930_);
lean_dec(v_a_1926_);
lean_dec(v_a_1922_);
v_a_1965_ = lean_ctor_get(v___x_1941_, 0);
v_a_1966_ = lean_ctor_get(v___x_1941_, 1);
v_isSharedCheck_1973_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1973_ == 0)
{
v___x_1968_ = v___x_1941_;
v_isShared_1969_ = v_isSharedCheck_1973_;
goto v_resetjp_1967_;
}
else
{
lean_inc(v_a_1966_);
lean_inc(v_a_1965_);
lean_dec(v___x_1941_);
v___x_1968_ = lean_box(0);
v_isShared_1969_ = v_isSharedCheck_1973_;
goto v_resetjp_1967_;
}
v_resetjp_1967_:
{
lean_object* v___x_1971_; 
if (v_isShared_1969_ == 0)
{
v___x_1971_ = v___x_1968_;
goto v_reusejp_1970_;
}
else
{
lean_object* v_reuseFailAlloc_1972_; 
v_reuseFailAlloc_1972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1972_, 0, v_a_1965_);
lean_ctor_set(v_reuseFailAlloc_1972_, 1, v_a_1966_);
v___x_1971_ = v_reuseFailAlloc_1972_;
goto v_reusejp_1970_;
}
v_reusejp_1970_:
{
return v___x_1971_;
}
}
}
}
else
{
lean_object* v_a_1974_; lean_object* v_a_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_1982_; 
lean_dec(v_a_1934_);
lean_dec(v_a_1930_);
lean_dec(v_a_1926_);
lean_dec(v_a_1922_);
v_a_1974_ = lean_ctor_get(v___x_1937_, 0);
v_a_1975_ = lean_ctor_get(v___x_1937_, 1);
v_isSharedCheck_1982_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_1982_ == 0)
{
v___x_1977_ = v___x_1937_;
v_isShared_1978_ = v_isSharedCheck_1982_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_a_1975_);
lean_inc(v_a_1974_);
lean_dec(v___x_1937_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_1982_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
lean_object* v___x_1980_; 
if (v_isShared_1978_ == 0)
{
v___x_1980_ = v___x_1977_;
goto v_reusejp_1979_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v_a_1974_);
lean_ctor_set(v_reuseFailAlloc_1981_, 1, v_a_1975_);
v___x_1980_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1979_;
}
v_reusejp_1979_:
{
return v___x_1980_;
}
}
}
}
else
{
lean_object* v_a_1983_; lean_object* v_a_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1991_; 
lean_dec(v_a_1930_);
lean_dec(v_a_1926_);
lean_dec(v_a_1922_);
v_a_1983_ = lean_ctor_get(v___x_1933_, 0);
v_a_1984_ = lean_ctor_get(v___x_1933_, 1);
v_isSharedCheck_1991_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1986_ = v___x_1933_;
v_isShared_1987_ = v_isSharedCheck_1991_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_a_1984_);
lean_inc(v_a_1983_);
lean_dec(v___x_1933_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1991_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1989_; 
if (v_isShared_1987_ == 0)
{
v___x_1989_ = v___x_1986_;
goto v_reusejp_1988_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_a_1983_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v_a_1984_);
v___x_1989_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1988_;
}
v_reusejp_1988_:
{
return v___x_1989_;
}
}
}
}
else
{
lean_object* v_a_1992_; lean_object* v_a_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2000_; 
lean_dec(v_a_1926_);
lean_dec(v_a_1922_);
v_a_1992_ = lean_ctor_get(v___x_1929_, 0);
v_a_1993_ = lean_ctor_get(v___x_1929_, 1);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1995_ = v___x_1929_;
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_a_1993_);
lean_inc(v_a_1992_);
lean_dec(v___x_1929_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1998_; 
if (v_isShared_1996_ == 0)
{
v___x_1998_ = v___x_1995_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_a_1992_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_a_1993_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
}
else
{
lean_object* v_a_2001_; lean_object* v_a_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2009_; 
lean_dec(v_a_1922_);
v_a_2001_ = lean_ctor_get(v___x_1925_, 0);
v_a_2002_ = lean_ctor_get(v___x_1925_, 1);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1925_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_2004_ = v___x_1925_;
v_isShared_2005_ = v_isSharedCheck_2009_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_a_2002_);
lean_inc(v_a_2001_);
lean_dec(v___x_1925_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2009_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v___x_2007_; 
if (v_isShared_2005_ == 0)
{
v___x_2007_ = v___x_2004_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_a_2001_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v_a_2002_);
v___x_2007_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
return v___x_2007_;
}
}
}
}
else
{
lean_object* v_a_2010_; lean_object* v_a_2011_; lean_object* v___x_2013_; uint8_t v_isShared_2014_; uint8_t v_isSharedCheck_2018_; 
v_a_2010_ = lean_ctor_get(v___x_1921_, 0);
v_a_2011_ = lean_ctor_get(v___x_1921_, 1);
v_isSharedCheck_2018_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_2018_ == 0)
{
v___x_2013_ = v___x_1921_;
v_isShared_2014_ = v_isSharedCheck_2018_;
goto v_resetjp_2012_;
}
else
{
lean_inc(v_a_2011_);
lean_inc(v_a_2010_);
lean_dec(v___x_1921_);
v___x_2013_ = lean_box(0);
v_isShared_2014_ = v_isSharedCheck_2018_;
goto v_resetjp_2012_;
}
v_resetjp_2012_:
{
lean_object* v___x_2016_; 
if (v_isShared_2014_ == 0)
{
v___x_2016_ = v___x_2013_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v_a_2010_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v_a_2011_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs___boxed(lean_object* v_a_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v_res_2021_; 
v_res_2021_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs(v_a_2019_, v_a_2020_);
lean_dec_ref(v_a_2019_);
return v_res_2021_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Sym_SymM_run_spec__0(lean_object* v_opts_2022_, lean_object* v_opt_2023_){
_start:
{
lean_object* v_name_2024_; lean_object* v_defValue_2025_; lean_object* v_map_2026_; lean_object* v___x_2027_; 
v_name_2024_ = lean_ctor_get(v_opt_2023_, 0);
v_defValue_2025_ = lean_ctor_get(v_opt_2023_, 1);
v_map_2026_ = lean_ctor_get(v_opts_2022_, 0);
v___x_2027_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2026_, v_name_2024_);
if (!lean_is_scalar(v___x_2027_))
{
lean_object* v_val_2029_; 
v_val_2029_ = lean_ctor_get(v___x_2027_, 0);
lean_inc(v_val_2029_);
lean_dec_ref_known(v___x_2027_, 1);
if (lean_obj_tag(v_val_2029_) == 1)
{
uint8_t v_v_2030_; 
v_v_2030_ = lean_ctor_get_uint8(v_val_2029_, 0);
lean_dec_ref_known(v_val_2029_, 0);
return v_v_2030_;
}
else
{
uint8_t v___x_2031_; 
lean_dec(v_val_2029_);
v___x_2031_ = lean_unbox(v_defValue_2025_);
return v___x_2031_;
}
}
else
{
uint8_t v___x_2028_; 
v___x_2028_ = lean_unbox(v_defValue_2025_);
return v___x_2028_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Sym_SymM_run_spec__0___boxed(lean_object* v_opts_2032_, lean_object* v_opt_2033_){
_start:
{
uint8_t v_res_2034_; lean_object* v_r_2035_; 
v_res_2034_ = l_Lean_Option_get___at___00Lean_Meta_Sym_SymM_run_spec__0(v_opts_2032_, v_opt_2033_);
lean_dec_ref(v_opt_2033_);
lean_dec_ref(v_opts_2032_);
v_r_2035_ = lean_box(v_res_2034_);
return v_r_2035_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2036_; 
v___x_2036_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2036_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; 
v___x_2037_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0);
v___x_2038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2037_);
return v___x_2038_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg(){
_start:
{
lean_object* v___x_2040_; 
v___x_2040_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__1);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___boxed(lean_object* v___dummy_2041_){
_start:
{
lean_object* v_res_2042_; 
v_res_2042_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg();
return v_res_2042_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2043_; 
v___x_2043_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg();
return v___x_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1(lean_object* v_00_u03b2_2044_){
_start:
{
lean_object* v___x_2045_; 
v___x_2045_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0);
return v___x_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2(lean_object* v_msg_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_){
_start:
{
lean_object* v___f_2053_; lean_object* v___x_1962__overap_2054_; lean_object* v___x_2055_; 
v___f_2053_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2___closed__0));
v___x_1962__overap_2054_ = lean_panic_fn_borrowed(v___f_2053_, v_msg_2047_);
lean_inc(v___y_2051_);
lean_inc_ref(v___y_2050_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2048_);
v___x_2055_ = lean_apply_5(v___x_1962__overap_2054_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2055_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2055_);
lean_dec_ref(v___x_2055_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2___boxed(lean_object* v_msg_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_){
_start:
{
lean_object* v_res_2062_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2(v_msg_2056_, v___y_2057_, v___y_2058_, v___y_2059_, v___y_2060_);
v_res_2062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2062_, 0, _res.v0);
}
lean_dec(v___y_2060_);
lean_dec_ref(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec_ref(v___y_2057_);
return v_res_2062_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_SymM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___redArg___closed__0);
v___x_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
return v___x_2064_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_SymM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1);
v___x_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
lean_ctor_set(v___x_2066_, 1, v___x_2065_);
return v___x_2066_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_SymM_run___redArg___closed__5(void){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2070_ = ((lean_object*)(l_Lean_Meta_Sym_SymM_run___redArg___closed__4));
v___x_2071_ = lean_unsigned_to_nat(19u);
v___x_2072_ = lean_unsigned_to_nat(309u);
v___x_2073_ = ((lean_object*)(l_Lean_Meta_Sym_SymM_run___redArg___closed__3));
v___x_2074_ = ((lean_object*)(l_Lean_Meta_Sym_SymM_run___redArg___closed__2));
v___x_2075_ = l_mkPanicMessageWithDecl(v___x_2074_, v___x_2073_, v___x_2072_, v___x_2071_, v___x_2070_);
return v___x_2075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymM_run___redArg(lean_object* v_x_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v_fst_2083_; lean_object* v_snd_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___x_2111_; lean_object* v_env_2112_; uint8_t v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v___x_2111_ = lean_st_ref_get(v_a_2080_);
v_env_2112_ = lean_ctor_get(v___x_2111_, 0);
lean_inc_ref(v_env_2112_);
lean_dec(v___x_2111_);
v___x_2113_ = 0;
v___x_2114_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2114_, 0, v_env_2112_);
lean_ctor_set_uint8(v___x_2114_, sizeof(void*)*1, v___x_2113_);
lean_ctor_set_uint8(v___x_2114_, sizeof(void*)*1 + 1, v___x_2113_);
v___x_2115_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0);
v___x_2116_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_mkSharedExprs(v___x_2114_, v___x_2115_);
lean_dec_ref_known(v___x_2114_, 1);
if (lean_ptr_tag(v___x_2116_) == 0)
{
lean_object* v_a_2117_; lean_object* v_a_2118_; 
v_a_2117_ = lean_ctor_get(v___x_2116_, 0);
lean_inc(v_a_2117_);
v_a_2118_ = lean_ctor_get(v___x_2116_, 1);
lean_inc(v_a_2118_);
lean_dec_ref_known(v___x_2116_, 2);
v_fst_2083_ = v_a_2117_;
v_snd_2084_ = v_a_2118_;
v___y_2085_ = v_a_2077_;
v___y_2086_ = v_a_2078_;
v___y_2087_ = v_a_2079_;
v___y_2088_ = v_a_2080_;
goto v___jp_2082_;
}
else
{
lean_object* v___x_2119_; lean_object* v___y_2120_; uint8_t v___y_2121_; 
lean_dec_ref_known(v___x_2116_, 2);
v___x_2119_ = lean_obj_once(&l_Lean_Meta_Sym_SymM_run___redArg___closed__5, &l_Lean_Meta_Sym_SymM_run___redArg___closed__5_once, _init_l_Lean_Meta_Sym_SymM_run___redArg___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_SymM_run_spec__2(v___x_2119_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_);
v___y_2120_ = _res.v0;
v___y_2121_ = _res.v1;
}
if (v___y_2121_ == 0)
{
lean_object* v_fst_2122_; lean_object* v_snd_2123_; 
v_fst_2122_ = lean_ctor_get(v___y_2120_, 0);
lean_inc(v_fst_2122_);
v_snd_2123_ = lean_ctor_get(v___y_2120_, 1);
lean_inc(v_snd_2123_);
lean_dec(v___y_2120_);
v_fst_2083_ = v_fst_2122_;
v_snd_2084_ = v_snd_2123_;
v___y_2085_ = v_a_2077_;
v___y_2086_ = v_a_2078_;
v___y_2087_ = v_a_2079_;
v___y_2088_ = v_a_2080_;
goto v___jp_2082_;
}
else
{
uint8_t v_tag_2124_; 
lean_dec_ref(v_x_2076_);
v_tag_2124_ = 1;
struct lean_results_1 _res = {v___y_2120_, v_tag_2124_};
return _res;
}
}
v___jp_2082_:
{
lean_object* v_ref_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; uint8_t v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
v_ref_2089_ = lean_ctor_get(v___y_2087_, 2);
v___x_2090_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2087_);
v___x_2091_ = l_Lean_Meta_Sym_sym_debug;
v___x_2092_ = l_Lean_Option_get___at___00Lean_Meta_Sym_SymM_run_spec__0(v___x_2090_, v___x_2091_);
lean_dec_ref(v___x_2090_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymExtensions_mkInitialStates();
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2095_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedConfig_default___closed__0));
v___x_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2096_, 0, v_fst_2083_);
lean_ctor_set(v___x_2096_, 1, v___x_2095_);
v___x_2097_ = lean_obj_once(&l_Lean_Meta_Sym_SymM_run___redArg___closed__0, &l_Lean_Meta_Sym_SymM_run___redArg___closed__0_once, _init_l_Lean_Meta_Sym_SymM_run___redArg___closed__0);
v___x_2098_ = lean_box(0);
v___x_2099_ = lean_obj_once(&l_Lean_Meta_Sym_SymM_run___redArg___closed__1, &l_Lean_Meta_Sym_SymM_run___redArg___closed__1_once, _init_l_Lean_Meta_Sym_SymM_run___redArg___closed__1);
v___x_2100_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v___x_2100_, 0, v_snd_2084_);
lean_ctor_set(v___x_2100_, 1, v___x_2097_);
lean_ctor_set(v___x_2100_, 2, v___x_2097_);
lean_ctor_set(v___x_2100_, 3, v___x_2097_);
lean_ctor_set(v___x_2100_, 4, v___x_2097_);
lean_ctor_set(v___x_2100_, 5, v___x_2097_);
lean_ctor_set(v___x_2100_, 6, v___x_2097_);
lean_ctor_set(v___x_2100_, 7, v___x_2097_);
lean_ctor_set(v___x_2100_, 8, v___x_2097_);
lean_ctor_set(v___x_2100_, 9, v___y_2093_);
lean_ctor_set(v___x_2100_, 10, v___x_2098_);
lean_ctor_set(v___x_2100_, 11, v___x_2099_);
lean_ctor_set(v___x_2100_, 12, v___x_2097_);
lean_ctor_set_uint8(v___x_2100_, sizeof(void*)*13, v___x_2092_);
v___x_2101_ = lean_st_mk_ref(v___x_2100_);
lean_inc(v___y_2088_);
lean_inc_ref(v___y_2087_);
lean_inc(v___y_2086_);
lean_inc_ref(v___y_2085_);
lean_inc(v___x_2101_);
v___x_2102_ = lean_apply_7(v_x_2076_, v___x_2096_, v___x_2101_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, lean_box(0));
if (lean_ptr_tag(v___x_2102_) == 0)
{
lean_object* v_a_2103_; lean_object* v___x_2104_; uint8_t v_tag_2105_; 
v_a_2103_ = lean_ctor_get(v___x_2102_, 0);
lean_inc(v_a_2103_);
lean_dec_ref_known(v___x_2102_, 1);
v___x_2104_ = lean_st_ref_get(v___x_2101_);
lean_dec(v___x_2101_);
lean_dec(v___x_2104_);
v_tag_2105_ = 0;
struct lean_results_1 _res = {v_a_2103_, v_tag_2105_};
return _res;
}
else
{
lean_dec(v___x_2101_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2102_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2102_);
lean_dec_ref(v___x_2102_);
return _res;
}
}
else
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v_tag_2110_; 
lean_dec_ref(v_snd_2084_);
lean_dec_ref(v_fst_2083_);
lean_dec_ref(v_x_2076_);
v___x_2106_ = lean_io_error_to_string(v___y_2093_);
v___x_2107_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2106_);
v___x_2108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2107_);
lean_inc(v_ref_2089_);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v_ref_2089_);
lean_ctor_set(v___x_2109_, 1, v___x_2108_);
v_tag_2110_ = 1;
struct lean_results_1 _res = {v___x_2109_, v_tag_2110_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymM_run___redArg___boxed(lean_object* v_x_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_){
_start:
{
lean_object* v_res_2131_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v_x_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_);
v_res_2131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2131_, 0, _res.v0);
}
lean_dec(v_a_2129_);
lean_dec_ref(v_a_2128_);
lean_dec(v_a_2127_);
lean_dec_ref(v_a_2126_);
return v_res_2131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymM_run(lean_object* v_00_u03b1_2132_, lean_object* v_x_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_){
_start:
{
return l_Lean_Meta_Sym_SymM_run___redArg(v_x_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymM_run___boxed(lean_object* v_00_u03b1_2141_, lean_object* v_x_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_){
_start:
{
lean_object* v_res_2148_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run(v_00_u03b1_2141_, v_x_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v_res_2148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2148_, 0, _res.v0);
}
lean_dec(v_a_2146_);
lean_dec_ref(v_a_2145_);
lean_dec(v_a_2144_);
lean_dec_ref(v_a_2143_);
return v_res_2148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getSharedExprs___redArg(lean_object* v_a_2149_){
_start:
{
lean_object* v_sharedExprs_2151_; uint8_t v_tag_2152_; 
v_sharedExprs_2151_ = lean_ctor_get(v_a_2149_, 0);
v_tag_2152_ = 0;
lean_inc_ref(v_sharedExprs_2151_);
struct lean_results_1 _res = {v_sharedExprs_2151_, v_tag_2152_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getSharedExprs___redArg___boxed(lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
lean_object* v_res_2155_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2153_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec_ref(v_a_2153_);
return v_res_2155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getSharedExprs(lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_){
_start:
{
return l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2156_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getSharedExprs___boxed(lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
lean_object* v_res_2172_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs(v_a_2165_, v_a_2166_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_);
v_res_2172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2172_, 0, _res.v0);
}
lean_dec(v_a_2170_);
lean_dec_ref(v_a_2169_);
lean_dec(v_a_2168_);
lean_dec_ref(v_a_2167_);
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
return v_res_2172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object* v_a_2173_){
_start:
{
lean_object* v___y_2175_; uint8_t v___y_2176_; lean_object* v_trueExpr_2177_; uint8_t v_tag_2178_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2173_);
v___y_2175_ = _res.v0;
v___y_2176_ = _res.v1;
}
v_trueExpr_2177_ = lean_ctor_get(v___y_2175_, 0);
lean_inc_ref(v_trueExpr_2177_);
lean_dec(v___y_2175_);
v_tag_2178_ = 0;
struct lean_results_1 _res = {v_trueExpr_2177_, v_tag_2178_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getTrueExpr___redArg___boxed(lean_object* v_a_2179_, lean_object* v_a_2180_){
_start:
{
lean_object* v_res_2181_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_2179_);
v_res_2181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2181_, 0, _res.v0);
}
lean_dec_ref(v_a_2179_);
return v_res_2181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr(lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_){
_start:
{
return l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_2182_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getTrueExpr___boxed(lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_){
_start:
{
lean_object* v_res_2198_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr(v_a_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_);
v_res_2198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2198_, 0, _res.v0);
}
lean_dec(v_a_2196_);
lean_dec_ref(v_a_2195_);
lean_dec(v_a_2194_);
lean_dec_ref(v_a_2193_);
lean_dec(v_a_2192_);
lean_dec_ref(v_a_2191_);
return v_res_2198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr___redArg(lean_object* v_e_2199_, lean_object* v_a_2200_){
_start:
{
lean_object* v___y_2202_; uint8_t v___y_2203_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_2200_);
v___y_2202_ = _res.v0;
v___y_2203_ = _res.v1;
}
if (v___y_2203_ == 0)
{
size_t v___x_2204_; size_t v___x_2205_; uint8_t v___x_2206_; uint8_t v_tag_2207_; lean_object* v___x_2208_; 
v___x_2204_ = lean_ptr_addr(v_e_2199_);
v___x_2205_ = lean_ptr_addr(v___y_2202_);
lean_dec(v___y_2202_);
v___x_2206_ = lean_usize_dec_eq(v___x_2204_, v___x_2205_);
v_tag_2207_ = 0;
v___x_2208_ = lean_box(v___x_2206_);
struct lean_results_1 _res = {v___x_2208_, v_tag_2207_};
return _res;
}
else
{
uint8_t v_tag_2209_; 
v_tag_2209_ = 1;
struct lean_results_1 _res = {v___y_2202_, v_tag_2209_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isTrueExpr___redArg___boxed(lean_object* v_e_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_){
_start:
{
lean_object* v_res_2213_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_2210_, v_a_2211_);
v_res_2213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2213_, 0, _res.v0);
}
lean_dec_ref(v_a_2211_);
lean_dec_ref(v_e_2210_);
return v_res_2213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr(lean_object* v_e_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_){
_start:
{
return l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_2214_, v_a_2215_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isTrueExpr___boxed(lean_object* v_e_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_){
_start:
{
lean_object* v_res_2232_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr(v_e_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_);
v_res_2232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2232_, 0, _res.v0);
}
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
lean_dec(v_a_2228_);
lean_dec_ref(v_a_2227_);
lean_dec(v_a_2226_);
lean_dec_ref(v_a_2225_);
lean_dec_ref(v_e_2224_);
return v_res_2232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object* v_a_2233_){
_start:
{
lean_object* v___y_2235_; uint8_t v___y_2236_; lean_object* v_falseExpr_2237_; uint8_t v_tag_2238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2233_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
v_falseExpr_2237_ = lean_ctor_get(v___y_2235_, 1);
lean_inc_ref(v_falseExpr_2237_);
lean_dec(v___y_2235_);
v_tag_2238_ = 0;
struct lean_results_1 _res = {v_falseExpr_2237_, v_tag_2238_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getFalseExpr___redArg___boxed(lean_object* v_a_2239_, lean_object* v_a_2240_){
_start:
{
lean_object* v_res_2241_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_2239_);
v_res_2241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2241_, 0, _res.v0);
}
lean_dec_ref(v_a_2239_);
return v_res_2241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr(lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_){
_start:
{
return l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_2242_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getFalseExpr___boxed(lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v_res_2258_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr(v_a_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_, v_a_2256_);
v_res_2258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2258_, 0, _res.v0);
}
lean_dec(v_a_2256_);
lean_dec_ref(v_a_2255_);
lean_dec(v_a_2254_);
lean_dec_ref(v_a_2253_);
lean_dec(v_a_2252_);
lean_dec_ref(v_a_2251_);
return v_res_2258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object* v_e_2259_, lean_object* v_a_2260_){
_start:
{
lean_object* v___y_2262_; uint8_t v___y_2263_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_2260_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
size_t v___x_2264_; size_t v___x_2265_; uint8_t v___x_2266_; uint8_t v_tag_2267_; lean_object* v___x_2268_; 
v___x_2264_ = lean_ptr_addr(v_e_2259_);
v___x_2265_ = lean_ptr_addr(v___y_2262_);
lean_dec(v___y_2262_);
v___x_2266_ = lean_usize_dec_eq(v___x_2264_, v___x_2265_);
v_tag_2267_ = 0;
v___x_2268_ = lean_box(v___x_2266_);
struct lean_results_1 _res = {v___x_2268_, v_tag_2267_};
return _res;
}
else
{
uint8_t v_tag_2269_; 
v_tag_2269_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2269_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isFalseExpr___redArg___boxed(lean_object* v_e_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_){
_start:
{
lean_object* v_res_2273_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_2270_, v_a_2271_);
v_res_2273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2273_, 0, _res.v0);
}
lean_dec_ref(v_a_2271_);
lean_dec_ref(v_e_2270_);
return v_res_2273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr(lean_object* v_e_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_){
_start:
{
return l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_2274_, v_a_2275_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isFalseExpr___boxed(lean_object* v_e_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_){
_start:
{
lean_object* v_res_2292_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr(v_e_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_);
v_res_2292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2292_, 0, _res.v0);
}
lean_dec(v_a_2290_);
lean_dec_ref(v_a_2289_);
lean_dec(v_a_2288_);
lean_dec_ref(v_a_2287_);
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
lean_dec_ref(v_e_2284_);
return v_res_2292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object* v_a_2293_){
_start:
{
lean_object* v___y_2295_; uint8_t v___y_2296_; lean_object* v_btrueExpr_2297_; uint8_t v_tag_2298_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2293_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
v_btrueExpr_2297_ = lean_ctor_get(v___y_2295_, 3);
lean_inc_ref(v_btrueExpr_2297_);
lean_dec(v___y_2295_);
v_tag_2298_ = 0;
struct lean_results_1 _res = {v_btrueExpr_2297_, v_tag_2298_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolTrueExpr___redArg___boxed(lean_object* v_a_2299_, lean_object* v_a_2300_){
_start:
{
lean_object* v_res_2301_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_2299_);
v_res_2301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2301_, 0, _res.v0);
}
lean_dec_ref(v_a_2299_);
return v_res_2301_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr(lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_){
_start:
{
return l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_2302_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolTrueExpr___boxed(lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_){
_start:
{
lean_object* v_res_2318_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr(v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_, v_a_2316_);
v_res_2318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2318_, 0, _res.v0);
}
lean_dec(v_a_2316_);
lean_dec_ref(v_a_2315_);
lean_dec(v_a_2314_);
lean_dec_ref(v_a_2313_);
lean_dec(v_a_2312_);
lean_dec_ref(v_a_2311_);
return v_res_2318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolTrueExpr___redArg(lean_object* v_e_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v___y_2322_; uint8_t v___y_2323_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_2320_);
v___y_2322_ = _res.v0;
v___y_2323_ = _res.v1;
}
if (v___y_2323_ == 0)
{
size_t v___x_2324_; size_t v___x_2325_; uint8_t v___x_2326_; uint8_t v_tag_2327_; lean_object* v___x_2328_; 
v___x_2324_ = lean_ptr_addr(v_e_2319_);
v___x_2325_ = lean_ptr_addr(v___y_2322_);
lean_dec(v___y_2322_);
v___x_2326_ = lean_usize_dec_eq(v___x_2324_, v___x_2325_);
v_tag_2327_ = 0;
v___x_2328_ = lean_box(v___x_2326_);
struct lean_results_1 _res = {v___x_2328_, v_tag_2327_};
return _res;
}
else
{
uint8_t v_tag_2329_; 
v_tag_2329_ = 1;
struct lean_results_1 _res = {v___y_2322_, v_tag_2329_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolTrueExpr___redArg___boxed(lean_object* v_e_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_){
_start:
{
lean_object* v_res_2333_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolTrueExpr___redArg(v_e_2330_, v_a_2331_);
v_res_2333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2333_, 0, _res.v0);
}
lean_dec_ref(v_a_2331_);
lean_dec_ref(v_e_2330_);
return v_res_2333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolTrueExpr(lean_object* v_e_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_){
_start:
{
return l_Lean_Meta_Sym_isBoolTrueExpr___redArg(v_e_2334_, v_a_2335_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolTrueExpr___boxed(lean_object* v_e_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_){
_start:
{
lean_object* v_res_2352_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolTrueExpr(v_e_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_);
v_res_2352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2352_, 0, _res.v0);
}
lean_dec(v_a_2350_);
lean_dec_ref(v_a_2349_);
lean_dec(v_a_2348_);
lean_dec_ref(v_a_2347_);
lean_dec(v_a_2346_);
lean_dec_ref(v_a_2345_);
lean_dec_ref(v_e_2344_);
return v_res_2352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object* v_a_2353_){
_start:
{
lean_object* v___y_2355_; uint8_t v___y_2356_; lean_object* v_bfalseExpr_2357_; uint8_t v_tag_2358_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2353_);
v___y_2355_ = _res.v0;
v___y_2356_ = _res.v1;
}
v_bfalseExpr_2357_ = lean_ctor_get(v___y_2355_, 4);
lean_inc_ref(v_bfalseExpr_2357_);
lean_dec(v___y_2355_);
v_tag_2358_ = 0;
struct lean_results_1 _res = {v_bfalseExpr_2357_, v_tag_2358_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolFalseExpr___redArg___boxed(lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
lean_object* v_res_2361_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_2359_);
v_res_2361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2361_, 0, _res.v0);
}
lean_dec_ref(v_a_2359_);
return v_res_2361_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr(lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_){
_start:
{
return l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_2362_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getBoolFalseExpr___boxed(lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_){
_start:
{
lean_object* v_res_2378_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr(v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
v_res_2378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2378_, 0, _res.v0);
}
lean_dec(v_a_2376_);
lean_dec_ref(v_a_2375_);
lean_dec(v_a_2374_);
lean_dec_ref(v_a_2373_);
lean_dec(v_a_2372_);
lean_dec_ref(v_a_2371_);
return v_res_2378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolFalseExpr___redArg(lean_object* v_e_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v___y_2382_; uint8_t v___y_2383_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_2380_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
if (v___y_2383_ == 0)
{
size_t v___x_2384_; size_t v___x_2385_; uint8_t v___x_2386_; uint8_t v_tag_2387_; lean_object* v___x_2388_; 
v___x_2384_ = lean_ptr_addr(v_e_2379_);
v___x_2385_ = lean_ptr_addr(v___y_2382_);
lean_dec(v___y_2382_);
v___x_2386_ = lean_usize_dec_eq(v___x_2384_, v___x_2385_);
v_tag_2387_ = 0;
v___x_2388_ = lean_box(v___x_2386_);
struct lean_results_1 _res = {v___x_2388_, v_tag_2387_};
return _res;
}
else
{
uint8_t v_tag_2389_; 
v_tag_2389_ = 1;
struct lean_results_1 _res = {v___y_2382_, v_tag_2389_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolFalseExpr___redArg___boxed(lean_object* v_e_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_){
_start:
{
lean_object* v_res_2393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolFalseExpr___redArg(v_e_2390_, v_a_2391_);
v_res_2393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2393_, 0, _res.v0);
}
lean_dec_ref(v_a_2391_);
lean_dec_ref(v_e_2390_);
return v_res_2393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isBoolFalseExpr(lean_object* v_e_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_){
_start:
{
return l_Lean_Meta_Sym_isBoolFalseExpr___redArg(v_e_2394_, v_a_2395_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isBoolFalseExpr___boxed(lean_object* v_e_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_){
_start:
{
lean_object* v_res_2412_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolFalseExpr(v_e_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
v_res_2412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2412_, 0, _res.v0);
}
lean_dec(v_a_2410_);
lean_dec_ref(v_a_2409_);
lean_dec(v_a_2408_);
lean_dec_ref(v_a_2407_);
lean_dec(v_a_2406_);
lean_dec_ref(v_a_2405_);
lean_dec_ref(v_e_2404_);
return v_res_2412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getNatZeroExpr___redArg(lean_object* v_a_2413_){
_start:
{
lean_object* v___y_2415_; uint8_t v___y_2416_; lean_object* v_natZExpr_2417_; uint8_t v_tag_2418_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2413_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
v_natZExpr_2417_ = lean_ctor_get(v___y_2415_, 2);
lean_inc_ref(v_natZExpr_2417_);
lean_dec(v___y_2415_);
v_tag_2418_ = 0;
struct lean_results_1 _res = {v_natZExpr_2417_, v_tag_2418_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getNatZeroExpr___redArg___boxed(lean_object* v_a_2419_, lean_object* v_a_2420_){
_start:
{
lean_object* v_res_2421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getNatZeroExpr___redArg(v_a_2419_);
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
lean_dec_ref(v_a_2419_);
return v_res_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getNatZeroExpr(lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_){
_start:
{
return l_Lean_Meta_Sym_getNatZeroExpr___redArg(v_a_2422_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getNatZeroExpr___boxed(lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_){
_start:
{
lean_object* v_res_2438_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getNatZeroExpr(v_a_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_);
v_res_2438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2438_, 0, _res.v0);
}
lean_dec(v_a_2436_);
lean_dec_ref(v_a_2435_);
lean_dec(v_a_2434_);
lean_dec_ref(v_a_2433_);
lean_dec(v_a_2432_);
lean_dec_ref(v_a_2431_);
return v_res_2438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getOrderingEqExpr___redArg(lean_object* v_a_2439_){
_start:
{
lean_object* v___y_2441_; uint8_t v___y_2442_; lean_object* v_ordEqExpr_2443_; uint8_t v_tag_2444_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2439_);
v___y_2441_ = _res.v0;
v___y_2442_ = _res.v1;
}
v_ordEqExpr_2443_ = lean_ctor_get(v___y_2441_, 5);
lean_inc_ref(v_ordEqExpr_2443_);
lean_dec(v___y_2441_);
v_tag_2444_ = 0;
struct lean_results_1 _res = {v_ordEqExpr_2443_, v_tag_2444_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getOrderingEqExpr___redArg___boxed(lean_object* v_a_2445_, lean_object* v_a_2446_){
_start:
{
lean_object* v_res_2447_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getOrderingEqExpr___redArg(v_a_2445_);
v_res_2447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2447_, 0, _res.v0);
}
lean_dec_ref(v_a_2445_);
return v_res_2447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getOrderingEqExpr(lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_){
_start:
{
return l_Lean_Meta_Sym_getOrderingEqExpr___redArg(v_a_2448_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getOrderingEqExpr___boxed(lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_){
_start:
{
lean_object* v_res_2464_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getOrderingEqExpr(v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
v_res_2464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2464_, 0, _res.v0);
}
lean_dec(v_a_2462_);
lean_dec_ref(v_a_2461_);
lean_dec(v_a_2460_);
lean_dec_ref(v_a_2459_);
lean_dec(v_a_2458_);
lean_dec_ref(v_a_2457_);
return v_res_2464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIntExpr___redArg(lean_object* v_a_2465_){
_start:
{
lean_object* v___y_2467_; uint8_t v___y_2468_; lean_object* v_intExpr_2469_; uint8_t v_tag_2470_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getSharedExprs___redArg(v_a_2465_);
v___y_2467_ = _res.v0;
v___y_2468_ = _res.v1;
}
v_intExpr_2469_ = lean_ctor_get(v___y_2467_, 6);
lean_inc_ref(v_intExpr_2469_);
lean_dec(v___y_2467_);
v_tag_2470_ = 0;
struct lean_results_1 _res = {v_intExpr_2469_, v_tag_2470_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIntExpr___redArg___boxed(lean_object* v_a_2471_, lean_object* v_a_2472_){
_start:
{
lean_object* v_res_2473_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIntExpr___redArg(v_a_2471_);
v_res_2473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2473_, 0, _res.v0);
}
lean_dec_ref(v_a_2471_);
return v_res_2473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIntExpr(lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_){
_start:
{
return l_Lean_Meta_Sym_getIntExpr___redArg(v_a_2474_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIntExpr___boxed(lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_){
_start:
{
lean_object* v_res_2490_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIntExpr(v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_);
v_res_2490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2490_, 0, _res.v0);
}
lean_dec(v_a_2488_);
lean_dec_ref(v_a_2487_);
lean_dec(v_a_2486_);
lean_dec_ref(v_a_2485_);
lean_dec(v_a_2484_);
lean_dec_ref(v_a_2483_);
return v_res_2490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object* v_k_2491_, lean_object* v_ctx_2492_, lean_object* v_a_2493_){
_start:
{
lean_object* v___x_2495_; lean_object* v_share_2496_; lean_object* v_maxFVar_2497_; lean_object* v_proofInstInfo_2498_; lean_object* v_proofInstInfoFVar_2499_; lean_object* v_letValue_2500_; lean_object* v_inferType_2501_; lean_object* v_getLevel_2502_; lean_object* v_congrInfo_2503_; lean_object* v_defEqI_2504_; lean_object* v_extensions_2505_; lean_object* v_issues_2506_; lean_object* v_canon_2507_; lean_object* v_instanceOverrides_2508_; uint8_t v_debug_2509_; lean_object* v___x_2511_; uint8_t v_isShared_2512_; uint8_t v_isSharedCheck_2573_; 
v___x_2495_ = lean_st_ref_take(v_a_2493_);
v_share_2496_ = lean_ctor_get(v___x_2495_, 0);
v_maxFVar_2497_ = lean_ctor_get(v___x_2495_, 1);
v_proofInstInfo_2498_ = lean_ctor_get(v___x_2495_, 2);
v_proofInstInfoFVar_2499_ = lean_ctor_get(v___x_2495_, 3);
v_letValue_2500_ = lean_ctor_get(v___x_2495_, 4);
v_inferType_2501_ = lean_ctor_get(v___x_2495_, 5);
v_getLevel_2502_ = lean_ctor_get(v___x_2495_, 6);
v_congrInfo_2503_ = lean_ctor_get(v___x_2495_, 7);
v_defEqI_2504_ = lean_ctor_get(v___x_2495_, 8);
v_extensions_2505_ = lean_ctor_get(v___x_2495_, 9);
v_issues_2506_ = lean_ctor_get(v___x_2495_, 10);
v_canon_2507_ = lean_ctor_get(v___x_2495_, 11);
v_instanceOverrides_2508_ = lean_ctor_get(v___x_2495_, 12);
v_debug_2509_ = lean_ctor_get_uint8(v___x_2495_, sizeof(void*)*13);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2511_ = v___x_2495_;
v_isShared_2512_ = v_isSharedCheck_2573_;
goto v_resetjp_2510_;
}
else
{
lean_inc(v_instanceOverrides_2508_);
lean_inc(v_canon_2507_);
lean_inc(v_issues_2506_);
lean_inc(v_extensions_2505_);
lean_inc(v_defEqI_2504_);
lean_inc(v_congrInfo_2503_);
lean_inc(v_getLevel_2502_);
lean_inc(v_inferType_2501_);
lean_inc(v_letValue_2500_);
lean_inc(v_proofInstInfoFVar_2499_);
lean_inc(v_proofInstInfo_2498_);
lean_inc(v_maxFVar_2497_);
lean_inc(v_share_2496_);
lean_dec(v___x_2495_);
v___x_2511_ = lean_box(0);
v_isShared_2512_ = v_isSharedCheck_2573_;
goto v_resetjp_2510_;
}
v_resetjp_2510_:
{
lean_object* v___x_2513_; lean_object* v___x_2515_; 
v___x_2513_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Sym_SymM_run_spec__1___closed__0);
if (v_isShared_2512_ == 0)
{
lean_ctor_set(v___x_2511_, 0, v___x_2513_);
v___x_2515_ = v___x_2511_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2513_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v_maxFVar_2497_);
lean_ctor_set(v_reuseFailAlloc_2572_, 2, v_proofInstInfo_2498_);
lean_ctor_set(v_reuseFailAlloc_2572_, 3, v_proofInstInfoFVar_2499_);
lean_ctor_set(v_reuseFailAlloc_2572_, 4, v_letValue_2500_);
lean_ctor_set(v_reuseFailAlloc_2572_, 5, v_inferType_2501_);
lean_ctor_set(v_reuseFailAlloc_2572_, 6, v_getLevel_2502_);
lean_ctor_set(v_reuseFailAlloc_2572_, 7, v_congrInfo_2503_);
lean_ctor_set(v_reuseFailAlloc_2572_, 8, v_defEqI_2504_);
lean_ctor_set(v_reuseFailAlloc_2572_, 9, v_extensions_2505_);
lean_ctor_set(v_reuseFailAlloc_2572_, 10, v_issues_2506_);
lean_ctor_set(v_reuseFailAlloc_2572_, 11, v_canon_2507_);
lean_ctor_set(v_reuseFailAlloc_2572_, 12, v_instanceOverrides_2508_);
lean_ctor_set_uint8(v_reuseFailAlloc_2572_, sizeof(void*)*13, v_debug_2509_);
v___x_2515_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
lean_object* v___x_2516_; lean_object* v___x_2517_; 
v___x_2516_ = lean_st_ref_put(v_a_2493_, v___x_2515_);
v___x_2517_ = lean_apply_2(v_k_2491_, v_ctx_2492_, v_share_2496_);
if (lean_ptr_tag(v___x_2517_) == 0)
{
lean_object* v_a_2518_; lean_object* v_a_2519_; lean_object* v___x_2520_; lean_object* v_maxFVar_2521_; lean_object* v_proofInstInfo_2522_; lean_object* v_proofInstInfoFVar_2523_; lean_object* v_letValue_2524_; lean_object* v_inferType_2525_; lean_object* v_getLevel_2526_; lean_object* v_congrInfo_2527_; lean_object* v_defEqI_2528_; lean_object* v_extensions_2529_; lean_object* v_issues_2530_; lean_object* v_canon_2531_; lean_object* v_instanceOverrides_2532_; uint8_t v_debug_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2543_; 
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2518_);
v_a_2519_ = lean_ctor_get(v___x_2517_, 1);
lean_inc(v_a_2519_);
lean_dec_ref_known(v___x_2517_, 2);
v___x_2520_ = lean_st_ref_take(v_a_2493_);
v_maxFVar_2521_ = lean_ctor_get(v___x_2520_, 1);
v_proofInstInfo_2522_ = lean_ctor_get(v___x_2520_, 2);
v_proofInstInfoFVar_2523_ = lean_ctor_get(v___x_2520_, 3);
v_letValue_2524_ = lean_ctor_get(v___x_2520_, 4);
v_inferType_2525_ = lean_ctor_get(v___x_2520_, 5);
v_getLevel_2526_ = lean_ctor_get(v___x_2520_, 6);
v_congrInfo_2527_ = lean_ctor_get(v___x_2520_, 7);
v_defEqI_2528_ = lean_ctor_get(v___x_2520_, 8);
v_extensions_2529_ = lean_ctor_get(v___x_2520_, 9);
v_issues_2530_ = lean_ctor_get(v___x_2520_, 10);
v_canon_2531_ = lean_ctor_get(v___x_2520_, 11);
v_instanceOverrides_2532_ = lean_ctor_get(v___x_2520_, 12);
v_debug_2533_ = lean_ctor_get_uint8(v___x_2520_, sizeof(void*)*13);
v_isSharedCheck_2543_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2543_ == 0)
{
lean_object* v_unused_2544_; 
v_unused_2544_ = lean_ctor_get(v___x_2520_, 0);
lean_dec(v_unused_2544_);
v___x_2535_ = v___x_2520_;
v_isShared_2536_ = v_isSharedCheck_2543_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_instanceOverrides_2532_);
lean_inc(v_canon_2531_);
lean_inc(v_issues_2530_);
lean_inc(v_extensions_2529_);
lean_inc(v_defEqI_2528_);
lean_inc(v_congrInfo_2527_);
lean_inc(v_getLevel_2526_);
lean_inc(v_inferType_2525_);
lean_inc(v_letValue_2524_);
lean_inc(v_proofInstInfoFVar_2523_);
lean_inc(v_proofInstInfo_2522_);
lean_inc(v_maxFVar_2521_);
lean_dec(v___x_2520_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2543_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v___x_2538_; 
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 0, v_a_2519_);
v___x_2538_ = v___x_2535_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v_a_2519_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_maxFVar_2521_);
lean_ctor_set(v_reuseFailAlloc_2542_, 2, v_proofInstInfo_2522_);
lean_ctor_set(v_reuseFailAlloc_2542_, 3, v_proofInstInfoFVar_2523_);
lean_ctor_set(v_reuseFailAlloc_2542_, 4, v_letValue_2524_);
lean_ctor_set(v_reuseFailAlloc_2542_, 5, v_inferType_2525_);
lean_ctor_set(v_reuseFailAlloc_2542_, 6, v_getLevel_2526_);
lean_ctor_set(v_reuseFailAlloc_2542_, 7, v_congrInfo_2527_);
lean_ctor_set(v_reuseFailAlloc_2542_, 8, v_defEqI_2528_);
lean_ctor_set(v_reuseFailAlloc_2542_, 9, v_extensions_2529_);
lean_ctor_set(v_reuseFailAlloc_2542_, 10, v_issues_2530_);
lean_ctor_set(v_reuseFailAlloc_2542_, 11, v_canon_2531_);
lean_ctor_set(v_reuseFailAlloc_2542_, 12, v_instanceOverrides_2532_);
lean_ctor_set_uint8(v_reuseFailAlloc_2542_, sizeof(void*)*13, v_debug_2533_);
v___x_2538_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
lean_object* v___x_2539_; lean_object* v___x_2540_; uint8_t v_tag_2541_; 
v___x_2539_ = lean_st_ref_put(v_a_2493_, v___x_2538_);
v___x_2540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2540_, 0, v_a_2518_);
v_tag_2541_ = 0;
struct lean_results_1 _res = {v___x_2540_, v_tag_2541_};
return _res;
}
}
}
else
{
lean_object* v_a_2545_; lean_object* v_a_2546_; lean_object* v___x_2547_; lean_object* v_maxFVar_2548_; lean_object* v_proofInstInfo_2549_; lean_object* v_proofInstInfoFVar_2550_; lean_object* v_letValue_2551_; lean_object* v_inferType_2552_; lean_object* v_getLevel_2553_; lean_object* v_congrInfo_2554_; lean_object* v_defEqI_2555_; lean_object* v_extensions_2556_; lean_object* v_issues_2557_; lean_object* v_canon_2558_; lean_object* v_instanceOverrides_2559_; uint8_t v_debug_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2570_; 
v_a_2545_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2545_);
v_a_2546_ = lean_ctor_get(v___x_2517_, 1);
lean_inc(v_a_2546_);
lean_dec_ref_known(v___x_2517_, 2);
v___x_2547_ = lean_st_ref_take(v_a_2493_);
v_maxFVar_2548_ = lean_ctor_get(v___x_2547_, 1);
v_proofInstInfo_2549_ = lean_ctor_get(v___x_2547_, 2);
v_proofInstInfoFVar_2550_ = lean_ctor_get(v___x_2547_, 3);
v_letValue_2551_ = lean_ctor_get(v___x_2547_, 4);
v_inferType_2552_ = lean_ctor_get(v___x_2547_, 5);
v_getLevel_2553_ = lean_ctor_get(v___x_2547_, 6);
v_congrInfo_2554_ = lean_ctor_get(v___x_2547_, 7);
v_defEqI_2555_ = lean_ctor_get(v___x_2547_, 8);
v_extensions_2556_ = lean_ctor_get(v___x_2547_, 9);
v_issues_2557_ = lean_ctor_get(v___x_2547_, 10);
v_canon_2558_ = lean_ctor_get(v___x_2547_, 11);
v_instanceOverrides_2559_ = lean_ctor_get(v___x_2547_, 12);
v_debug_2560_ = lean_ctor_get_uint8(v___x_2547_, sizeof(void*)*13);
v_isSharedCheck_2570_ = !lean_is_exclusive(v___x_2547_);
if (v_isSharedCheck_2570_ == 0)
{
lean_object* v_unused_2571_; 
v_unused_2571_ = lean_ctor_get(v___x_2547_, 0);
lean_dec(v_unused_2571_);
v___x_2562_ = v___x_2547_;
v_isShared_2563_ = v_isSharedCheck_2570_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_instanceOverrides_2559_);
lean_inc(v_canon_2558_);
lean_inc(v_issues_2557_);
lean_inc(v_extensions_2556_);
lean_inc(v_defEqI_2555_);
lean_inc(v_congrInfo_2554_);
lean_inc(v_getLevel_2553_);
lean_inc(v_inferType_2552_);
lean_inc(v_letValue_2551_);
lean_inc(v_proofInstInfoFVar_2550_);
lean_inc(v_proofInstInfo_2549_);
lean_inc(v_maxFVar_2548_);
lean_dec(v___x_2547_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2570_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2565_; 
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v_a_2546_);
v___x_2565_ = v___x_2562_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v_a_2546_);
lean_ctor_set(v_reuseFailAlloc_2569_, 1, v_maxFVar_2548_);
lean_ctor_set(v_reuseFailAlloc_2569_, 2, v_proofInstInfo_2549_);
lean_ctor_set(v_reuseFailAlloc_2569_, 3, v_proofInstInfoFVar_2550_);
lean_ctor_set(v_reuseFailAlloc_2569_, 4, v_letValue_2551_);
lean_ctor_set(v_reuseFailAlloc_2569_, 5, v_inferType_2552_);
lean_ctor_set(v_reuseFailAlloc_2569_, 6, v_getLevel_2553_);
lean_ctor_set(v_reuseFailAlloc_2569_, 7, v_congrInfo_2554_);
lean_ctor_set(v_reuseFailAlloc_2569_, 8, v_defEqI_2555_);
lean_ctor_set(v_reuseFailAlloc_2569_, 9, v_extensions_2556_);
lean_ctor_set(v_reuseFailAlloc_2569_, 10, v_issues_2557_);
lean_ctor_set(v_reuseFailAlloc_2569_, 11, v_canon_2558_);
lean_ctor_set(v_reuseFailAlloc_2569_, 12, v_instanceOverrides_2559_);
lean_ctor_set_uint8(v_reuseFailAlloc_2569_, sizeof(void*)*13, v_debug_2560_);
v___x_2565_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; uint8_t v_tag_2568_; 
v___x_2566_ = lean_st_ref_put(v_a_2493_, v___x_2565_);
v___x_2567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2567_, 0, v_a_2545_);
v_tag_2568_ = 0;
struct lean_results_1 _res = {v___x_2567_, v_tag_2568_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_runShareCommonM___redArg___boxed(lean_object* v_k_2574_, lean_object* v_ctx_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_){
_start:
{
lean_object* v_res_2578_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v_k_2574_, v_ctx_2575_, v_a_2576_);
v_res_2578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2578_, 0, _res.v0);
}
lean_dec(v_a_2576_);
return v_res_2578_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM(lean_object* v_00_u03b1_2579_, lean_object* v_k_2580_, lean_object* v_ctx_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_){
_start:
{
return l_Lean_Meta_Sym_runShareCommonM___redArg(v_k_2580_, v_ctx_2581_, v_a_2583_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_runShareCommonM___boxed(lean_object* v_00_u03b1_2591_, lean_object* v_k_2592_, lean_object* v_ctx_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v_res_2601_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM(v_00_u03b1_2591_, v_k_2592_, v_ctx_2593_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_, v_a_2598_, v_a_2599_);
v_res_2601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2601_, 0, _res.v0);
}
lean_dec(v_a_2599_);
lean_dec_ref(v_a_2598_);
lean_dec(v_a_2597_);
lean_dec_ref(v_a_2596_);
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___lam__0(lean_object* v_ctx_2602_){
_start:
{
lean_object* v_config_2603_; lean_object* v_sharedExprs_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2621_; 
v_config_2603_ = lean_ctor_get(v_ctx_2602_, 1);
v_sharedExprs_2604_ = lean_ctor_get(v_ctx_2602_, 0);
v_isSharedCheck_2621_ = !lean_is_exclusive(v_ctx_2602_);
if (v_isSharedCheck_2621_ == 0)
{
v___x_2606_ = v_ctx_2602_;
v_isShared_2607_ = v_isSharedCheck_2621_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_config_2603_);
lean_inc(v_sharedExprs_2604_);
lean_dec(v_ctx_2602_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2621_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
uint8_t v_verbose_2608_; uint8_t v_enforceUnfoldReducible_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2620_; 
v_verbose_2608_ = lean_ctor_get_uint8(v_config_2603_, 0);
v_enforceUnfoldReducible_2609_ = lean_ctor_get_uint8(v_config_2603_, 1);
v_isSharedCheck_2620_ = !lean_is_exclusive(v_config_2603_);
if (v_isSharedCheck_2620_ == 0)
{
v___x_2611_ = v_config_2603_;
v_isShared_2612_ = v_isSharedCheck_2620_;
goto v_resetjp_2610_;
}
else
{
lean_dec(v_config_2603_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2620_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
uint8_t v___x_2613_; lean_object* v___x_2615_; 
v___x_2613_ = 0;
if (v_isShared_2612_ == 0)
{
v___x_2615_ = v___x_2611_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2619_; 
v_reuseFailAlloc_2619_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_2619_, 0, v_verbose_2608_);
lean_ctor_set_uint8(v_reuseFailAlloc_2619_, 1, v_enforceUnfoldReducible_2609_);
v___x_2615_ = v_reuseFailAlloc_2619_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
lean_object* v___x_2617_; 
lean_ctor_set_uint8(v___x_2615_, 2, v___x_2613_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 1, v___x_2615_);
v___x_2617_ = v___x_2606_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_sharedExprs_2604_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v___x_2615_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg(lean_object* v_inst_2623_, lean_object* v_x_2624_){
_start:
{
lean_object* v___f_2625_; lean_object* v___x_2626_; 
v___f_2625_ = ((lean_object*)(l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___closed__0));
v___x_2626_ = lean_apply_3(v_inst_2623_, lean_box(0), v___f_2625_, v_x_2624_);
return v___x_2626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck(lean_object* v_m_2627_, lean_object* v_00_u03b1_2628_, lean_object* v_inst_2629_, lean_object* v_x_2630_){
_start:
{
lean_object* v___x_2631_; 
v___x_2631_ = l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg(v_inst_2629_, v_x_2630_);
return v___x_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___lam__0(lean_object* v_ctx_2632_){
_start:
{
lean_object* v_config_2633_; lean_object* v_sharedExprs_2634_; lean_object* v___x_2636_; uint8_t v_isShared_2637_; uint8_t v_isSharedCheck_2650_; 
v_config_2633_ = lean_ctor_get(v_ctx_2632_, 1);
v_sharedExprs_2634_ = lean_ctor_get(v_ctx_2632_, 0);
v_isSharedCheck_2650_ = !lean_is_exclusive(v_ctx_2632_);
if (v_isSharedCheck_2650_ == 0)
{
v___x_2636_ = v_ctx_2632_;
v_isShared_2637_ = v_isSharedCheck_2650_;
goto v_resetjp_2635_;
}
else
{
lean_inc(v_config_2633_);
lean_inc(v_sharedExprs_2634_);
lean_dec(v_ctx_2632_);
v___x_2636_ = lean_box(0);
v_isShared_2637_ = v_isSharedCheck_2650_;
goto v_resetjp_2635_;
}
v_resetjp_2635_:
{
uint8_t v_verbose_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2649_; 
v_verbose_2638_ = lean_ctor_get_uint8(v_config_2633_, 0);
v_isSharedCheck_2649_ = !lean_is_exclusive(v_config_2633_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2640_ = v_config_2633_;
v_isShared_2641_ = v_isSharedCheck_2649_;
goto v_resetjp_2639_;
}
else
{
lean_dec(v_config_2633_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2649_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
uint8_t v___x_2642_; lean_object* v___x_2644_; 
v___x_2642_ = 0;
if (v_isShared_2641_ == 0)
{
v___x_2644_ = v___x_2640_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_2648_, 0, v_verbose_2638_);
v___x_2644_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
lean_object* v___x_2646_; 
lean_ctor_set_uint8(v___x_2644_, 1, v___x_2642_);
lean_ctor_set_uint8(v___x_2644_, 2, v___x_2642_);
if (v_isShared_2637_ == 0)
{
lean_ctor_set(v___x_2636_, 1, v___x_2644_);
v___x_2646_ = v___x_2636_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v_sharedExprs_2634_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v___x_2644_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___redArg(lean_object* v_inst_2652_, lean_object* v_x_2653_){
_start:
{
lean_object* v___f_2654_; lean_object* v___x_2655_; 
v___f_2654_ = ((lean_object*)(l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___closed__0));
v___x_2655_ = lean_apply_3(v_inst_2652_, lean_box(0), v___f_2654_, v_x_2653_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks(lean_object* v_m_2656_, lean_object* v_00_u03b1_2657_, lean_object* v_inst_2658_, lean_object* v_x_2659_){
_start:
{
lean_object* v___x_2660_; 
v___x_2660_ = l_Lean_Meta_Sym_withoutShareCommonChecks___redArg(v_inst_2658_, v_x_2659_);
return v___x_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg(lean_object* v_a_2661_, lean_object* v_a_2662_){
_start:
{
lean_object* v_config_2664_; lean_object* v___x_2665_; lean_object* v_env_2666_; uint8_t v_enforceUnfoldReducible_2667_; uint8_t v_enforceFoldProjs_2668_; lean_object* v___x_2669_; uint8_t v_tag_2670_; 
v_config_2664_ = lean_ctor_get(v_a_2661_, 1);
v___x_2665_ = lean_st_ref_get(v_a_2662_);
v_env_2666_ = lean_ctor_get(v___x_2665_, 0);
lean_inc_ref(v_env_2666_);
lean_dec(v___x_2665_);
v_enforceUnfoldReducible_2667_ = lean_ctor_get_uint8(v_config_2664_, 1);
v_enforceFoldProjs_2668_ = lean_ctor_get_uint8(v_config_2664_, 2);
v___x_2669_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2669_, 0, v_env_2666_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*1, v_enforceUnfoldReducible_2667_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*1 + 1, v_enforceFoldProjs_2668_);
v_tag_2670_ = 0;
struct lean_results_1 _res = {v___x_2669_, v_tag_2670_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg___boxed(lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v_res_2674_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg(v_a_2671_, v_a_2672_);
v_res_2674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2674_, 0, _res.v0);
}
lean_dec(v_a_2672_);
lean_dec_ref(v_a_2671_);
return v_res_2674_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx(lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_){
_start:
{
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg(v_a_2675_, v_a_2680_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___boxed(lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_){
_start:
{
lean_object* v_res_2691_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx(v_a_2684_, v_a_2685_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_);
v_res_2691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2691_, 0, _res.v0);
}
lean_dec(v_a_2689_);
lean_dec_ref(v_a_2688_);
lean_dec(v_a_2687_);
lean_dec_ref(v_a_2686_);
lean_dec(v_a_2685_);
lean_dec_ref(v_a_2684_);
return v_res_2691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg(lean_object* v_e_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_){
_start:
{
lean_object* v_config_2699_; uint8_t v_enforceUnfoldReducible_2700_; uint8_t v_enforceFoldProjs_2701_; lean_object* v_e_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v_e_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; 
v_config_2699_ = lean_ctor_get(v_a_2693_, 1);
v_enforceUnfoldReducible_2700_ = lean_ctor_get_uint8(v_config_2699_, 1);
v_enforceFoldProjs_2701_ = lean_ctor_get_uint8(v_config_2699_, 2);
if (v_enforceUnfoldReducible_2700_ == 0)
{
v_e_2712_ = v_e_2692_;
v___y_2713_ = v_a_2694_;
v___y_2714_ = v_a_2695_;
v___y_2715_ = v_a_2696_;
v___y_2716_ = v_a_2697_;
goto v___jp_2711_;
}
else
{
lean_object* v___y_2719_; uint8_t v___y_2720_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_e_2692_, v_a_2694_, v_a_2695_, v_a_2696_, v_a_2697_);
v___y_2719_ = _res.v0;
v___y_2720_ = _res.v1;
}
if (v___y_2720_ == 0)
{
v_e_2712_ = v___y_2719_;
v___y_2713_ = v_a_2694_;
v___y_2714_ = v_a_2695_;
v___y_2715_ = v_a_2696_;
v___y_2716_ = v_a_2697_;
goto v___jp_2711_;
}
else
{
struct lean_results_1 _res = {v___y_2719_, v___y_2720_};
return _res;
}
}
v___jp_2702_:
{
if (v_enforceUnfoldReducible_2700_ == 0)
{
uint8_t v_tag_2708_; 
v_tag_2708_ = 0;
struct lean_results_1 _res = {v_e_2703_, v_tag_2708_};
return _res;
}
else
{
return l_Lean_Meta_Sym_unfoldReducible(v_e_2703_, v___y_2704_, v___y_2705_, v___y_2706_, v___y_2707_);
}
}
v___jp_2711_:
{
if (v_enforceFoldProjs_2701_ == 0)
{
v_e_2703_ = v_e_2712_;
v___y_2704_ = v___y_2713_;
v___y_2705_ = v___y_2714_;
v___y_2706_ = v___y_2715_;
v___y_2707_ = v___y_2716_;
goto v___jp_2702_;
}
else
{
lean_object* v___y_2717_; uint8_t v___y_2718_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_foldProjs(v_e_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
v___y_2717_ = _res.v0;
v___y_2718_ = _res.v1;
}
if (v___y_2718_ == 0)
{
v_e_2703_ = v___y_2717_;
v___y_2704_ = v___y_2713_;
v___y_2705_ = v___y_2714_;
v___y_2706_ = v___y_2715_;
v___y_2707_ = v___y_2716_;
goto v___jp_2702_;
}
else
{
struct lean_results_1 _res = {v___y_2717_, v___y_2718_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg___boxed(lean_object* v_e_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_){
_start:
{
lean_object* v_res_2728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg(v_e_2721_, v_a_2722_, v_a_2723_, v_a_2724_, v_a_2725_, v_a_2726_);
v_res_2728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2728_, 0, _res.v0);
}
lean_dec(v_a_2726_);
lean_dec_ref(v_a_2725_);
lean_dec(v_a_2724_);
lean_dec_ref(v_a_2723_);
lean_dec_ref(v_a_2722_);
return v_res_2728_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation(lean_object* v_e_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_){
_start:
{
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg(v_e_2729_, v_a_2730_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___boxed(lean_object* v_e_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_){
_start:
{
lean_object* v_res_2747_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation(v_e_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
v_res_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2747_, 0, _res.v0);
}
lean_dec(v_a_2745_);
lean_dec_ref(v_a_2744_);
lean_dec(v_a_2743_);
lean_dec_ref(v_a_2742_);
lean_dec(v_a_2741_);
lean_dec_ref(v_a_2740_);
return v_res_2747_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2748_; 
v___x_2748_ = l_instMonadEIO___redArg();
return v___x_2748_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1(lean_object* v_msg_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_){
_start:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v_toApplicative_2763_; lean_object* v___x_2765_; uint8_t v_isShared_2766_; uint8_t v_isSharedCheck_2826_; 
v___x_2761_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0, &l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0);
v___x_2762_ = l_StateRefT_x27_instMonad___redArg(v___x_2761_);
v_toApplicative_2763_ = lean_ctor_get(v___x_2762_, 0);
v_isSharedCheck_2826_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2826_ == 0)
{
lean_object* v_unused_2827_; 
v_unused_2827_ = lean_ctor_get(v___x_2762_, 1);
lean_dec(v_unused_2827_);
v___x_2765_ = v___x_2762_;
v_isShared_2766_ = v_isSharedCheck_2826_;
goto v_resetjp_2764_;
}
else
{
lean_inc(v_toApplicative_2763_);
lean_dec(v___x_2762_);
v___x_2765_ = lean_box(0);
v_isShared_2766_ = v_isSharedCheck_2826_;
goto v_resetjp_2764_;
}
v_resetjp_2764_:
{
lean_object* v_toFunctor_2767_; lean_object* v_toSeq_2768_; lean_object* v_toSeqLeft_2769_; lean_object* v_toSeqRight_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2824_; 
v_toFunctor_2767_ = lean_ctor_get(v_toApplicative_2763_, 0);
v_toSeq_2768_ = lean_ctor_get(v_toApplicative_2763_, 2);
v_toSeqLeft_2769_ = lean_ctor_get(v_toApplicative_2763_, 3);
v_toSeqRight_2770_ = lean_ctor_get(v_toApplicative_2763_, 4);
v_isSharedCheck_2824_ = !lean_is_exclusive(v_toApplicative_2763_);
if (v_isSharedCheck_2824_ == 0)
{
lean_object* v_unused_2825_; 
v_unused_2825_ = lean_ctor_get(v_toApplicative_2763_, 1);
lean_dec(v_unused_2825_);
v___x_2772_ = v_toApplicative_2763_;
v_isShared_2773_ = v_isSharedCheck_2824_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_toSeqRight_2770_);
lean_inc(v_toSeqLeft_2769_);
lean_inc(v_toSeq_2768_);
lean_inc(v_toFunctor_2767_);
lean_dec(v_toApplicative_2763_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2824_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v___f_2774_; lean_object* v___f_2775_; lean_object* v___f_2776_; lean_object* v___f_2777_; lean_object* v___x_2778_; lean_object* v___f_2779_; lean_object* v___f_2780_; lean_object* v___f_2781_; lean_object* v___x_2783_; 
v___f_2774_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__1));
v___f_2775_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2767_);
v___f_2776_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2776_, 0, v_toFunctor_2767_);
v___f_2777_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2777_, 0, v_toFunctor_2767_);
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___f_2776_);
lean_ctor_set(v___x_2778_, 1, v___f_2777_);
v___f_2779_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2779_, 0, v_toSeqRight_2770_);
v___f_2780_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2780_, 0, v_toSeqLeft_2769_);
v___f_2781_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2781_, 0, v_toSeq_2768_);
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 4, v___f_2779_);
lean_ctor_set(v___x_2772_, 3, v___f_2780_);
lean_ctor_set(v___x_2772_, 2, v___f_2781_);
lean_ctor_set(v___x_2772_, 1, v___f_2774_);
lean_ctor_set(v___x_2772_, 0, v___x_2778_);
v___x_2783_ = v___x_2772_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2778_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v___f_2774_);
lean_ctor_set(v_reuseFailAlloc_2823_, 2, v___f_2781_);
lean_ctor_set(v_reuseFailAlloc_2823_, 3, v___f_2780_);
lean_ctor_set(v_reuseFailAlloc_2823_, 4, v___f_2779_);
v___x_2783_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
lean_object* v___x_2785_; 
if (v_isShared_2766_ == 0)
{
lean_ctor_set(v___x_2765_, 1, v___f_2775_);
lean_ctor_set(v___x_2765_, 0, v___x_2783_);
v___x_2785_ = v___x_2765_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2783_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v___f_2775_);
v___x_2785_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; lean_object* v_toApplicative_2787_; lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2820_; 
v___x_2786_ = l_StateRefT_x27_instMonad___redArg(v___x_2785_);
v_toApplicative_2787_ = lean_ctor_get(v___x_2786_, 0);
v_isSharedCheck_2820_ = !lean_is_exclusive(v___x_2786_);
if (v_isSharedCheck_2820_ == 0)
{
lean_object* v_unused_2821_; 
v_unused_2821_ = lean_ctor_get(v___x_2786_, 1);
lean_dec(v_unused_2821_);
v___x_2789_ = v___x_2786_;
v_isShared_2790_ = v_isSharedCheck_2820_;
goto v_resetjp_2788_;
}
else
{
lean_inc(v_toApplicative_2787_);
lean_dec(v___x_2786_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2820_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v_toFunctor_2791_; lean_object* v_toSeq_2792_; lean_object* v_toSeqLeft_2793_; lean_object* v_toSeqRight_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2818_; 
v_toFunctor_2791_ = lean_ctor_get(v_toApplicative_2787_, 0);
v_toSeq_2792_ = lean_ctor_get(v_toApplicative_2787_, 2);
v_toSeqLeft_2793_ = lean_ctor_get(v_toApplicative_2787_, 3);
v_toSeqRight_2794_ = lean_ctor_get(v_toApplicative_2787_, 4);
v_isSharedCheck_2818_ = !lean_is_exclusive(v_toApplicative_2787_);
if (v_isSharedCheck_2818_ == 0)
{
lean_object* v_unused_2819_; 
v_unused_2819_ = lean_ctor_get(v_toApplicative_2787_, 1);
lean_dec(v_unused_2819_);
v___x_2796_ = v_toApplicative_2787_;
v_isShared_2797_ = v_isSharedCheck_2818_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_toSeqRight_2794_);
lean_inc(v_toSeqLeft_2793_);
lean_inc(v_toSeq_2792_);
lean_inc(v_toFunctor_2791_);
lean_dec(v_toApplicative_2787_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2818_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___f_2798_; lean_object* v___f_2799_; lean_object* v___f_2800_; lean_object* v___f_2801_; lean_object* v___x_2802_; lean_object* v___f_2803_; lean_object* v___f_2804_; lean_object* v___f_2805_; lean_object* v___x_2807_; 
v___f_2798_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__3));
v___f_2799_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2791_);
v___f_2800_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2800_, 0, v_toFunctor_2791_);
v___f_2801_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2801_, 0, v_toFunctor_2791_);
v___x_2802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2802_, 0, v___f_2800_);
lean_ctor_set(v___x_2802_, 1, v___f_2801_);
v___f_2803_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2803_, 0, v_toSeqRight_2794_);
v___f_2804_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2804_, 0, v_toSeqLeft_2793_);
v___f_2805_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2805_, 0, v_toSeq_2792_);
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 4, v___f_2803_);
lean_ctor_set(v___x_2796_, 3, v___f_2804_);
lean_ctor_set(v___x_2796_, 2, v___f_2805_);
lean_ctor_set(v___x_2796_, 1, v___f_2798_);
lean_ctor_set(v___x_2796_, 0, v___x_2802_);
v___x_2807_ = v___x_2796_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2817_, 1, v___f_2798_);
lean_ctor_set(v_reuseFailAlloc_2817_, 2, v___f_2805_);
lean_ctor_set(v_reuseFailAlloc_2817_, 3, v___f_2804_);
lean_ctor_set(v_reuseFailAlloc_2817_, 4, v___f_2803_);
v___x_2807_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
lean_object* v___x_2809_; 
if (v_isShared_2790_ == 0)
{
lean_ctor_set(v___x_2789_, 1, v___f_2799_);
lean_ctor_set(v___x_2789_, 0, v___x_2807_);
v___x_2809_ = v___x_2789_;
goto v_reusejp_2808_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v___x_2807_);
lean_ctor_set(v_reuseFailAlloc_2816_, 1, v___f_2799_);
v___x_2809_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2808_;
}
v_reusejp_2808_:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___f_2813_; lean_object* v___x_702__overap_2814_; lean_object* v___x_2815_; 
v___x_2810_ = l_StateRefT_x27_instMonad___redArg(v___x_2809_);
v___x_2811_ = l_Lean_instInhabitedExpr;
v___x_2812_ = l_instInhabitedOfMonad___redArg(v___x_2810_, v___x_2811_);
v___f_2813_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2813_, 0, v___x_2812_);
v___x_702__overap_2814_ = lean_panic_fn_borrowed(v___f_2813_, v_msg_2753_);
lean_dec_ref(v___f_2813_);
lean_inc(v___y_2759_);
lean_inc_ref(v___y_2758_);
lean_inc(v___y_2757_);
lean_inc_ref(v___y_2756_);
lean_inc(v___y_2755_);
lean_inc_ref(v___y_2754_);
v___x_2815_ = lean_apply_7(v___x_702__overap_2814_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_, v___y_2759_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2815_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2815_);
lean_dec_ref(v___x_2815_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___boxed(lean_object* v_msg_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_){
_start:
{
lean_object* v_res_2836_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1(v_msg_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_);
v_res_2836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2836_, 0, _res.v0);
}
lean_dec(v___y_2834_);
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2832_);
lean_dec_ref(v___y_2831_);
lean_dec(v___y_2830_);
lean_dec_ref(v___y_2829_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_2837_, lean_object* v_vals_2838_, lean_object* v_k_2839_, lean_object* v_miss_2840_, size_t v_i_2841_){
_start:
{
size_t v___x_2842_; uint8_t v___x_2843_; 
v___x_2842_ = lean_array_size(v_keys_2837_);
v___x_2843_ = lean_usize_dec_lt(v_i_2841_, v___x_2842_);
if (v___x_2843_ == 0)
{
lean_inc(v_miss_2840_);
return v_miss_2840_;
}
else
{
lean_object* v_key_2844_; uint8_t v___x_2845_; 
v_key_2844_ = lean_array_uget_borrowed(v_keys_2837_, v_i_2841_);
v___x_2845_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_2839_, v_key_2844_);
if (v___x_2845_ == 0)
{
size_t v___x_2846_; size_t v___x_2847_; 
v___x_2846_ = ((size_t)1ULL);
v___x_2847_ = lean_usize_add(v_i_2841_, v___x_2846_);
v_i_2841_ = v___x_2847_;
goto _start;
}
else
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; 
v___x_2849_ = lean_array_uget_borrowed(v_vals_2838_, v_i_2841_);
lean_inc(v___x_2849_);
lean_inc(v_key_2844_);
v___x_2850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2850_, 0, v_key_2844_);
lean_ctor_set(v___x_2850_, 1, v___x_2849_);
v___x_2851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2850_);
return v___x_2851_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_2852_, lean_object* v_vals_2853_, lean_object* v_k_2854_, lean_object* v_miss_2855_, lean_object* v_i_2856_){
_start:
{
size_t v_i_boxed_2857_; lean_object* v_res_2858_; 
v_i_boxed_2857_ = lean_unbox_usize(v_i_2856_);
lean_dec(v_i_2856_);
v_res_2858_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg(v_keys_2852_, v_vals_2853_, v_k_2854_, v_miss_2855_, v_i_boxed_2857_);
lean_dec(v_miss_2855_);
lean_dec_ref(v_k_2854_);
lean_dec_ref(v_vals_2853_);
lean_dec_ref(v_keys_2852_);
return v_res_2858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg(lean_object* v_x_2859_, size_t v_x_2860_, lean_object* v_x_2861_){
_start:
{
if (lean_ptr_tag(v_x_2859_) == 0)
{
lean_object* v_es_2862_; lean_object* v___x_2863_; size_t v___x_2864_; size_t v___x_2865_; lean_object* v_j_2866_; lean_object* v___x_2867_; 
v_es_2862_ = lean_ctor_get(v_x_2859_, 0);
v___x_2863_ = lean_box(2);
v___x_2864_ = ((size_t)31ULL);
v___x_2865_ = lean_usize_land(v_x_2860_, v___x_2864_);
v_j_2866_ = lean_usize_to_nat(v___x_2865_);
v___x_2867_ = lean_array_get_borrowed(v___x_2863_, v_es_2862_, v_j_2866_);
lean_dec(v_j_2866_);
switch(lean_obj_tag(v___x_2867_))
{
case 0:
{
lean_object* v_key_2868_; lean_object* v_val_2869_; uint8_t v___x_2870_; 
v_key_2868_ = lean_ctor_get(v___x_2867_, 0);
v_val_2869_ = lean_ctor_get(v___x_2867_, 1);
v___x_2870_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_2861_, v_key_2868_);
if (v___x_2870_ == 0)
{
lean_object* v___x_2871_; 
v___x_2871_ = lean_box(0);
return v___x_2871_;
}
else
{
lean_object* v___x_2872_; lean_object* v___x_2873_; 
lean_inc(v_val_2869_);
lean_inc(v_key_2868_);
v___x_2872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2872_, 0, v_key_2868_);
lean_ctor_set(v___x_2872_, 1, v_val_2869_);
v___x_2873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2872_);
return v___x_2873_;
}
}
case 1:
{
lean_object* v_node_2874_; size_t v___x_2875_; size_t v___x_2876_; 
v_node_2874_ = lean_ctor_get(v___x_2867_, 0);
v___x_2875_ = ((size_t)5ULL);
v___x_2876_ = lean_usize_shift_right(v_x_2860_, v___x_2875_);
v_x_2859_ = v_node_2874_;
v_x_2860_ = v___x_2876_;
goto _start;
}
case 2:
{
lean_object* v___x_2878_; 
v___x_2878_ = lean_box(0);
return v___x_2878_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2879_; lean_object* v_vs_2880_; lean_object* v___x_2881_; size_t v_i_2882_; lean_object* v___x_2883_; 
v_ks_2879_ = lean_ctor_get(v_x_2859_, 0);
v_vs_2880_ = lean_ctor_get(v_x_2859_, 1);
v___x_2881_ = lean_box(0);
v_i_2882_ = ((size_t)0ULL);
v___x_2883_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg(v_ks_2879_, v_vs_2880_, v_x_2861_, v___x_2881_, v_i_2882_);
return v___x_2883_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg___boxed(lean_object* v_x_2884_, lean_object* v_x_2885_, lean_object* v_x_2886_){
_start:
{
size_t v_x_1042__boxed_2887_; lean_object* v_res_2888_; 
v_x_1042__boxed_2887_ = lean_unbox_usize(v_x_2885_);
lean_dec(v_x_2885_);
v_res_2888_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg(v_x_2884_, v_x_1042__boxed_2887_, v_x_2886_);
lean_dec_ref(v_x_2886_);
lean_dec_ref(v_x_2884_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(lean_object* v_x_2889_, lean_object* v_x_2890_){
_start:
{
uint64_t v___x_2891_; size_t v___x_2892_; lean_object* v___x_2893_; 
v___x_2891_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_2890_);
v___x_2892_ = lean_uint64_to_usize(v___x_2891_);
v___x_2893_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg(v_x_2889_, v___x_2892_, v_x_2890_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg___boxed(lean_object* v_x_2894_, lean_object* v_x_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(v_x_2894_, v_x_2895_);
lean_dec_ref(v_x_2895_);
lean_dec_ref(v_x_2894_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___lam__0(lean_object* v_e_2897_, lean_object* v_cache_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v___x_2901_; 
v___x_2901_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(v___y_2900_, v_e_2897_);
if (!lean_is_scalar(v___x_2901_))
{
lean_object* v_val_2925_; lean_object* v_fst_2926_; lean_object* v___x_2928_; uint8_t v_isShared_2929_; uint8_t v_isSharedCheck_2933_; 
lean_dec_ref(v_cache_2898_);
lean_dec_ref(v_e_2897_);
v_val_2925_ = lean_ctor_get(v___x_2901_, 0);
lean_inc(v_val_2925_);
lean_dec_ref_known(v___x_2901_, 1);
v_fst_2926_ = lean_ctor_get(v_val_2925_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v_val_2925_);
if (v_isSharedCheck_2933_ == 0)
{
lean_object* v_unused_2934_; 
v_unused_2934_ = lean_ctor_get(v_val_2925_, 1);
lean_dec(v_unused_2934_);
v___x_2928_ = v_val_2925_;
v_isShared_2929_ = v_isSharedCheck_2933_;
goto v_resetjp_2927_;
}
else
{
lean_inc(v_fst_2926_);
lean_dec(v_val_2925_);
v___x_2928_ = lean_box(0);
v_isShared_2929_ = v_isSharedCheck_2933_;
goto v_resetjp_2927_;
}
v_resetjp_2927_:
{
lean_object* v___x_2931_; 
if (v_isShared_2929_ == 0)
{
lean_ctor_set(v___x_2928_, 1, v___y_2900_);
v___x_2931_ = v___x_2928_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_fst_2926_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v___y_2900_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
else
{
lean_object* v___x_2902_; lean_object* v___x_2903_; 
v___x_2902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2902_, 0, v_cache_2898_);
lean_ctor_set(v___x_2902_, 1, v___y_2900_);
v___x_2903_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_e_2897_, v___y_2899_, v___x_2902_);
if (lean_ptr_tag(v___x_2903_) == 0)
{
lean_object* v_a_2904_; lean_object* v_a_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2913_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 1);
v_a_2905_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2907_ = v___x_2903_;
v_isShared_2908_ = v_isSharedCheck_2913_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_a_2904_);
lean_inc(v_a_2905_);
lean_dec(v___x_2903_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2913_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v_set_2909_; lean_object* v___x_2911_; 
v_set_2909_ = lean_ctor_get(v_a_2904_, 1);
lean_inc_ref(v_set_2909_);
lean_dec(v_a_2904_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 1, v_set_2909_);
v___x_2911_ = v___x_2907_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_a_2905_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v_set_2909_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
else
{
lean_object* v_a_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2923_; 
v_a_2914_ = lean_ctor_get(v___x_2903_, 1);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2923_ == 0)
{
lean_object* v_unused_2924_; 
v_unused_2924_ = lean_ctor_get(v___x_2903_, 0);
lean_dec(v_unused_2924_);
v___x_2916_ = v___x_2903_;
v_isShared_2917_ = v_isSharedCheck_2923_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_a_2914_);
lean_dec(v___x_2903_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2923_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v_map_2918_; lean_object* v_set_2919_; lean_object* v___x_2921_; 
v_map_2918_ = lean_ctor_get(v_a_2914_, 0);
lean_inc_ref(v_map_2918_);
v_set_2919_ = lean_ctor_get(v_a_2914_, 1);
lean_inc_ref(v_set_2919_);
lean_dec(v_a_2914_);
if (v_isShared_2917_ == 0)
{
lean_ctor_set(v___x_2916_, 1, v_set_2919_);
lean_ctor_set(v___x_2916_, 0, v_map_2918_);
v___x_2921_ = v___x_2916_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_map_2918_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v_set_2919_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___lam__0___boxed(lean_object* v_e_2935_, lean_object* v_cache_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_){
_start:
{
lean_object* v_res_2939_; 
v_res_2939_ = l_Lean_Meta_Sym_shareCommonWithoutChecks___lam__0(v_e_2935_, v_cache_2936_, v___y_2937_, v___y_2938_);
lean_dec_ref(v___y_2937_);
return v_res_2939_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__1(void){
_start:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; 
v___x_2941_ = ((lean_object*)(l_Lean_Meta_Sym_SymM_run___redArg___closed__4));
v___x_2942_ = lean_unsigned_to_nat(16u);
v___x_2943_ = lean_unsigned_to_nat(401u);
v___x_2944_ = ((lean_object*)(l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__0));
v___x_2945_ = ((lean_object*)(l_Lean_Meta_Sym_SymM_run___redArg___closed__2));
v___x_2946_ = l_mkPanicMessageWithDecl(v___x_2945_, v___x_2944_, v___x_2943_, v___x_2942_, v___x_2941_);
return v___x_2946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_shareCommonWithoutChecks(lean_object* v_e_2947_, lean_object* v_cache_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_){
_start:
{
lean_object* v___f_2956_; lean_object* v___x_2957_; lean_object* v_env_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___y_2961_; uint8_t v___y_2962_; 
v___f_2956_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommonWithoutChecks___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2956_, 0, v_e_2947_);
lean_closure_set(v___f_2956_, 1, v_cache_2948_);
v___x_2957_ = lean_st_ref_get(v_a_2954_);
v_env_2958_ = lean_ctor_get(v___x_2957_, 0);
lean_inc_ref(v_env_2958_);
lean_dec(v___x_2957_);
v___x_2959_ = 0;
v___x_2960_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2960_, 0, v_env_2958_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2959_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1 + 1, v___x_2959_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_2956_, v___x_2960_, v_a_2950_);
v___y_2961_ = _res.v0;
v___y_2962_ = _res.v1;
}
if (lean_obj_tag(v___y_2961_) == 0)
{
lean_object* v___x_2963_; 
lean_dec_ref_known(v___y_2961_, 1);
v___x_2963_ = lean_obj_once(&l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__1, &l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__1_once, _init_l_Lean_Meta_Sym_shareCommonWithoutChecks___closed__1);
return l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1(v___x_2963_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
}
else
{
lean_object* v_a_2966_; uint8_t v_tag_2967_; 
v_a_2966_ = lean_ctor_get(v___y_2961_, 0);
lean_inc(v_a_2966_);
lean_dec_ref_known(v___y_2961_, 1);
v_tag_2967_ = 0;
struct lean_results_1 _res = {v_a_2966_, v_tag_2967_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonWithoutChecks___boxed(lean_object* v_e_2968_, lean_object* v_cache_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_){
_start:
{
lean_object* v_res_2977_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonWithoutChecks(v_e_2968_, v_cache_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_, v_a_2974_, v_a_2975_);
v_res_2977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2977_, 0, _res.v0);
}
lean_dec(v_a_2975_);
lean_dec_ref(v_a_2974_);
lean_dec(v_a_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_a_2971_);
lean_dec_ref(v_a_2970_);
return v_res_2977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0(lean_object* v_00_u03b2_2978_, lean_object* v_x_2979_, lean_object* v_x_2980_){
_start:
{
lean_object* v___x_2981_; 
v___x_2981_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(v_x_2979_, v_x_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___boxed(lean_object* v_00_u03b2_2982_, lean_object* v_x_2983_, lean_object* v_x_2984_){
_start:
{
lean_object* v_res_2985_; 
v_res_2985_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0(v_00_u03b2_2982_, v_x_2983_, v_x_2984_);
lean_dec_ref(v_x_2984_);
lean_dec_ref(v_x_2983_);
return v_res_2985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0(lean_object* v_00_u03b2_2986_, lean_object* v_x_2987_, size_t v_x_2988_, lean_object* v_x_2989_){
_start:
{
lean_object* v___x_2990_; 
v___x_2990_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___redArg(v_x_2987_, v_x_2988_, v_x_2989_);
return v___x_2990_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2991_, lean_object* v_x_2992_, lean_object* v_x_2993_, lean_object* v_x_2994_){
_start:
{
size_t v_x_1241__boxed_2995_; lean_object* v_res_2996_; 
v_x_1241__boxed_2995_ = lean_unbox_usize(v_x_2993_);
lean_dec(v_x_2993_);
v_res_2996_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0(v_00_u03b2_2991_, v_x_2992_, v_x_1241__boxed_2995_, v_x_2994_);
lean_dec_ref(v_x_2994_);
lean_dec_ref(v_x_2992_);
return v_res_2996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2997_, lean_object* v_keys_2998_, lean_object* v_vals_2999_, lean_object* v_heq_3000_, lean_object* v_k_3001_, lean_object* v_miss_3002_, size_t v_i_3003_){
_start:
{
lean_object* v___x_3004_; 
v___x_3004_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___redArg(v_keys_2998_, v_vals_2999_, v_k_3001_, v_miss_3002_, v_i_3003_);
return v___x_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3005_, lean_object* v_keys_3006_, lean_object* v_vals_3007_, lean_object* v_heq_3008_, lean_object* v_k_3009_, lean_object* v_miss_3010_, lean_object* v_i_3011_){
_start:
{
size_t v_i_boxed_3012_; lean_object* v_res_3013_; 
v_i_boxed_3012_ = lean_unbox_usize(v_i_3011_);
lean_dec(v_i_3011_);
v_res_3013_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0_spec__0_spec__2(v_00_u03b2_3005_, v_keys_3006_, v_vals_3007_, v_heq_3008_, v_k_3009_, v_miss_3010_, v_i_boxed_3012_);
lean_dec(v_miss_3010_);
lean_dec_ref(v_k_3009_);
lean_dec_ref(v_vals_3007_);
lean_dec_ref(v_keys_3006_);
return v_res_3013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isMaxShared___redArg(lean_object* v_e_3014_, lean_object* v_a_3015_){
_start:
{
lean_object* v___x_3017_; lean_object* v_share_3018_; lean_object* v___x_3019_; 
v___x_3017_ = lean_st_ref_get(v_a_3015_);
v_share_3018_ = lean_ctor_get(v___x_3017_, 0);
lean_inc_ref(v_share_3018_);
lean_dec(v___x_3017_);
v___x_3019_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(v_share_3018_, v_e_3014_);
lean_dec_ref(v_share_3018_);
if (!lean_is_scalar(v___x_3019_))
{
lean_object* v_val_3023_; lean_object* v_fst_3024_; size_t v___x_3025_; size_t v___x_3026_; uint8_t v___x_3027_; uint8_t v_tag_3028_; lean_object* v___x_3029_; 
v_val_3023_ = lean_ctor_get(v___x_3019_, 0);
lean_inc(v_val_3023_);
lean_dec_ref_known(v___x_3019_, 1);
v_fst_3024_ = lean_ctor_get(v_val_3023_, 0);
lean_inc(v_fst_3024_);
lean_dec(v_val_3023_);
v___x_3025_ = lean_ptr_addr(v_fst_3024_);
lean_dec(v_fst_3024_);
v___x_3026_ = lean_ptr_addr(v_e_3014_);
v___x_3027_ = lean_usize_dec_eq(v___x_3025_, v___x_3026_);
v_tag_3028_ = 0;
v___x_3029_ = lean_box(v___x_3027_);
struct lean_results_1 _res = {v___x_3029_, v_tag_3028_};
return _res;
}
else
{
uint8_t v___x_3020_; uint8_t v_tag_3021_; lean_object* v___x_3022_; 
v___x_3020_ = 0;
v_tag_3021_ = 0;
v___x_3022_ = lean_box(v___x_3020_);
struct lean_results_1 _res = {v___x_3022_, v_tag_3021_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isMaxShared___redArg___boxed(lean_object* v_e_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_){
_start:
{
lean_object* v_res_3033_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isMaxShared___redArg(v_e_3030_, v_a_3031_);
v_res_3033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3033_, 0, _res.v0);
}
lean_dec(v_a_3031_);
lean_dec_ref(v_e_3030_);
return v_res_3033_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isMaxShared(lean_object* v_e_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_){
_start:
{
return l_Lean_Meta_Sym_isMaxShared___redArg(v_e_3034_, v_a_3036_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isMaxShared___boxed(lean_object* v_e_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_){
_start:
{
lean_object* v_res_3052_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isMaxShared(v_e_3044_, v_a_3045_, v_a_3046_, v_a_3047_, v_a_3048_, v_a_3049_, v_a_3050_);
v_res_3052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3052_, 0, _res.v0);
}
lean_dec(v_a_3050_);
lean_dec_ref(v_a_3049_);
lean_dec(v_a_3048_);
lean_dec_ref(v_a_3047_);
lean_dec(v_a_3046_);
lean_dec_ref(v_a_3045_);
lean_dec_ref(v_e_3044_);
return v_res_3052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg(lean_object* v_msg_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_){
_start:
{
lean_object* v_ref_3059_; lean_object* v___y_3060_; uint8_t v___y_3061_; lean_object* v___x_3062_; uint8_t v_tag_3063_; 
v_ref_3059_ = lean_ctor_get(v___y_3056_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(v_msg_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_);
v___y_3060_ = _res.v0;
v___y_3061_ = _res.v1;
}
lean_inc(v_ref_3059_);
v___x_3062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3062_, 0, v_ref_3059_);
lean_ctor_set(v___x_3062_, 1, v___y_3060_);
v_tag_3063_ = 1;
struct lean_results_1 _res = {v___x_3062_, v_tag_3063_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg___boxed(lean_object* v_msg_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_){
_start:
{
lean_object* v_res_3070_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg(v_msg_3064_, v___y_3065_, v___y_3066_, v___y_3067_, v___y_3068_);
v_res_3070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3070_, 0, _res.v0);
}
lean_dec(v___y_3068_);
lean_dec_ref(v___y_3067_);
lean_dec(v___y_3066_);
lean_dec_ref(v___y_3065_);
return v_res_3070_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__1(void){
_start:
{
lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3072_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__0));
v___x_3073_ = l_Lean_stringToMessageData(v___x_3072_);
return v___x_3073_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare(lean_object* v_e_3074_, lean_object* v_cache_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_){
_start:
{
lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; uint8_t v___x_3094_; 
v___x_3094_ = l_Lean_Expr_hasLooseBVars(v_e_3074_);
if (v___x_3094_ == 0)
{
v___y_3084_ = v_a_3076_;
v___y_3085_ = v_a_3077_;
v___y_3086_ = v_a_3078_;
v___y_3087_ = v_a_3079_;
v___y_3088_ = v_a_3080_;
v___y_3089_ = v_a_3081_;
goto v___jp_3083_;
}
else
{
lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___y_3098_; uint8_t v___y_3099_; uint8_t v_tag_3100_; 
lean_dec_ref(v_cache_3075_);
v___x_3095_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__1, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__1_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___closed__1);
v___x_3096_ = l_Lean_indentExpr(v_e_3074_);
v___x_3097_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3095_);
lean_ctor_set(v___x_3097_, 1, v___x_3096_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg(v___x_3097_, v_a_3078_, v_a_3079_, v_a_3080_, v_a_3081_);
v___y_3098_ = _res.v0;
v___y_3099_ = _res.v1;
}
v_tag_3100_ = 1;
struct lean_results_1 _res = {v___y_3098_, v_tag_3100_};
return _res;
}
v___jp_3083_:
{
lean_object* v___y_3090_; uint8_t v___y_3091_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairShareViolation___redArg(v_e_3074_, v___y_3084_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_);
v___y_3090_ = _res.v0;
v___y_3091_ = _res.v1;
}
if (v___y_3091_ == 0)
{
return l_Lean_Meta_Sym_shareCommonWithoutChecks(v___y_3090_, v_cache_3075_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_);
}
else
{
lean_dec_ref(v_cache_3075_);
struct lean_results_1 _res = {v___y_3090_, v___y_3091_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare___boxed(lean_object* v_e_3101_, lean_object* v_cache_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v_res_3110_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare(v_e_3101_, v_cache_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_);
v_res_3110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3110_, 0, _res.v0);
}
lean_dec(v_a_3108_);
lean_dec_ref(v_a_3107_);
lean_dec(v_a_3106_);
lean_dec_ref(v_a_3105_);
lean_dec(v_a_3104_);
lean_dec_ref(v_a_3103_);
return v_res_3110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0(lean_object* v_00_u03b1_3111_, lean_object* v_msg_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___redArg(v_msg_3112_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0___boxed(lean_object* v_00_u03b1_3122_, lean_object* v_msg_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_){
_start:
{
lean_object* v_res_3131_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare_spec__0(v_00_u03b1_3122_, v_msg_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_);
v_res_3131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3131_, 0, _res.v0);
}
lean_dec(v___y_3129_);
lean_dec_ref(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3126_);
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
return v_res_3131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommon___lam__0(lean_object* v_e_3132_, lean_object* v___x_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__0___redArg(v___y_3135_, v_e_3132_);
if (!lean_is_scalar(v___x_3136_))
{
lean_object* v_val_3160_; lean_object* v_fst_3161_; lean_object* v___x_3163_; uint8_t v_isShared_3164_; uint8_t v_isSharedCheck_3168_; 
lean_dec_ref(v___x_3133_);
lean_dec_ref(v_e_3132_);
v_val_3160_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_val_3160_);
lean_dec_ref_known(v___x_3136_, 1);
v_fst_3161_ = lean_ctor_get(v_val_3160_, 0);
v_isSharedCheck_3168_ = !lean_is_exclusive(v_val_3160_);
if (v_isSharedCheck_3168_ == 0)
{
lean_object* v_unused_3169_; 
v_unused_3169_ = lean_ctor_get(v_val_3160_, 1);
lean_dec(v_unused_3169_);
v___x_3163_ = v_val_3160_;
v_isShared_3164_ = v_isSharedCheck_3168_;
goto v_resetjp_3162_;
}
else
{
lean_inc(v_fst_3161_);
lean_dec(v_val_3160_);
v___x_3163_ = lean_box(0);
v_isShared_3164_ = v_isSharedCheck_3168_;
goto v_resetjp_3162_;
}
v_resetjp_3162_:
{
lean_object* v___x_3166_; 
if (v_isShared_3164_ == 0)
{
lean_ctor_set(v___x_3163_, 1, v___y_3135_);
v___x_3166_ = v___x_3163_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v_fst_3161_);
lean_ctor_set(v_reuseFailAlloc_3167_, 1, v___y_3135_);
v___x_3166_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
return v___x_3166_;
}
}
}
else
{
lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3133_);
lean_ctor_set(v___x_3137_, 1, v___y_3135_);
v___x_3138_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_e_3132_, v___y_3134_, v___x_3137_);
if (lean_ptr_tag(v___x_3138_) == 0)
{
lean_object* v_a_3139_; lean_object* v_a_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3148_; 
v_a_3139_ = lean_ctor_get(v___x_3138_, 1);
v_a_3140_ = lean_ctor_get(v___x_3138_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v___x_3138_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3142_ = v___x_3138_;
v_isShared_3143_ = v_isSharedCheck_3148_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_a_3139_);
lean_inc(v_a_3140_);
lean_dec(v___x_3138_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3148_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v_set_3144_; lean_object* v___x_3146_; 
v_set_3144_ = lean_ctor_get(v_a_3139_, 1);
lean_inc_ref(v_set_3144_);
lean_dec(v_a_3139_);
if (v_isShared_3143_ == 0)
{
lean_ctor_set(v___x_3142_, 1, v_set_3144_);
v___x_3146_ = v___x_3142_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_a_3140_);
lean_ctor_set(v_reuseFailAlloc_3147_, 1, v_set_3144_);
v___x_3146_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
return v___x_3146_;
}
}
}
else
{
lean_object* v_a_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3158_; 
v_a_3149_ = lean_ctor_get(v___x_3138_, 1);
v_isSharedCheck_3158_ = !lean_is_exclusive(v___x_3138_);
if (v_isSharedCheck_3158_ == 0)
{
lean_object* v_unused_3159_; 
v_unused_3159_ = lean_ctor_get(v___x_3138_, 0);
lean_dec(v_unused_3159_);
v___x_3151_ = v___x_3138_;
v_isShared_3152_ = v_isSharedCheck_3158_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_a_3149_);
lean_dec(v___x_3138_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3158_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v_map_3153_; lean_object* v_set_3154_; lean_object* v___x_3156_; 
v_map_3153_ = lean_ctor_get(v_a_3149_, 0);
lean_inc_ref(v_map_3153_);
v_set_3154_ = lean_ctor_get(v_a_3149_, 1);
lean_inc_ref(v_set_3154_);
lean_dec(v_a_3149_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 1, v_set_3154_);
lean_ctor_set(v___x_3151_, 0, v_map_3153_);
v___x_3156_ = v___x_3151_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v_map_3153_);
lean_ctor_set(v_reuseFailAlloc_3157_, 1, v_set_3154_);
v___x_3156_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
return v___x_3156_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommon___lam__0___boxed(lean_object* v_e_3170_, lean_object* v___x_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l_Lean_Meta_Sym_shareCommon___lam__0(v_e_3170_, v___x_3171_, v___y_3172_, v___y_3173_);
lean_dec_ref(v___y_3172_);
return v_res_3174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object* v_e_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_){
_start:
{
lean_object* v___y_3183_; uint8_t v___y_3184_; lean_object* v___x_3185_; lean_object* v___f_3186_; lean_object* v___y_3187_; uint8_t v___y_3188_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg(v_a_3176_, v_a_3181_);
v___y_3183_ = _res.v0;
v___y_3184_ = _res.v1;
}
v___x_3185_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1);
lean_inc_ref(v_e_3175_);
v___f_3186_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommon___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3186_, 0, v_e_3175_);
lean_closure_set(v___f_3186_, 1, v___x_3185_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_3186_, v___y_3183_, v_a_3177_);
v___y_3187_ = _res.v0;
v___y_3188_ = _res.v1;
}
if (lean_obj_tag(v___y_3187_) == 0)
{
lean_object* v_a_3189_; 
v_a_3189_ = lean_ctor_get(v___y_3187_, 0);
lean_inc(v_a_3189_);
lean_dec_ref_known(v___y_3187_, 1);
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare(v_e_3175_, v_a_3189_, v_a_3176_, v_a_3177_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_);
}
else
{
lean_object* v_a_3192_; uint8_t v_tag_3193_; 
lean_dec_ref(v_e_3175_);
v_a_3192_ = lean_ctor_get(v___y_3187_, 0);
lean_inc(v_a_3192_);
lean_dec_ref_known(v___y_3187_, 1);
v_tag_3193_ = 0;
struct lean_results_1 _res = {v_a_3192_, v_tag_3193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommon___boxed(lean_object* v_e_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_){
_start:
{
lean_object* v_res_3202_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_e_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_);
v_res_3202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3202_, 0, _res.v0);
}
lean_dec(v_a_3200_);
lean_dec_ref(v_a_3199_);
lean_dec(v_a_3198_);
lean_dec_ref(v_a_3197_);
lean_dec(v_a_3196_);
lean_dec_ref(v_a_3195_);
return v_res_3202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonInc___lam__0(lean_object* v_e_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_){
_start:
{
lean_object* v___x_3206_; 
v___x_3206_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_e_3203_, v___y_3204_, v___y_3205_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonInc___lam__0___boxed(lean_object* v_e_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_){
_start:
{
lean_object* v_res_3210_; 
v_res_3210_ = l_Lean_Meta_Sym_shareCommonInc___lam__0(v_e_3207_, v___y_3208_, v___y_3209_);
lean_dec_ref(v___y_3208_);
return v_res_3210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object* v_e_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_){
_start:
{
lean_object* v___f_3219_; lean_object* v___y_3220_; uint8_t v___y_3221_; lean_object* v___y_3222_; uint8_t v___y_3223_; 
lean_inc_ref(v_e_3211_);
v___f_3219_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommonInc___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3219_, 0, v_e_3211_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_checkedShareCtx___redArg(v_a_3212_, v_a_3217_);
v___y_3220_ = _res.v0;
v___y_3221_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_3219_, v___y_3220_, v_a_3213_);
v___y_3222_ = _res.v0;
v___y_3223_ = _res.v1;
}
if (lean_obj_tag(v___y_3222_) == 0)
{
lean_object* v___x_3224_; 
lean_dec_ref_known(v___y_3222_, 1);
v___x_3224_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_Sym_unfoldReducible_spec__0___closed__1);
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_repairAndShare(v_e_3211_, v___x_3224_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_);
}
else
{
lean_object* v_a_3227_; uint8_t v_tag_3228_; 
lean_dec_ref(v_e_3211_);
v_a_3227_ = lean_ctor_get(v___y_3222_, 0);
lean_inc(v_a_3227_);
lean_dec_ref_known(v___y_3222_, 1);
v_tag_3228_ = 0;
struct lean_results_1 _res = {v_a_3227_, v_tag_3228_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonInc___boxed(lean_object* v_e_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_){
_start:
{
lean_object* v_res_3237_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_e_3229_, v_a_3230_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_);
v_res_3237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3237_, 0, _res.v0);
}
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec_ref(v_a_3232_);
lean_dec(v_a_3231_);
lean_dec_ref(v_a_3230_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3238_, lean_object* v_vals_3239_, lean_object* v_k_3240_, lean_object* v_miss_3241_, size_t v_i_3242_){
_start:
{
size_t v___x_3243_; uint8_t v___x_3244_; 
v___x_3243_ = lean_array_size(v_keys_3238_);
v___x_3244_ = lean_usize_dec_lt(v_i_3242_, v___x_3243_);
if (v___x_3244_ == 0)
{
lean_inc(v_miss_3241_);
return v_miss_3241_;
}
else
{
lean_object* v_key_3245_; uint8_t v___x_3246_; 
v_key_3245_ = lean_array_uget_borrowed(v_keys_3238_, v_i_3242_);
v___x_3246_ = l_Lean_instBEqFVarId_beq(v_k_3240_, v_key_3245_);
if (v___x_3246_ == 0)
{
size_t v___x_3247_; size_t v___x_3248_; 
v___x_3247_ = ((size_t)1ULL);
v___x_3248_ = lean_usize_add(v_i_3242_, v___x_3247_);
v_i_3242_ = v___x_3248_;
goto _start;
}
else
{
lean_object* v___x_3250_; lean_object* v___x_3251_; 
v___x_3250_ = lean_array_uget_borrowed(v_vals_3239_, v_i_3242_);
lean_inc(v___x_3250_);
v___x_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3251_, 0, v___x_3250_);
return v___x_3251_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3252_, lean_object* v_vals_3253_, lean_object* v_k_3254_, lean_object* v_miss_3255_, lean_object* v_i_3256_){
_start:
{
size_t v_i_boxed_3257_; lean_object* v_res_3258_; 
v_i_boxed_3257_ = lean_unbox_usize(v_i_3256_);
lean_dec(v_i_3256_);
v_res_3258_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg(v_keys_3252_, v_vals_3253_, v_k_3254_, v_miss_3255_, v_i_boxed_3257_);
lean_dec(v_miss_3255_);
lean_dec(v_k_3254_);
lean_dec_ref(v_vals_3253_);
lean_dec_ref(v_keys_3252_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg(lean_object* v_x_3259_, size_t v_x_3260_, lean_object* v_x_3261_){
_start:
{
if (lean_ptr_tag(v_x_3259_) == 0)
{
lean_object* v_es_3262_; lean_object* v___x_3263_; size_t v___x_3264_; size_t v___x_3265_; lean_object* v_j_3266_; lean_object* v___x_3267_; 
v_es_3262_ = lean_ctor_get(v_x_3259_, 0);
v___x_3263_ = lean_box(2);
v___x_3264_ = ((size_t)31ULL);
v___x_3265_ = lean_usize_land(v_x_3260_, v___x_3264_);
v_j_3266_ = lean_usize_to_nat(v___x_3265_);
v___x_3267_ = lean_array_get_borrowed(v___x_3263_, v_es_3262_, v_j_3266_);
lean_dec(v_j_3266_);
switch(lean_obj_tag(v___x_3267_))
{
case 0:
{
lean_object* v_key_3268_; lean_object* v_val_3269_; uint8_t v___x_3270_; 
v_key_3268_ = lean_ctor_get(v___x_3267_, 0);
v_val_3269_ = lean_ctor_get(v___x_3267_, 1);
v___x_3270_ = l_Lean_instBEqFVarId_beq(v_x_3261_, v_key_3268_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; 
v___x_3271_ = lean_box(0);
return v___x_3271_;
}
else
{
lean_object* v___x_3272_; 
lean_inc(v_val_3269_);
v___x_3272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3272_, 0, v_val_3269_);
return v___x_3272_;
}
}
case 1:
{
lean_object* v_node_3273_; size_t v___x_3274_; size_t v___x_3275_; 
v_node_3273_ = lean_ctor_get(v___x_3267_, 0);
v___x_3274_ = ((size_t)5ULL);
v___x_3275_ = lean_usize_shift_right(v_x_3260_, v___x_3274_);
v_x_3259_ = v_node_3273_;
v_x_3260_ = v___x_3275_;
goto _start;
}
case 2:
{
lean_object* v___x_3277_; 
v___x_3277_ = lean_box(0);
return v___x_3277_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3278_; lean_object* v_vs_3279_; lean_object* v___x_3280_; size_t v_i_3281_; lean_object* v___x_3282_; 
v_ks_3278_ = lean_ctor_get(v_x_3259_, 0);
v_vs_3279_ = lean_ctor_get(v_x_3259_, 1);
v___x_3280_ = lean_box(0);
v_i_3281_ = ((size_t)0ULL);
v___x_3282_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg(v_ks_3278_, v_vs_3279_, v_x_3261_, v___x_3280_, v_i_3281_);
return v___x_3282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_3283_, lean_object* v_x_3284_, lean_object* v_x_3285_){
_start:
{
size_t v_x_3658__boxed_3286_; lean_object* v_res_3287_; 
v_x_3658__boxed_3286_ = lean_unbox_usize(v_x_3284_);
lean_dec(v_x_3284_);
v_res_3287_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg(v_x_3283_, v_x_3658__boxed_3286_, v_x_3285_);
lean_dec(v_x_3285_);
lean_dec_ref(v_x_3283_);
return v_res_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg(lean_object* v_x_3288_, lean_object* v_x_3289_){
_start:
{
uint64_t v___x_3290_; size_t v___x_3291_; lean_object* v___x_3292_; 
v___x_3290_ = l_Lean_instHashableFVarId_hash(v_x_3289_);
v___x_3291_ = lean_uint64_to_usize(v___x_3290_);
v___x_3292_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg(v_x_3288_, v___x_3291_, v_x_3289_);
return v___x_3292_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg___boxed(lean_object* v_x_3293_, lean_object* v_x_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg(v_x_3293_, v_x_3294_);
lean_dec(v_x_3294_);
lean_dec_ref(v_x_3293_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_3296_, lean_object* v_x_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_){
_start:
{
lean_object* v_ks_3300_; lean_object* v_vs_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3325_; 
v_ks_3300_ = lean_ctor_get(v_x_3296_, 0);
v_vs_3301_ = lean_ctor_get(v_x_3296_, 1);
v_isSharedCheck_3325_ = !lean_is_exclusive(v_x_3296_);
if (v_isSharedCheck_3325_ == 0)
{
v___x_3303_ = v_x_3296_;
v_isShared_3304_ = v_isSharedCheck_3325_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_vs_3301_);
lean_inc(v_ks_3300_);
lean_dec(v_x_3296_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3325_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3305_; uint8_t v___x_3306_; 
v___x_3305_ = lean_array_get_size(v_ks_3300_);
v___x_3306_ = lean_nat_dec_lt(v_x_3297_, v___x_3305_);
if (v___x_3306_ == 0)
{
lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3310_; 
lean_dec(v_x_3297_);
v___x_3307_ = lean_array_push(v_ks_3300_, v_x_3298_);
v___x_3308_ = lean_array_push(v_vs_3301_, v_x_3299_);
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 1, v___x_3308_);
lean_ctor_set(v___x_3303_, 0, v___x_3307_);
v___x_3310_ = v___x_3303_;
goto v_reusejp_3309_;
}
else
{
lean_object* v_reuseFailAlloc_3311_; 
v_reuseFailAlloc_3311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3311_, 0, v___x_3307_);
lean_ctor_set(v_reuseFailAlloc_3311_, 1, v___x_3308_);
v___x_3310_ = v_reuseFailAlloc_3311_;
goto v_reusejp_3309_;
}
v_reusejp_3309_:
{
return v___x_3310_;
}
}
else
{
lean_object* v_k_x27_3312_; uint8_t v___x_3313_; 
v_k_x27_3312_ = lean_array_fget_borrowed(v_ks_3300_, v_x_3297_);
v___x_3313_ = l_Lean_instBEqFVarId_beq(v_x_3298_, v_k_x27_3312_);
if (v___x_3313_ == 0)
{
lean_object* v___x_3315_; 
if (v_isShared_3304_ == 0)
{
v___x_3315_ = v___x_3303_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3319_; 
v_reuseFailAlloc_3319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3319_, 0, v_ks_3300_);
lean_ctor_set(v_reuseFailAlloc_3319_, 1, v_vs_3301_);
v___x_3315_ = v_reuseFailAlloc_3319_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3316_ = lean_unsigned_to_nat(1u);
v___x_3317_ = lean_nat_add(v_x_3297_, v___x_3316_);
lean_dec(v_x_3297_);
v_x_3296_ = v___x_3315_;
v_x_3297_ = v___x_3317_;
goto _start;
}
}
else
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3323_; 
v___x_3320_ = lean_array_fset(v_ks_3300_, v_x_3297_, v_x_3298_);
v___x_3321_ = lean_array_fset(v_vs_3301_, v_x_3297_, v_x_3299_);
lean_dec(v_x_3297_);
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 1, v___x_3321_);
lean_ctor_set(v___x_3303_, 0, v___x_3320_);
v___x_3323_ = v___x_3303_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3324_; 
v_reuseFailAlloc_3324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3324_, 0, v___x_3320_);
lean_ctor_set(v_reuseFailAlloc_3324_, 1, v___x_3321_);
v___x_3323_ = v_reuseFailAlloc_3324_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
return v___x_3323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4___redArg(lean_object* v_n_3326_, lean_object* v_k_3327_, lean_object* v_v_3328_){
_start:
{
lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3329_ = lean_unsigned_to_nat(0u);
v___x_3330_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_n_3326_, v___x_3329_, v_k_3327_, v_v_3328_);
return v___x_3330_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_3331_; 
v___x_3331_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(lean_object* v_x_3332_, size_t v_x_3333_, size_t v_x_3334_, lean_object* v_x_3335_, lean_object* v_x_3336_){
_start:
{
if (lean_ptr_tag(v_x_3332_) == 0)
{
lean_object* v_es_3337_; size_t v___x_3338_; size_t v___x_3339_; lean_object* v_j_3340_; lean_object* v___x_3341_; uint8_t v___x_3342_; 
v_es_3337_ = lean_ctor_get(v_x_3332_, 0);
v___x_3338_ = ((size_t)31ULL);
v___x_3339_ = lean_usize_land(v_x_3333_, v___x_3338_);
v_j_3340_ = lean_usize_to_nat(v___x_3339_);
v___x_3341_ = lean_array_get_size(v_es_3337_);
v___x_3342_ = lean_nat_dec_lt(v_j_3340_, v___x_3341_);
if (v___x_3342_ == 0)
{
lean_dec(v_j_3340_);
lean_dec(v_x_3336_);
lean_dec(v_x_3335_);
return v_x_3332_;
}
else
{
lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3382_; 
lean_inc_ref(v_es_3337_);
v_isSharedCheck_3382_ = !lean_is_exclusive(v_x_3332_);
if (v_isSharedCheck_3382_ == 0)
{
lean_object* v_unused_3383_; 
v_unused_3383_ = lean_ctor_get(v_x_3332_, 0);
lean_dec(v_unused_3383_);
v___x_3344_ = v_x_3332_;
v_isShared_3345_ = v_isSharedCheck_3382_;
goto v_resetjp_3343_;
}
else
{
lean_dec(v_x_3332_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3382_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v_xs_3346_; lean_object* v_v_3347_; lean_object* v___x_3348_; lean_object* v_xs_x27_3349_; lean_object* v___y_3351_; 
v_xs_3346_ = lean_ensure_exclusive_array(v_es_3337_);
v_v_3347_ = lean_array_fget_borrowed(v_xs_3346_, v_j_3340_);
v___x_3348_ = lean_box(0);
v_xs_x27_3349_ = lean_array_fset_exclusive_no_dec(v_xs_3346_, v_j_3340_, v___x_3348_);
switch(lean_obj_tag(v_v_3347_))
{
case 0:
{
lean_object* v_key_3356_; lean_object* v_val_3357_; lean_object* v___x_3359_; uint8_t v_isShared_3360_; uint8_t v_isSharedCheck_3367_; 
v_key_3356_ = lean_ctor_get(v_v_3347_, 0);
v_val_3357_ = lean_ctor_get(v_v_3347_, 1);
v_isSharedCheck_3367_ = !lean_is_exclusive(v_v_3347_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3359_ = v_v_3347_;
v_isShared_3360_ = v_isSharedCheck_3367_;
goto v_resetjp_3358_;
}
else
{
lean_inc(v_val_3357_);
lean_inc(v_key_3356_);
lean_dec(v_v_3347_);
v___x_3359_ = lean_box(0);
v_isShared_3360_ = v_isSharedCheck_3367_;
goto v_resetjp_3358_;
}
v_resetjp_3358_:
{
uint8_t v___x_3361_; 
v___x_3361_ = l_Lean_instBEqFVarId_beq(v_x_3335_, v_key_3356_);
if (v___x_3361_ == 0)
{
lean_object* v___x_3362_; lean_object* v___x_3363_; 
lean_del_object(v___x_3359_);
v___x_3362_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3356_, v_val_3357_, v_x_3335_, v_x_3336_);
v___x_3363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3363_, 0, v___x_3362_);
v___y_3351_ = v___x_3363_;
goto v___jp_3350_;
}
else
{
lean_object* v___x_3365_; 
lean_dec(v_val_3357_);
lean_dec(v_key_3356_);
if (v_isShared_3360_ == 0)
{
lean_ctor_set(v___x_3359_, 1, v_x_3336_);
lean_ctor_set(v___x_3359_, 0, v_x_3335_);
v___x_3365_ = v___x_3359_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_x_3335_);
lean_ctor_set(v_reuseFailAlloc_3366_, 1, v_x_3336_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
v___y_3351_ = v___x_3365_;
goto v___jp_3350_;
}
}
}
}
case 1:
{
lean_object* v_node_3368_; lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3380_; 
v_node_3368_ = lean_ctor_get(v_v_3347_, 0);
v_isSharedCheck_3380_ = !lean_is_exclusive(v_v_3347_);
if (v_isSharedCheck_3380_ == 0)
{
v___x_3370_ = v_v_3347_;
v_isShared_3371_ = v_isSharedCheck_3380_;
goto v_resetjp_3369_;
}
else
{
lean_inc(v_node_3368_);
lean_dec(v_v_3347_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3380_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
size_t v___x_3372_; size_t v___x_3373_; size_t v___x_3374_; size_t v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3378_; 
v___x_3372_ = ((size_t)5ULL);
v___x_3373_ = lean_usize_shift_right(v_x_3333_, v___x_3372_);
v___x_3374_ = ((size_t)1ULL);
v___x_3375_ = lean_usize_add(v_x_3334_, v___x_3374_);
v___x_3376_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(v_node_3368_, v___x_3373_, v___x_3375_, v_x_3335_, v_x_3336_);
if (v_isShared_3371_ == 0)
{
lean_ctor_set(v___x_3370_, 0, v___x_3376_);
v___x_3378_ = v___x_3370_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3379_; 
v_reuseFailAlloc_3379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3379_, 0, v___x_3376_);
v___x_3378_ = v_reuseFailAlloc_3379_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
v___y_3351_ = v___x_3378_;
goto v___jp_3350_;
}
}
}
case 2:
{
lean_object* v___x_3381_; 
v___x_3381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3381_, 0, v_x_3335_);
lean_ctor_set(v___x_3381_, 1, v_x_3336_);
v___y_3351_ = v___x_3381_;
goto v___jp_3350_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3350_:
{
lean_object* v___x_3352_; lean_object* v___x_3354_; 
v___x_3352_ = lean_array_fset(v_xs_x27_3349_, v_j_3340_, v___y_3351_);
lean_dec(v_j_3340_);
if (v_isShared_3345_ == 0)
{
lean_ctor_set(v___x_3344_, 0, v___x_3352_);
v___x_3354_ = v___x_3344_;
goto v_reusejp_3353_;
}
else
{
lean_object* v_reuseFailAlloc_3355_; 
v_reuseFailAlloc_3355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3355_, 0, v___x_3352_);
v___x_3354_ = v_reuseFailAlloc_3355_;
goto v_reusejp_3353_;
}
v_reusejp_3353_:
{
return v___x_3354_;
}
}
}
}
}
else
{
lean_object* v_ks_3384_; lean_object* v_vs_3385_; lean_object* v___x_3387_; uint8_t v_isShared_3388_; uint8_t v_isSharedCheck_3403_; 
v_ks_3384_ = lean_ctor_get(v_x_3332_, 0);
v_vs_3385_ = lean_ctor_get(v_x_3332_, 1);
v_isSharedCheck_3403_ = !lean_is_exclusive(v_x_3332_);
if (v_isSharedCheck_3403_ == 0)
{
v___x_3387_ = v_x_3332_;
v_isShared_3388_ = v_isSharedCheck_3403_;
goto v_resetjp_3386_;
}
else
{
lean_inc(v_vs_3385_);
lean_inc(v_ks_3384_);
lean_dec(v_x_3332_);
v___x_3387_ = lean_box(0);
v_isShared_3388_ = v_isSharedCheck_3403_;
goto v_resetjp_3386_;
}
v_resetjp_3386_:
{
lean_object* v___x_3390_; 
if (v_isShared_3388_ == 0)
{
v___x_3390_ = v___x_3387_;
goto v_reusejp_3389_;
}
else
{
lean_object* v_reuseFailAlloc_3402_; 
v_reuseFailAlloc_3402_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3402_, 0, v_ks_3384_);
lean_ctor_set(v_reuseFailAlloc_3402_, 1, v_vs_3385_);
v___x_3390_ = v_reuseFailAlloc_3402_;
goto v_reusejp_3389_;
}
v_reusejp_3389_:
{
lean_object* v_newNode_3391_; size_t v___x_3392_; uint8_t v___x_3393_; 
v_newNode_3391_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4___redArg(v___x_3390_, v_x_3335_, v_x_3336_);
v___x_3392_ = ((size_t)7ULL);
v___x_3393_ = lean_usize_dec_le(v___x_3392_, v_x_3334_);
if (v___x_3393_ == 0)
{
lean_object* v___x_3394_; lean_object* v___x_3395_; uint8_t v___x_3396_; 
v___x_3394_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3391_);
v___x_3395_ = lean_unsigned_to_nat(4u);
v___x_3396_ = lean_nat_dec_lt(v___x_3394_, v___x_3395_);
lean_dec(v___x_3394_);
if (v___x_3396_ == 0)
{
lean_object* v_ks_3397_; lean_object* v_vs_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; 
v_ks_3397_ = lean_ctor_get(v_newNode_3391_, 0);
lean_inc_ref(v_ks_3397_);
v_vs_3398_ = lean_ctor_get(v_newNode_3391_, 1);
lean_inc_ref(v_vs_3398_);
lean_dec_ref(v_newNode_3391_);
v___x_3399_ = lean_unsigned_to_nat(0u);
v___x_3400_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0);
v___x_3401_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg(v_x_3334_, v_ks_3397_, v_vs_3398_, v___x_3399_, v___x_3400_);
lean_dec_ref(v_vs_3398_);
lean_dec_ref(v_ks_3397_);
return v___x_3401_;
}
else
{
return v_newNode_3391_;
}
}
else
{
return v_newNode_3391_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_3404_, lean_object* v_keys_3405_, lean_object* v_vals_3406_, lean_object* v_i_3407_, lean_object* v_entries_3408_){
_start:
{
lean_object* v___x_3409_; uint8_t v___x_3410_; 
v___x_3409_ = lean_array_get_size(v_keys_3405_);
v___x_3410_ = lean_nat_dec_lt(v_i_3407_, v___x_3409_);
if (v___x_3410_ == 0)
{
lean_dec(v_i_3407_);
return v_entries_3408_;
}
else
{
lean_object* v_k_3411_; lean_object* v_v_3412_; uint64_t v___x_3413_; size_t v_h_3414_; size_t v___x_3415_; lean_object* v___x_3416_; size_t v___x_3417_; size_t v___x_3418_; size_t v___x_3419_; size_t v_h_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; 
v_k_3411_ = lean_array_fget_borrowed(v_keys_3405_, v_i_3407_);
v_v_3412_ = lean_array_fget_borrowed(v_vals_3406_, v_i_3407_);
v___x_3413_ = l_Lean_instHashableFVarId_hash(v_k_3411_);
v_h_3414_ = lean_uint64_to_usize(v___x_3413_);
v___x_3415_ = ((size_t)5ULL);
v___x_3416_ = lean_unsigned_to_nat(1u);
v___x_3417_ = ((size_t)1ULL);
v___x_3418_ = lean_usize_sub(v_depth_3404_, v___x_3417_);
v___x_3419_ = lean_usize_mul(v___x_3415_, v___x_3418_);
v_h_3420_ = lean_usize_shift_right(v_h_3414_, v___x_3419_);
v___x_3421_ = lean_nat_add(v_i_3407_, v___x_3416_);
lean_dec(v_i_3407_);
lean_inc(v_v_3412_);
lean_inc(v_k_3411_);
v___x_3422_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(v_entries_3408_, v_h_3420_, v_depth_3404_, v_k_3411_, v_v_3412_);
v_i_3407_ = v___x_3421_;
v_entries_3408_ = v___x_3422_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_3424_, lean_object* v_keys_3425_, lean_object* v_vals_3426_, lean_object* v_i_3427_, lean_object* v_entries_3428_){
_start:
{
size_t v_depth_boxed_3429_; lean_object* v_res_3430_; 
v_depth_boxed_3429_ = lean_unbox_usize(v_depth_3424_);
lean_dec(v_depth_3424_);
v_res_3430_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_3429_, v_keys_3425_, v_vals_3426_, v_i_3427_, v_entries_3428_);
lean_dec_ref(v_vals_3426_);
lean_dec_ref(v_keys_3425_);
return v_res_3430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_3431_, lean_object* v_x_3432_, lean_object* v_x_3433_, lean_object* v_x_3434_, lean_object* v_x_3435_){
_start:
{
size_t v_x_3793__boxed_3436_; size_t v_x_3794__boxed_3437_; lean_object* v_res_3438_; 
v_x_3793__boxed_3436_ = lean_unbox_usize(v_x_3432_);
lean_dec(v_x_3432_);
v_x_3794__boxed_3437_ = lean_unbox_usize(v_x_3433_);
lean_dec(v_x_3433_);
v_res_3438_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(v_x_3431_, v_x_3793__boxed_3436_, v_x_3794__boxed_3437_, v_x_3434_, v_x_3435_);
return v_res_3438_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1___redArg(lean_object* v_x_3439_, lean_object* v_x_3440_, lean_object* v_x_3441_){
_start:
{
uint64_t v___x_3442_; size_t v___x_3443_; size_t v___x_3444_; lean_object* v___x_3445_; 
v___x_3442_ = l_Lean_instHashableFVarId_hash(v_x_3440_);
v___x_3443_ = lean_uint64_to_usize(v___x_3442_);
v___x_3444_ = ((size_t)1ULL);
v___x_3445_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(v_x_3439_, v___x_3443_, v___x_3444_, v_x_3440_, v_x_3441_);
return v___x_3445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getLetValueS_x3f(lean_object* v_fvarId_3446_, lean_object* v_a_3447_, lean_object* v_a_3448_, lean_object* v_a_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_, lean_object* v_a_3452_){
_start:
{
uint8_t v___x_3454_; lean_object* v___y_3455_; uint8_t v___y_3456_; 
v___x_3454_ = 0;
lean_inc(v_fvarId_3446_);
{
struct lean_results_1 _res = l_Lean_FVarId_getValue_x3f___redArg(v_fvarId_3446_, v___x_3454_, v_a_3449_, v_a_3451_, v_a_3452_);
v___y_3455_ = _res.v0;
v___y_3456_ = _res.v1;
}
if (v___y_3456_ == 0)
{
if (lean_obj_tag(v___y_3455_) == 1)
{
lean_object* v_val_3457_; lean_object* v___y_3458_; uint8_t v___y_3459_; uint8_t v___x_3460_; 
v_val_3457_ = lean_ctor_get(v___y_3455_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isMaxShared___redArg(v_val_3457_, v_a_3448_);
v___y_3458_ = _res.v0;
v___y_3459_ = _res.v1;
}
v___x_3460_ = lean_unbox(v___y_3458_);
lean_dec(v___y_3458_);
if (v___x_3460_ == 0)
{
lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3499_; 
lean_inc(v_val_3457_);
v_isSharedCheck_3499_ = !lean_is_exclusive(v___y_3455_);
if (v_isSharedCheck_3499_ == 0)
{
lean_object* v_unused_3500_; 
v_unused_3500_ = lean_ctor_get(v___y_3455_, 0);
lean_dec(v_unused_3500_);
v___x_3462_ = v___y_3455_;
v_isShared_3463_ = v_isSharedCheck_3499_;
goto v_resetjp_3461_;
}
else
{
lean_dec(v___y_3455_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3499_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3464_; lean_object* v_letValue_3465_; lean_object* v___x_3466_; 
v___x_3464_ = lean_st_ref_get(v_a_3448_);
v_letValue_3465_ = lean_ctor_get(v___x_3464_, 4);
lean_inc_ref(v_letValue_3465_);
lean_dec(v___x_3464_);
v___x_3466_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg(v_letValue_3465_, v_fvarId_3446_);
lean_dec_ref(v_letValue_3465_);
if (lean_obj_tag(v___x_3466_) == 1)
{
uint8_t v_tag_3467_; 
lean_del_object(v___x_3462_);
lean_dec(v_val_3457_);
lean_dec(v_fvarId_3446_);
v_tag_3467_ = 0;
struct lean_results_1 _res = {v___x_3466_, v_tag_3467_};
return _res;
}
else
{
lean_object* v___y_3468_; uint8_t v___y_3469_; 
lean_dec(v___x_3466_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_val_3457_, v_a_3447_, v_a_3448_, v_a_3449_, v_a_3450_, v_a_3451_, v_a_3452_);
v___y_3468_ = _res.v0;
v___y_3469_ = _res.v1;
}
if (v___y_3469_ == 0)
{
lean_object* v___x_3470_; lean_object* v_share_3471_; lean_object* v_maxFVar_3472_; lean_object* v_proofInstInfo_3473_; lean_object* v_proofInstInfoFVar_3474_; lean_object* v_letValue_3475_; lean_object* v_inferType_3476_; lean_object* v_getLevel_3477_; lean_object* v_congrInfo_3478_; lean_object* v_defEqI_3479_; lean_object* v_extensions_3480_; lean_object* v_issues_3481_; lean_object* v_canon_3482_; lean_object* v_instanceOverrides_3483_; uint8_t v_debug_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3497_; 
v___x_3470_ = lean_st_ref_take(v_a_3448_);
v_share_3471_ = lean_ctor_get(v___x_3470_, 0);
v_maxFVar_3472_ = lean_ctor_get(v___x_3470_, 1);
v_proofInstInfo_3473_ = lean_ctor_get(v___x_3470_, 2);
v_proofInstInfoFVar_3474_ = lean_ctor_get(v___x_3470_, 3);
v_letValue_3475_ = lean_ctor_get(v___x_3470_, 4);
v_inferType_3476_ = lean_ctor_get(v___x_3470_, 5);
v_getLevel_3477_ = lean_ctor_get(v___x_3470_, 6);
v_congrInfo_3478_ = lean_ctor_get(v___x_3470_, 7);
v_defEqI_3479_ = lean_ctor_get(v___x_3470_, 8);
v_extensions_3480_ = lean_ctor_get(v___x_3470_, 9);
v_issues_3481_ = lean_ctor_get(v___x_3470_, 10);
v_canon_3482_ = lean_ctor_get(v___x_3470_, 11);
v_instanceOverrides_3483_ = lean_ctor_get(v___x_3470_, 12);
v_debug_3484_ = lean_ctor_get_uint8(v___x_3470_, sizeof(void*)*13);
v_isSharedCheck_3497_ = !lean_is_exclusive(v___x_3470_);
if (v_isSharedCheck_3497_ == 0)
{
v___x_3486_ = v___x_3470_;
v_isShared_3487_ = v_isSharedCheck_3497_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_instanceOverrides_3483_);
lean_inc(v_canon_3482_);
lean_inc(v_issues_3481_);
lean_inc(v_extensions_3480_);
lean_inc(v_defEqI_3479_);
lean_inc(v_congrInfo_3478_);
lean_inc(v_getLevel_3477_);
lean_inc(v_inferType_3476_);
lean_inc(v_letValue_3475_);
lean_inc(v_proofInstInfoFVar_3474_);
lean_inc(v_proofInstInfo_3473_);
lean_inc(v_maxFVar_3472_);
lean_inc(v_share_3471_);
lean_dec(v___x_3470_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3497_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v___x_3488_; lean_object* v___x_3490_; 
lean_inc(v___y_3468_);
v___x_3488_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1___redArg(v_letValue_3475_, v_fvarId_3446_, v___y_3468_);
if (v_isShared_3487_ == 0)
{
lean_ctor_set(v___x_3486_, 4, v___x_3488_);
v___x_3490_ = v___x_3486_;
goto v_reusejp_3489_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_share_3471_);
lean_ctor_set(v_reuseFailAlloc_3496_, 1, v_maxFVar_3472_);
lean_ctor_set(v_reuseFailAlloc_3496_, 2, v_proofInstInfo_3473_);
lean_ctor_set(v_reuseFailAlloc_3496_, 3, v_proofInstInfoFVar_3474_);
lean_ctor_set(v_reuseFailAlloc_3496_, 4, v___x_3488_);
lean_ctor_set(v_reuseFailAlloc_3496_, 5, v_inferType_3476_);
lean_ctor_set(v_reuseFailAlloc_3496_, 6, v_getLevel_3477_);
lean_ctor_set(v_reuseFailAlloc_3496_, 7, v_congrInfo_3478_);
lean_ctor_set(v_reuseFailAlloc_3496_, 8, v_defEqI_3479_);
lean_ctor_set(v_reuseFailAlloc_3496_, 9, v_extensions_3480_);
lean_ctor_set(v_reuseFailAlloc_3496_, 10, v_issues_3481_);
lean_ctor_set(v_reuseFailAlloc_3496_, 11, v_canon_3482_);
lean_ctor_set(v_reuseFailAlloc_3496_, 12, v_instanceOverrides_3483_);
lean_ctor_set_uint8(v_reuseFailAlloc_3496_, sizeof(void*)*13, v_debug_3484_);
v___x_3490_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3489_;
}
v_reusejp_3489_:
{
lean_object* v___x_3491_; lean_object* v___x_3493_; 
v___x_3491_ = lean_st_ref_put(v_a_3448_, v___x_3490_);
if (v_isShared_3463_ == 0)
{
lean_ctor_set(v___x_3462_, 0, v___y_3468_);
v___x_3493_ = v___x_3462_;
goto v_reusejp_3492_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v___y_3468_);
v___x_3493_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3492_;
}
v_reusejp_3492_:
{
uint8_t v_tag_3494_; 
v_tag_3494_ = 0;
struct lean_results_1 _res = {v___x_3493_, v_tag_3494_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3498_; 
lean_del_object(v___x_3462_);
lean_dec(v_fvarId_3446_);
v_tag_3498_ = 1;
struct lean_results_1 _res = {v___y_3468_, v_tag_3498_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3501_; 
lean_dec(v_fvarId_3446_);
v_tag_3501_ = 0;
struct lean_results_1 _res = {v___y_3455_, v_tag_3501_};
return _res;
}
}
else
{
lean_object* v___x_3502_; uint8_t v_tag_3503_; 
lean_dec(v___y_3455_);
lean_dec(v_fvarId_3446_);
v___x_3502_ = lean_box(0);
v_tag_3503_ = 0;
struct lean_results_1 _res = {v___x_3502_, v_tag_3503_};
return _res;
}
}
else
{
lean_dec(v_fvarId_3446_);
struct lean_results_1 _res = {v___y_3455_, v___y_3456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getLetValueS_x3f___boxed(lean_object* v_fvarId_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_){
_start:
{
lean_object* v_res_3512_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLetValueS_x3f(v_fvarId_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_);
v_res_3512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3512_, 0, _res.v0);
}
lean_dec(v_a_3510_);
lean_dec_ref(v_a_3509_);
lean_dec(v_a_3508_);
lean_dec_ref(v_a_3507_);
lean_dec(v_a_3506_);
lean_dec_ref(v_a_3505_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0(lean_object* v_00_u03b2_3513_, lean_object* v_x_3514_, lean_object* v_x_3515_){
_start:
{
lean_object* v___x_3516_; 
v___x_3516_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___redArg(v_x_3514_, v_x_3515_);
return v___x_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0___boxed(lean_object* v_00_u03b2_3517_, lean_object* v_x_3518_, lean_object* v_x_3519_){
_start:
{
lean_object* v_res_3520_; 
v_res_3520_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0(v_00_u03b2_3517_, v_x_3518_, v_x_3519_);
lean_dec(v_x_3519_);
lean_dec_ref(v_x_3518_);
return v_res_3520_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1(lean_object* v_00_u03b2_3521_, lean_object* v_x_3522_, lean_object* v_x_3523_, lean_object* v_x_3524_){
_start:
{
lean_object* v___x_3525_; 
v___x_3525_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1___redArg(v_x_3522_, v_x_3523_, v_x_3524_);
return v___x_3525_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0(lean_object* v_00_u03b2_3526_, lean_object* v_x_3527_, size_t v_x_3528_, lean_object* v_x_3529_){
_start:
{
lean_object* v___x_3530_; 
v___x_3530_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___redArg(v_x_3527_, v_x_3528_, v_x_3529_);
return v___x_3530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3531_, lean_object* v_x_3532_, lean_object* v_x_3533_, lean_object* v_x_3534_){
_start:
{
size_t v_x_4062__boxed_3535_; lean_object* v_res_3536_; 
v_x_4062__boxed_3535_ = lean_unbox_usize(v_x_3533_);
lean_dec(v_x_3533_);
v_res_3536_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0(v_00_u03b2_3531_, v_x_3532_, v_x_4062__boxed_3535_, v_x_3534_);
lean_dec(v_x_3534_);
lean_dec_ref(v_x_3532_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2(lean_object* v_00_u03b2_3537_, lean_object* v_x_3538_, size_t v_x_3539_, size_t v_x_3540_, lean_object* v_x_3541_, lean_object* v_x_3542_){
_start:
{
lean_object* v___x_3543_; 
v___x_3543_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg(v_x_3538_, v_x_3539_, v_x_3540_, v_x_3541_, v_x_3542_);
return v___x_3543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3544_, lean_object* v_x_3545_, lean_object* v_x_3546_, lean_object* v_x_3547_, lean_object* v_x_3548_, lean_object* v_x_3549_){
_start:
{
size_t v_x_4073__boxed_3550_; size_t v_x_4074__boxed_3551_; lean_object* v_res_3552_; 
v_x_4073__boxed_3550_ = lean_unbox_usize(v_x_3546_);
lean_dec(v_x_3546_);
v_x_4074__boxed_3551_ = lean_unbox_usize(v_x_3547_);
lean_dec(v_x_3547_);
v_res_3552_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2(v_00_u03b2_3544_, v_x_3545_, v_x_4073__boxed_3550_, v_x_4074__boxed_3551_, v_x_3548_, v_x_3549_);
return v_res_3552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3553_, lean_object* v_keys_3554_, lean_object* v_vals_3555_, lean_object* v_heq_3556_, lean_object* v_k_3557_, lean_object* v_miss_3558_, size_t v_i_3559_){
_start:
{
lean_object* v___x_3560_; 
v___x_3560_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___redArg(v_keys_3554_, v_vals_3555_, v_k_3557_, v_miss_3558_, v_i_3559_);
return v___x_3560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3561_, lean_object* v_keys_3562_, lean_object* v_vals_3563_, lean_object* v_heq_3564_, lean_object* v_k_3565_, lean_object* v_miss_3566_, lean_object* v_i_3567_){
_start:
{
size_t v_i_boxed_3568_; lean_object* v_res_3569_; 
v_i_boxed_3568_ = lean_unbox_usize(v_i_3567_);
lean_dec(v_i_3567_);
v_res_3569_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__0_spec__0_spec__1(v_00_u03b2_3561_, v_keys_3562_, v_vals_3563_, v_heq_3564_, v_k_3565_, v_miss_3566_, v_i_boxed_3568_);
lean_dec(v_miss_3566_);
lean_dec(v_k_3565_);
lean_dec_ref(v_vals_3563_);
lean_dec_ref(v_keys_3562_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_3570_, lean_object* v_n_3571_, lean_object* v_k_3572_, lean_object* v_v_3573_){
_start:
{
lean_object* v___x_3574_; 
v___x_3574_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4___redArg(v_n_3571_, v_k_3572_, v_v_3573_);
return v___x_3574_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_3575_, size_t v_depth_3576_, lean_object* v_keys_3577_, lean_object* v_vals_3578_, lean_object* v_heq_3579_, lean_object* v_i_3580_, lean_object* v_entries_3581_){
_start:
{
lean_object* v___x_3582_; 
v___x_3582_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___redArg(v_depth_3576_, v_keys_3577_, v_vals_3578_, v_i_3580_, v_entries_3581_);
return v___x_3582_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_3583_, lean_object* v_depth_3584_, lean_object* v_keys_3585_, lean_object* v_vals_3586_, lean_object* v_heq_3587_, lean_object* v_i_3588_, lean_object* v_entries_3589_){
_start:
{
size_t v_depth_boxed_3590_; lean_object* v_res_3591_; 
v_depth_boxed_3590_ = lean_unbox_usize(v_depth_3584_);
lean_dec(v_depth_3584_);
v_res_3591_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__5(v_00_u03b2_3583_, v_depth_boxed_3590_, v_keys_3585_, v_vals_3586_, v_heq_3587_, v_i_3588_, v_entries_3589_);
lean_dec_ref(v_vals_3586_);
lean_dec_ref(v_keys_3585_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_3592_, lean_object* v_x_3593_, lean_object* v_x_3594_, lean_object* v_x_3595_, lean_object* v_x_3596_){
_start:
{
lean_object* v___x_3597_; 
v___x_3597_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_3593_, v_x_3594_, v_x_3595_, v_x_3596_);
return v___x_3597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_share(lean_object* v_e_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_){
_start:
{
return l_Lean_Meta_Sym_shareCommonInc(v_e_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_, v_a_3603_, v_a_3604_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_share___boxed(lean_object* v_e_3608_, lean_object* v_a_3609_, lean_object* v_a_3610_, lean_object* v_a_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_, lean_object* v_a_3614_, lean_object* v_a_3615_){
_start:
{
lean_object* v_res_3616_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_share(v_e_3608_, v_a_3609_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_);
v_res_3616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3616_, 0, _res.v0);
}
lean_dec(v_a_3614_);
lean_dec_ref(v_a_3613_);
lean_dec(v_a_3612_);
lean_dec_ref(v_a_3611_);
lean_dec(v_a_3610_);
lean_dec_ref(v_a_3609_);
return v_res_3616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDebugEnabled___redArg(lean_object* v_a_3617_){
_start:
{
lean_object* v___x_3619_; uint8_t v_debug_3620_; uint8_t v_tag_3621_; lean_object* v___x_3622_; 
v___x_3619_ = lean_st_ref_get(v_a_3617_);
v_debug_3620_ = lean_ctor_get_uint8(v___x_3619_, sizeof(void*)*13);
lean_dec(v___x_3619_);
v_tag_3621_ = 0;
v___x_3622_ = lean_box(v_debug_3620_);
struct lean_results_1 _res = {v___x_3622_, v_tag_3621_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDebugEnabled___redArg___boxed(lean_object* v_a_3623_, lean_object* v_a_3624_){
_start:
{
lean_object* v_res_3625_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDebugEnabled___redArg(v_a_3623_);
v_res_3625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3625_, 0, _res.v0);
}
lean_dec(v_a_3623_);
return v_res_3625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDebugEnabled(lean_object* v_a_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_){
_start:
{
lean_object* v___x_3633_; uint8_t v_debug_3634_; uint8_t v_tag_3635_; lean_object* v___x_3636_; 
v___x_3633_ = lean_st_ref_get(v_a_3627_);
v_debug_3634_ = lean_ctor_get_uint8(v___x_3633_, sizeof(void*)*13);
lean_dec(v___x_3633_);
v_tag_3635_ = 0;
v___x_3636_ = lean_box(v_debug_3634_);
struct lean_results_1 _res = {v___x_3636_, v_tag_3635_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDebugEnabled___boxed(lean_object* v_a_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_, lean_object* v_a_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_, lean_object* v_a_3643_){
_start:
{
lean_object* v_res_3644_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDebugEnabled(v_a_3637_, v_a_3638_, v_a_3639_, v_a_3640_, v_a_3641_, v_a_3642_);
v_res_3644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3644_, 0, _res.v0);
}
lean_dec(v_a_3642_);
lean_dec_ref(v_a_3641_);
lean_dec(v_a_3640_);
lean_dec_ref(v_a_3639_);
lean_dec(v_a_3638_);
lean_dec_ref(v_a_3637_);
return v_res_3644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object* v_a_3645_){
_start:
{
lean_object* v_config_3647_; uint8_t v_tag_3648_; 
v_config_3647_ = lean_ctor_get(v_a_3645_, 1);
v_tag_3648_ = 0;
lean_inc_ref(v_config_3647_);
struct lean_results_1 _res = {v_config_3647_, v_tag_3648_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getConfig___redArg___boxed(lean_object* v_a_3649_, lean_object* v_a_3650_){
_start:
{
lean_object* v_res_3651_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_3649_);
v_res_3651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3651_, 0, _res.v0);
}
lean_dec_ref(v_a_3649_);
return v_res_3651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getConfig(lean_object* v_a_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_){
_start:
{
return l_Lean_Meta_Sym_getConfig___redArg(v_a_3652_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getConfig___boxed(lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_, lean_object* v_a_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_){
_start:
{
lean_object* v_res_3668_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig(v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, v_a_3666_);
v_res_3668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3668_, 0, _res.v0);
}
lean_dec(v_a_3666_);
lean_dec_ref(v_a_3665_);
lean_dec(v_a_3664_);
lean_dec_ref(v_a_3663_);
lean_dec(v_a_3662_);
lean_dec_ref(v_a_3661_);
return v_res_3668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg(lean_object* v_cls_3669_, lean_object* v_msg_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_){
_start:
{
lean_object* v_ref_3676_; lean_object* v___y_3677_; uint8_t v___y_3678_; lean_object* v___x_3679_; lean_object* v_traceState_3680_; lean_object* v_env_3681_; lean_object* v_nextMacroScope_3682_; lean_object* v_ngen_3683_; lean_object* v_auxDeclNGen_3684_; lean_object* v_cache_3685_; lean_object* v_recordedDeps_3686_; lean_object* v_messages_3687_; lean_object* v_infoState_3688_; lean_object* v_snapshotTasks_3689_; lean_object* v___x_3691_; uint8_t v_isShared_3692_; uint8_t v_isSharedCheck_3717_; 
v_ref_3676_ = lean_ctor_get(v___y_3673_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(v_msg_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
v___y_3677_ = _res.v0;
v___y_3678_ = _res.v1;
}
v___x_3679_ = lean_st_ref_take(v___y_3674_);
v_traceState_3680_ = lean_ctor_get(v___x_3679_, 4);
v_env_3681_ = lean_ctor_get(v___x_3679_, 0);
v_nextMacroScope_3682_ = lean_ctor_get(v___x_3679_, 1);
v_ngen_3683_ = lean_ctor_get(v___x_3679_, 2);
v_auxDeclNGen_3684_ = lean_ctor_get(v___x_3679_, 3);
v_cache_3685_ = lean_ctor_get(v___x_3679_, 5);
v_recordedDeps_3686_ = lean_ctor_get(v___x_3679_, 6);
v_messages_3687_ = lean_ctor_get(v___x_3679_, 7);
v_infoState_3688_ = lean_ctor_get(v___x_3679_, 8);
v_snapshotTasks_3689_ = lean_ctor_get(v___x_3679_, 9);
v_isSharedCheck_3717_ = !lean_is_exclusive(v___x_3679_);
if (v_isSharedCheck_3717_ == 0)
{
v___x_3691_ = v___x_3679_;
v_isShared_3692_ = v_isSharedCheck_3717_;
goto v_resetjp_3690_;
}
else
{
lean_inc(v_snapshotTasks_3689_);
lean_inc(v_infoState_3688_);
lean_inc(v_messages_3687_);
lean_inc(v_recordedDeps_3686_);
lean_inc(v_cache_3685_);
lean_inc(v_traceState_3680_);
lean_inc(v_auxDeclNGen_3684_);
lean_inc(v_ngen_3683_);
lean_inc(v_nextMacroScope_3682_);
lean_inc(v_env_3681_);
lean_dec(v___x_3679_);
v___x_3691_ = lean_box(0);
v_isShared_3692_ = v_isSharedCheck_3717_;
goto v_resetjp_3690_;
}
v_resetjp_3690_:
{
uint64_t v_tid_3693_; lean_object* v_traces_3694_; lean_object* v___x_3696_; uint8_t v_isShared_3697_; uint8_t v_isSharedCheck_3716_; 
v_tid_3693_ = lean_ctor_get_uint64(v_traceState_3680_, sizeof(void*)*1);
v_traces_3694_ = lean_ctor_get(v_traceState_3680_, 0);
v_isSharedCheck_3716_ = !lean_is_exclusive(v_traceState_3680_);
if (v_isSharedCheck_3716_ == 0)
{
v___x_3696_ = v_traceState_3680_;
v_isShared_3697_ = v_isSharedCheck_3716_;
goto v_resetjp_3695_;
}
else
{
lean_inc(v_traces_3694_);
lean_dec(v_traceState_3680_);
v___x_3696_ = lean_box(0);
v_isShared_3697_ = v_isSharedCheck_3716_;
goto v_resetjp_3695_;
}
v_resetjp_3695_:
{
lean_object* v___x_3698_; lean_object* v___x_3699_; double v___x_3700_; uint8_t v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3709_; 
v___x_3698_ = lean_box(0);
v___x_3699_ = lean_box(0);
v___x_3700_ = lean_float_of_bits(0ULL);
v___x_3701_ = 0;
v___x_3702_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0));
v___x_3703_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3703_, 0, v_cls_3669_);
lean_ctor_set(v___x_3703_, 1, v___x_3699_);
lean_ctor_set(v___x_3703_, 2, v___x_3702_);
lean_ctor_set_float(v___x_3703_, sizeof(void*)*3, v___x_3700_);
lean_ctor_set_float(v___x_3703_, sizeof(void*)*3 + 8, v___x_3700_);
lean_ctor_set_uint8(v___x_3703_, sizeof(void*)*3 + 16, v___x_3701_);
v___x_3704_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__1));
v___x_3705_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3705_, 0, v___x_3703_);
lean_ctor_set(v___x_3705_, 1, v___y_3677_);
lean_ctor_set(v___x_3705_, 2, v___x_3704_);
lean_inc(v_ref_3676_);
v___x_3706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3706_, 0, v_ref_3676_);
lean_ctor_set(v___x_3706_, 1, v___x_3705_);
v___x_3707_ = l_Lean_PersistentArray_push___redArg(v_traces_3694_, v___x_3706_);
if (v_isShared_3697_ == 0)
{
lean_ctor_set(v___x_3696_, 0, v___x_3707_);
v___x_3709_ = v___x_3696_;
goto v_reusejp_3708_;
}
else
{
lean_object* v_reuseFailAlloc_3715_; 
v_reuseFailAlloc_3715_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3715_, 0, v___x_3707_);
lean_ctor_set_uint64(v_reuseFailAlloc_3715_, sizeof(void*)*1, v_tid_3693_);
v___x_3709_ = v_reuseFailAlloc_3715_;
goto v_reusejp_3708_;
}
v_reusejp_3708_:
{
lean_object* v___x_3711_; 
if (v_isShared_3692_ == 0)
{
lean_ctor_set(v___x_3691_, 4, v___x_3709_);
v___x_3711_ = v___x_3691_;
goto v_reusejp_3710_;
}
else
{
lean_object* v_reuseFailAlloc_3714_; 
v_reuseFailAlloc_3714_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3714_, 0, v_env_3681_);
lean_ctor_set(v_reuseFailAlloc_3714_, 1, v_nextMacroScope_3682_);
lean_ctor_set(v_reuseFailAlloc_3714_, 2, v_ngen_3683_);
lean_ctor_set(v_reuseFailAlloc_3714_, 3, v_auxDeclNGen_3684_);
lean_ctor_set(v_reuseFailAlloc_3714_, 4, v___x_3709_);
lean_ctor_set(v_reuseFailAlloc_3714_, 5, v_cache_3685_);
lean_ctor_set(v_reuseFailAlloc_3714_, 6, v_recordedDeps_3686_);
lean_ctor_set(v_reuseFailAlloc_3714_, 7, v_messages_3687_);
lean_ctor_set(v_reuseFailAlloc_3714_, 8, v_infoState_3688_);
lean_ctor_set(v_reuseFailAlloc_3714_, 9, v_snapshotTasks_3689_);
v___x_3711_ = v_reuseFailAlloc_3714_;
goto v_reusejp_3710_;
}
v_reusejp_3710_:
{
lean_object* v___x_3712_; uint8_t v_tag_3713_; 
v___x_3712_ = lean_st_ref_put(v___y_3674_, v___x_3711_);
v_tag_3713_ = 0;
struct lean_results_1 _res = {v___x_3698_, v_tag_3713_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg___boxed(lean_object* v_cls_3718_, lean_object* v_msg_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_){
_start:
{
lean_object* v_res_3725_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg(v_cls_3718_, v_msg_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
v_res_3725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3725_, 0, _res.v0);
}
lean_dec(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec(v___y_3721_);
lean_dec_ref(v___y_3720_);
return v_res_3725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object* v_msg_3735_, lean_object* v_a_3736_, lean_object* v_a_3737_, lean_object* v_a_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_){
_start:
{
lean_object* v___y_3746_; uint8_t v___y_3747_; lean_object* v___x_3748_; lean_object* v_share_3749_; lean_object* v_maxFVar_3750_; lean_object* v_proofInstInfo_3751_; lean_object* v_proofInstInfoFVar_3752_; lean_object* v_letValue_3753_; lean_object* v_inferType_3754_; lean_object* v_getLevel_3755_; lean_object* v_congrInfo_3756_; lean_object* v_defEqI_3757_; lean_object* v_extensions_3758_; lean_object* v_issues_3759_; lean_object* v_canon_3760_; lean_object* v_instanceOverrides_3761_; uint8_t v_debug_3762_; lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3783_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0_spec__0(v_msg_3735_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_);
v___y_3746_ = _res.v0;
v___y_3747_ = _res.v1;
}
v___x_3748_ = lean_st_ref_take(v_a_3737_);
v_share_3749_ = lean_ctor_get(v___x_3748_, 0);
v_maxFVar_3750_ = lean_ctor_get(v___x_3748_, 1);
v_proofInstInfo_3751_ = lean_ctor_get(v___x_3748_, 2);
v_proofInstInfoFVar_3752_ = lean_ctor_get(v___x_3748_, 3);
v_letValue_3753_ = lean_ctor_get(v___x_3748_, 4);
v_inferType_3754_ = lean_ctor_get(v___x_3748_, 5);
v_getLevel_3755_ = lean_ctor_get(v___x_3748_, 6);
v_congrInfo_3756_ = lean_ctor_get(v___x_3748_, 7);
v_defEqI_3757_ = lean_ctor_get(v___x_3748_, 8);
v_extensions_3758_ = lean_ctor_get(v___x_3748_, 9);
v_issues_3759_ = lean_ctor_get(v___x_3748_, 10);
v_canon_3760_ = lean_ctor_get(v___x_3748_, 11);
v_instanceOverrides_3761_ = lean_ctor_get(v___x_3748_, 12);
v_debug_3762_ = lean_ctor_get_uint8(v___x_3748_, sizeof(void*)*13);
v_isSharedCheck_3783_ = !lean_is_exclusive(v___x_3748_);
if (v_isSharedCheck_3783_ == 0)
{
v___x_3764_ = v___x_3748_;
v_isShared_3765_ = v_isSharedCheck_3783_;
goto v_resetjp_3763_;
}
else
{
lean_inc(v_instanceOverrides_3761_);
lean_inc(v_canon_3760_);
lean_inc(v_issues_3759_);
lean_inc(v_extensions_3758_);
lean_inc(v_defEqI_3757_);
lean_inc(v_congrInfo_3756_);
lean_inc(v_getLevel_3755_);
lean_inc(v_inferType_3754_);
lean_inc(v_letValue_3753_);
lean_inc(v_proofInstInfoFVar_3752_);
lean_inc(v_proofInstInfo_3751_);
lean_inc(v_maxFVar_3750_);
lean_inc(v_share_3749_);
lean_dec(v___x_3748_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3783_;
goto v_resetjp_3763_;
}
v___jp_3743_:
{
lean_object* v___x_3744_; uint8_t v_tag_3745_; 
v___x_3744_ = lean_box(0);
v_tag_3745_ = 0;
struct lean_results_1 _res = {v___x_3744_, v_tag_3745_};
return _res;
}
v_resetjp_3763_:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3771_; 
v___x_3766_ = ((lean_object*)(l_Lean_Meta_Sym_reportIssue___closed__2));
v___x_3767_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__1));
lean_inc(v___y_3746_);
v___x_3768_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3768_, 0, v___x_3766_);
lean_ctor_set(v___x_3768_, 1, v___y_3746_);
lean_ctor_set(v___x_3768_, 2, v___x_3767_);
v___x_3769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3769_, 0, v___x_3768_);
lean_ctor_set(v___x_3769_, 1, v_issues_3759_);
if (v_isShared_3765_ == 0)
{
lean_ctor_set(v___x_3764_, 10, v___x_3769_);
v___x_3771_ = v___x_3764_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v_share_3749_);
lean_ctor_set(v_reuseFailAlloc_3782_, 1, v_maxFVar_3750_);
lean_ctor_set(v_reuseFailAlloc_3782_, 2, v_proofInstInfo_3751_);
lean_ctor_set(v_reuseFailAlloc_3782_, 3, v_proofInstInfoFVar_3752_);
lean_ctor_set(v_reuseFailAlloc_3782_, 4, v_letValue_3753_);
lean_ctor_set(v_reuseFailAlloc_3782_, 5, v_inferType_3754_);
lean_ctor_set(v_reuseFailAlloc_3782_, 6, v_getLevel_3755_);
lean_ctor_set(v_reuseFailAlloc_3782_, 7, v_congrInfo_3756_);
lean_ctor_set(v_reuseFailAlloc_3782_, 8, v_defEqI_3757_);
lean_ctor_set(v_reuseFailAlloc_3782_, 9, v_extensions_3758_);
lean_ctor_set(v_reuseFailAlloc_3782_, 10, v___x_3769_);
lean_ctor_set(v_reuseFailAlloc_3782_, 11, v_canon_3760_);
lean_ctor_set(v_reuseFailAlloc_3782_, 12, v_instanceOverrides_3761_);
lean_ctor_set_uint8(v_reuseFailAlloc_3782_, sizeof(void*)*13, v_debug_3762_);
v___x_3771_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
lean_object* v___x_3772_; lean_object* v_toCold_3773_; lean_object* v_options_3774_; uint8_t v_hasTrace_3775_; 
v___x_3772_ = lean_st_ref_put(v_a_3737_, v___x_3771_);
v_toCold_3773_ = lean_ctor_get(v_a_3740_, 0);
v_options_3774_ = lean_ctor_get(v_toCold_3773_, 2);
v_hasTrace_3775_ = lean_ctor_get_uint8(v_options_3774_, sizeof(void*)*1);
if (v_hasTrace_3775_ == 0)
{
lean_dec(v___y_3746_);
goto v___jp_3743_;
}
else
{
lean_object* v_inheritedTraceOptions_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; uint8_t v___x_3779_; 
v_inheritedTraceOptions_3776_ = lean_ctor_get(v_toCold_3773_, 11);
v___x_3777_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn___closed__1_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2_));
v___x_3778_ = lean_obj_once(&l_Lean_Meta_Sym_foldProjs___lam__1___closed__2, &l_Lean_Meta_Sym_foldProjs___lam__1___closed__2_once, _init_l_Lean_Meta_Sym_foldProjs___lam__1___closed__2);
v___x_3779_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3776_, v_options_3774_, v___x_3778_);
if (v___x_3779_ == 0)
{
lean_dec(v___y_3746_);
goto v___jp_3743_;
}
else
{
return l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg(v___x_3777_, v___y_3746_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reportIssue___boxed(lean_object* v_msg_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_, lean_object* v_a_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_){
_start:
{
lean_object* v_res_3792_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v_msg_3784_, v_a_3785_, v_a_3786_, v_a_3787_, v_a_3788_, v_a_3789_, v_a_3790_);
v_res_3792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3792_, 0, _res.v0);
}
lean_dec(v_a_3790_);
lean_dec_ref(v_a_3789_);
lean_dec(v_a_3788_);
lean_dec_ref(v_a_3787_);
lean_dec(v_a_3786_);
lean_dec_ref(v_a_3785_);
return v_res_3792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0(lean_object* v_cls_3793_, lean_object* v_msg_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___redArg(v_cls_3793_, v_msg_3794_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0___boxed(lean_object* v_cls_3804_, lean_object* v_msg_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_){
_start:
{
lean_object* v_res_3813_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Sym_reportIssue_spec__0(v_cls_3804_, v_msg_3805_, v___y_3806_, v___y_3807_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_);
v_res_3813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3813_, 0, _res.v0);
}
lean_dec(v___y_3811_);
lean_dec_ref(v___y_3810_);
lean_dec(v___y_3809_);
lean_dec_ref(v___y_3808_);
lean_dec(v___y_3807_);
lean_dec_ref(v___y_3806_);
return v_res_3813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reportIssueIfVerbose(lean_object* v_msg_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_){
_start:
{
lean_object* v___y_3822_; uint8_t v___y_3823_; uint8_t v_verbose_3824_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_3815_);
v___y_3822_ = _res.v0;
v___y_3823_ = _res.v1;
}
v_verbose_3824_ = lean_ctor_get_uint8(v___y_3822_, 0);
lean_dec(v___y_3822_);
if (v_verbose_3824_ == 0)
{
lean_object* v___x_3825_; uint8_t v_tag_3826_; 
lean_dec_ref(v_msg_3814_);
v___x_3825_ = lean_box(0);
v_tag_3826_ = 0;
struct lean_results_1 _res = {v___x_3825_, v_tag_3826_};
return _res;
}
else
{
return l_Lean_Meta_Sym_reportIssue(v_msg_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reportIssueIfVerbose___boxed(lean_object* v_msg_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_){
_start:
{
lean_object* v_res_3837_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssueIfVerbose(v_msg_3829_, v_a_3830_, v_a_3831_, v_a_3832_, v_a_3833_, v_a_3834_, v_a_3835_);
v_res_3837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3837_, 0, _res.v0);
}
lean_dec(v_a_3835_);
lean_dec_ref(v_a_3834_);
lean_dec(v_a_3833_);
lean_dec_ref(v_a_3832_);
lean_dec(v_a_3831_);
lean_dec_ref(v_a_3830_);
return v_res_3837_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__7(void){
_start:
{
lean_object* v___x_3853_; lean_object* v___x_3854_; 
v___x_3853_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__6));
v___x_3854_ = l_String_toRawSubstring_x27(v___x_3853_);
return v___x_3854_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24(void){
_start:
{
lean_object* v___x_3892_; lean_object* v___x_3893_; 
v___x_3892_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Sym_foldProjs_spec__0___closed__0));
v___x_3893_ = l_String_toRawSubstring_x27(v___x_3892_);
return v___x_3893_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30(void){
_start:
{
lean_object* v___x_3905_; lean_object* v___x_3906_; 
v___x_3905_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__29));
v___x_3906_ = l_String_toRawSubstring_x27(v___x_3905_);
return v___x_3906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro(lean_object* v_s_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_){
_start:
{
lean_object* v_msg_3933_; lean_object* v_quotContext_3934_; lean_object* v_currMacroScope_3935_; lean_object* v_ref_3936_; lean_object* v___y_3937_; lean_object* v___x_3952_; lean_object* v___x_3953_; uint8_t v___x_3954_; 
lean_inc(v_s_3929_);
v___x_3952_ = l_Lean_Syntax_getKind(v_s_3929_);
v___x_3953_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__16));
v___x_3954_ = lean_name_eq(v___x_3952_, v___x_3953_);
lean_dec(v___x_3952_);
if (v___x_3954_ == 0)
{
lean_object* v_quotContext_3955_; lean_object* v_currMacroScope_3956_; lean_object* v_ref_3957_; lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; 
v_quotContext_3955_ = lean_ctor_get(v_a_3930_, 1);
v_currMacroScope_3956_ = lean_ctor_get(v_a_3930_, 2);
v_ref_3957_ = lean_ctor_get(v_a_3930_, 5);
v___x_3958_ = l_Lean_SourceInfo_fromRef(v_ref_3957_, v___x_3954_);
v___x_3959_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18));
v___x_3960_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20));
v___x_3961_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__21));
lean_inc_n(v___x_3958_, 8);
v___x_3962_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3962_, 0, v___x_3958_);
lean_ctor_set(v___x_3962_, 1, v___x_3961_);
v___x_3963_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__23));
v___x_3964_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24);
v___x_3965_ = lean_box(0);
lean_inc_n(v_currMacroScope_3956_, 3);
lean_inc_n(v_quotContext_3955_, 3);
v___x_3966_ = l_Lean_addMacroScope(v_quotContext_3955_, v___x_3965_, v_currMacroScope_3956_);
v___x_3967_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__27));
v___x_3968_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3968_, 0, v___x_3958_);
lean_ctor_set(v___x_3968_, 1, v___x_3964_);
lean_ctor_set(v___x_3968_, 2, v___x_3966_);
lean_ctor_set(v___x_3968_, 3, v___x_3967_);
v___x_3969_ = l_Lean_Syntax_node1(v___x_3958_, v___x_3963_, v___x_3968_);
v___x_3970_ = l_Lean_Syntax_node2(v___x_3958_, v___x_3960_, v___x_3962_, v___x_3969_);
v___x_3971_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__28));
v___x_3972_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3972_, 0, v___x_3958_);
lean_ctor_set(v___x_3972_, 1, v___x_3971_);
v___x_3973_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14));
v___x_3974_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30);
v___x_3975_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__31));
v___x_3976_ = l_Lean_addMacroScope(v_quotContext_3955_, v___x_3975_, v_currMacroScope_3956_);
v___x_3977_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__36));
v___x_3978_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3978_, 0, v___x_3958_);
lean_ctor_set(v___x_3978_, 1, v___x_3974_);
lean_ctor_set(v___x_3978_, 2, v___x_3976_);
lean_ctor_set(v___x_3978_, 3, v___x_3977_);
v___x_3979_ = l_Lean_Syntax_node1(v___x_3958_, v___x_3973_, v___x_3978_);
v___x_3980_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__37));
v___x_3981_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3981_, 0, v___x_3958_);
lean_ctor_set(v___x_3981_, 1, v___x_3980_);
v___x_3982_ = l_Lean_Syntax_node5(v___x_3958_, v___x_3959_, v___x_3970_, v_s_3929_, v___x_3972_, v___x_3979_, v___x_3981_);
v_msg_3933_ = v___x_3982_;
v_quotContext_3934_ = v_quotContext_3955_;
v_currMacroScope_3935_ = v_currMacroScope_3956_;
v_ref_3936_ = v_ref_3957_;
v___y_3937_ = v_a_3931_;
goto v___jp_3932_;
}
else
{
lean_object* v_quotContext_3983_; lean_object* v_currMacroScope_3984_; lean_object* v_ref_3985_; uint8_t v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; 
v_quotContext_3983_ = lean_ctor_get(v_a_3930_, 1);
v_currMacroScope_3984_ = lean_ctor_get(v_a_3930_, 2);
v_ref_3985_ = lean_ctor_get(v_a_3930_, 5);
v___x_3986_ = 0;
v___x_3987_ = l_Lean_SourceInfo_fromRef(v_ref_3985_, v___x_3986_);
v___x_3988_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39));
v___x_3989_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__40));
lean_inc(v___x_3987_);
v___x_3990_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3987_);
lean_ctor_set(v___x_3990_, 1, v___x_3989_);
v___x_3991_ = l_Lean_Syntax_node2(v___x_3987_, v___x_3988_, v___x_3990_, v_s_3929_);
lean_inc(v_currMacroScope_3984_);
lean_inc(v_quotContext_3983_);
v_msg_3933_ = v___x_3991_;
v_quotContext_3934_ = v_quotContext_3983_;
v_currMacroScope_3935_ = v_currMacroScope_3984_;
v_ref_3936_ = v_ref_3985_;
v___y_3937_ = v_a_3931_;
goto v___jp_3932_;
}
v___jp_3932_:
{
uint8_t v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v___x_3938_ = 0;
v___x_3939_ = l_Lean_SourceInfo_fromRef(v_ref_3936_, v___x_3938_);
v___x_3940_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3));
v___x_3941_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5));
v___x_3942_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__7, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__7_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__7);
v___x_3943_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__9));
v___x_3944_ = l_Lean_addMacroScope(v_quotContext_3934_, v___x_3943_, v_currMacroScope_3935_);
v___x_3945_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__12));
lean_inc_n(v___x_3939_, 3);
v___x_3946_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3946_, 0, v___x_3939_);
lean_ctor_set(v___x_3946_, 1, v___x_3942_);
lean_ctor_set(v___x_3946_, 2, v___x_3944_);
lean_ctor_set(v___x_3946_, 3, v___x_3945_);
v___x_3947_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14));
v___x_3948_ = l_Lean_Syntax_node1(v___x_3939_, v___x_3947_, v_msg_3933_);
v___x_3949_ = l_Lean_Syntax_node2(v___x_3939_, v___x_3941_, v___x_3946_, v___x_3948_);
v___x_3950_ = l_Lean_Syntax_node1(v___x_3939_, v___x_3940_, v___x_3949_);
v___x_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3950_);
lean_ctor_set(v___x_3951_, 1, v___y_3937_);
return v___x_3951_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___boxed(lean_object* v_s_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_){
_start:
{
lean_object* v_res_3995_; 
v_res_3995_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro(v_s_3992_, v_a_3993_, v_a_3994_);
lean_dec_ref(v_a_3993_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportIssue_x21______1(lean_object* v_x_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_){
_start:
{
lean_object* v___x_4039_; uint8_t v___x_4040_; 
v___x_4039_ = ((lean_object*)(l_Lean_Meta_Sym_doElemReportIssue_x21_____00__closed__1));
lean_inc(v_x_4036_);
v___x_4040_ = l_Lean_Syntax_isOfKind(v_x_4036_, v___x_4039_);
if (v___x_4040_ == 0)
{
lean_object* v___x_4041_; lean_object* v___x_4042_; 
lean_dec(v_x_4036_);
v___x_4041_ = lean_box(1);
v___x_4042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4042_, 0, v___x_4041_);
lean_ctor_set(v___x_4042_, 1, v_a_4038_);
return v___x_4042_;
}
else
{
lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v_a_4046_; lean_object* v_a_4047_; lean_object* v___x_4049_; uint8_t v_isShared_4050_; uint8_t v_isSharedCheck_4054_; 
v___x_4043_ = lean_unsigned_to_nat(1u);
v___x_4044_ = l_Lean_Syntax_getArg(v_x_4036_, v___x_4043_);
lean_dec(v_x_4036_);
v___x_4045_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro(v___x_4044_, v_a_4037_, v_a_4038_);
v_a_4046_ = lean_ctor_get(v___x_4045_, 0);
v_a_4047_ = lean_ctor_get(v___x_4045_, 1);
v_isSharedCheck_4054_ = !lean_is_exclusive(v___x_4045_);
if (v_isSharedCheck_4054_ == 0)
{
v___x_4049_ = v___x_4045_;
v_isShared_4050_ = v_isSharedCheck_4054_;
goto v_resetjp_4048_;
}
else
{
lean_inc(v_a_4047_);
lean_inc(v_a_4046_);
lean_dec(v___x_4045_);
v___x_4049_ = lean_box(0);
v_isShared_4050_ = v_isSharedCheck_4054_;
goto v_resetjp_4048_;
}
v_resetjp_4048_:
{
lean_object* v___x_4052_; 
if (v_isShared_4050_ == 0)
{
v___x_4052_ = v___x_4049_;
goto v_reusejp_4051_;
}
else
{
lean_object* v_reuseFailAlloc_4053_; 
v_reuseFailAlloc_4053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4053_, 0, v_a_4046_);
lean_ctor_set(v_reuseFailAlloc_4053_, 1, v_a_4047_);
v___x_4052_ = v_reuseFailAlloc_4053_;
goto v_reusejp_4051_;
}
v_reusejp_4051_:
{
return v___x_4052_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportIssue_x21______1___boxed(lean_object* v_x_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_){
_start:
{
lean_object* v_res_4058_; 
v_res_4058_ = l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportIssue_x21______1(v_x_4055_, v_a_4056_, v_a_4057_);
lean_dec_ref(v_a_4056_);
return v_res_4058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reportDbgIssue(lean_object* v_msg_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_){
_start:
{
lean_object* v___x_4067_; lean_object* v___y_4068_; uint8_t v___y_4069_; uint8_t v_verbose_4070_; 
v___x_4067_ = l_Lean_KVMap_instValueBool;
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_4060_);
v___y_4068_ = _res.v0;
v___y_4069_ = _res.v1;
}
v_verbose_4070_ = lean_ctor_get_uint8(v___y_4068_, 0);
lean_dec(v___y_4068_);
if (v_verbose_4070_ == 0)
{
lean_object* v___x_4071_; uint8_t v_tag_4072_; 
lean_dec_ref(v_msg_4059_);
v___x_4071_ = lean_box(0);
v_tag_4072_ = 0;
struct lean_results_1 _res = {v___x_4071_, v_tag_4072_};
return _res;
}
else
{
lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; uint8_t v___x_4076_; 
v___x_4073_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4064_);
v___x_4074_ = l_Lean_Meta_Sym_sym_debug;
v___x_4075_ = l_Lean_Option_get___redArg(v___x_4067_, v___x_4073_, v___x_4074_);
lean_dec_ref(v___x_4073_);
v___x_4076_ = lean_unbox(v___x_4075_);
lean_dec(v___x_4075_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4077_; uint8_t v_tag_4078_; 
lean_dec_ref(v_msg_4059_);
v___x_4077_ = lean_box(0);
v_tag_4078_ = 0;
struct lean_results_1 _res = {v___x_4077_, v_tag_4078_};
return _res;
}
else
{
return l_Lean_Meta_Sym_reportIssue(v_msg_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reportDbgIssue___boxed(lean_object* v_msg_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_, lean_object* v_a_4084_, lean_object* v_a_4085_, lean_object* v_a_4086_, lean_object* v_a_4087_, lean_object* v_a_4088_){
_start:
{
lean_object* v_res_4089_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportDbgIssue(v_msg_4081_, v_a_4082_, v_a_4083_, v_a_4084_, v_a_4085_, v_a_4086_, v_a_4087_);
v_res_4089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4089_, 0, _res.v0);
}
lean_dec(v_a_4087_);
lean_dec_ref(v_a_4086_);
lean_dec(v_a_4085_);
lean_dec_ref(v_a_4084_);
lean_dec(v_a_4083_);
lean_dec_ref(v_a_4082_);
return v_res_4089_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__1(void){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; 
v___x_4091_ = ((lean_object*)(l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__0));
v___x_4092_ = l_String_toRawSubstring_x27(v___x_4091_);
return v___x_4092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro(lean_object* v_s_4108_, lean_object* v_a_4109_, lean_object* v_a_4110_){
_start:
{
lean_object* v_msg_4112_; lean_object* v_quotContext_4113_; lean_object* v_currMacroScope_4114_; lean_object* v_ref_4115_; lean_object* v___y_4116_; lean_object* v___x_4131_; lean_object* v___x_4132_; uint8_t v___x_4133_; 
lean_inc(v_s_4108_);
v___x_4131_ = l_Lean_Syntax_getKind(v_s_4108_);
v___x_4132_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__16));
v___x_4133_ = lean_name_eq(v___x_4131_, v___x_4132_);
lean_dec(v___x_4131_);
if (v___x_4133_ == 0)
{
lean_object* v_quotContext_4134_; lean_object* v_currMacroScope_4135_; lean_object* v_ref_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; 
v_quotContext_4134_ = lean_ctor_get(v_a_4109_, 1);
v_currMacroScope_4135_ = lean_ctor_get(v_a_4109_, 2);
v_ref_4136_ = lean_ctor_get(v_a_4109_, 5);
v___x_4137_ = l_Lean_SourceInfo_fromRef(v_ref_4136_, v___x_4133_);
v___x_4138_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__18));
v___x_4139_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__20));
v___x_4140_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__21));
lean_inc_n(v___x_4137_, 8);
v___x_4141_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4141_, 0, v___x_4137_);
lean_ctor_set(v___x_4141_, 1, v___x_4140_);
v___x_4142_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__23));
v___x_4143_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__24);
v___x_4144_ = lean_box(0);
lean_inc_n(v_currMacroScope_4135_, 3);
lean_inc_n(v_quotContext_4134_, 3);
v___x_4145_ = l_Lean_addMacroScope(v_quotContext_4134_, v___x_4144_, v_currMacroScope_4135_);
v___x_4146_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__27));
v___x_4147_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4147_, 0, v___x_4137_);
lean_ctor_set(v___x_4147_, 1, v___x_4143_);
lean_ctor_set(v___x_4147_, 2, v___x_4145_);
lean_ctor_set(v___x_4147_, 3, v___x_4146_);
v___x_4148_ = l_Lean_Syntax_node1(v___x_4137_, v___x_4142_, v___x_4147_);
v___x_4149_ = l_Lean_Syntax_node2(v___x_4137_, v___x_4139_, v___x_4141_, v___x_4148_);
v___x_4150_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__28));
v___x_4151_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4151_, 0, v___x_4137_);
lean_ctor_set(v___x_4151_, 1, v___x_4150_);
v___x_4152_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14));
v___x_4153_ = lean_obj_once(&l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30, &l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30_once, _init_l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__30);
v___x_4154_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__31));
v___x_4155_ = l_Lean_addMacroScope(v_quotContext_4134_, v___x_4154_, v_currMacroScope_4135_);
v___x_4156_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__36));
v___x_4157_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4137_);
lean_ctor_set(v___x_4157_, 1, v___x_4153_);
lean_ctor_set(v___x_4157_, 2, v___x_4155_);
lean_ctor_set(v___x_4157_, 3, v___x_4156_);
v___x_4158_ = l_Lean_Syntax_node1(v___x_4137_, v___x_4152_, v___x_4157_);
v___x_4159_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__37));
v___x_4160_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4160_, 0, v___x_4137_);
lean_ctor_set(v___x_4160_, 1, v___x_4159_);
v___x_4161_ = l_Lean_Syntax_node5(v___x_4137_, v___x_4138_, v___x_4149_, v_s_4108_, v___x_4151_, v___x_4158_, v___x_4160_);
v_msg_4112_ = v___x_4161_;
v_quotContext_4113_ = v_quotContext_4134_;
v_currMacroScope_4114_ = v_currMacroScope_4135_;
v_ref_4115_ = v_ref_4136_;
v___y_4116_ = v_a_4110_;
goto v___jp_4111_;
}
else
{
lean_object* v_quotContext_4162_; lean_object* v_currMacroScope_4163_; lean_object* v_ref_4164_; uint8_t v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; 
v_quotContext_4162_ = lean_ctor_get(v_a_4109_, 1);
v_currMacroScope_4163_ = lean_ctor_get(v_a_4109_, 2);
v_ref_4164_ = lean_ctor_get(v_a_4109_, 5);
v___x_4165_ = 0;
v___x_4166_ = l_Lean_SourceInfo_fromRef(v_ref_4164_, v___x_4165_);
v___x_4167_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__39));
v___x_4168_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__40));
lean_inc(v___x_4166_);
v___x_4169_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4169_, 0, v___x_4166_);
lean_ctor_set(v___x_4169_, 1, v___x_4168_);
v___x_4170_ = l_Lean_Syntax_node2(v___x_4166_, v___x_4167_, v___x_4169_, v_s_4108_);
lean_inc(v_currMacroScope_4163_);
lean_inc(v_quotContext_4162_);
v_msg_4112_ = v___x_4170_;
v_quotContext_4113_ = v_quotContext_4162_;
v_currMacroScope_4114_ = v_currMacroScope_4163_;
v_ref_4115_ = v_ref_4164_;
v___y_4116_ = v_a_4110_;
goto v___jp_4111_;
}
v___jp_4111_:
{
uint8_t v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; 
v___x_4117_ = 0;
v___x_4118_ = l_Lean_SourceInfo_fromRef(v_ref_4115_, v___x_4117_);
v___x_4119_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__3));
v___x_4120_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__5));
v___x_4121_ = lean_obj_once(&l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__1, &l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__1_once, _init_l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__1);
v___x_4122_ = ((lean_object*)(l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__3));
v___x_4123_ = l_Lean_addMacroScope(v_quotContext_4113_, v___x_4122_, v_currMacroScope_4114_);
v___x_4124_ = ((lean_object*)(l_Lean_Meta_Sym_expandReportDbgIssueMacro___closed__6));
lean_inc_n(v___x_4118_, 3);
v___x_4125_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4125_, 0, v___x_4118_);
lean_ctor_set(v___x_4125_, 1, v___x_4121_);
lean_ctor_set(v___x_4125_, 2, v___x_4123_);
lean_ctor_set(v___x_4125_, 3, v___x_4124_);
v___x_4126_ = ((lean_object*)(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_expandReportIssueMacro___closed__14));
v___x_4127_ = l_Lean_Syntax_node1(v___x_4118_, v___x_4126_, v_msg_4112_);
v___x_4128_ = l_Lean_Syntax_node2(v___x_4118_, v___x_4120_, v___x_4125_, v___x_4127_);
v___x_4129_ = l_Lean_Syntax_node1(v___x_4118_, v___x_4119_, v___x_4128_);
v___x_4130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4130_, 0, v___x_4129_);
lean_ctor_set(v___x_4130_, 1, v___y_4116_);
return v___x_4130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_expandReportDbgIssueMacro___boxed(lean_object* v_s_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_){
_start:
{
lean_object* v_res_4174_; 
v_res_4174_ = l_Lean_Meta_Sym_expandReportDbgIssueMacro(v_s_4171_, v_a_4172_, v_a_4173_);
lean_dec_ref(v_a_4172_);
return v_res_4174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportDbgIssue_x21______1(lean_object* v_x_4193_, lean_object* v_a_4194_, lean_object* v_a_4195_){
_start:
{
lean_object* v___x_4196_; uint8_t v___x_4197_; 
v___x_4196_ = ((lean_object*)(l_Lean_Meta_Sym_doElemReportDbgIssue_x21_____00__closed__1));
lean_inc(v_x_4193_);
v___x_4197_ = l_Lean_Syntax_isOfKind(v_x_4193_, v___x_4196_);
if (v___x_4197_ == 0)
{
lean_object* v___x_4198_; lean_object* v___x_4199_; 
lean_dec(v_x_4193_);
v___x_4198_ = lean_box(1);
v___x_4199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4199_, 0, v___x_4198_);
lean_ctor_set(v___x_4199_, 1, v_a_4195_);
return v___x_4199_;
}
else
{
lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v_a_4203_; lean_object* v_a_4204_; lean_object* v___x_4206_; uint8_t v_isShared_4207_; uint8_t v_isSharedCheck_4211_; 
v___x_4200_ = lean_unsigned_to_nat(1u);
v___x_4201_ = l_Lean_Syntax_getArg(v_x_4193_, v___x_4200_);
lean_dec(v_x_4193_);
v___x_4202_ = l_Lean_Meta_Sym_expandReportDbgIssueMacro(v___x_4201_, v_a_4194_, v_a_4195_);
v_a_4203_ = lean_ctor_get(v___x_4202_, 0);
v_a_4204_ = lean_ctor_get(v___x_4202_, 1);
v_isSharedCheck_4211_ = !lean_is_exclusive(v___x_4202_);
if (v_isSharedCheck_4211_ == 0)
{
v___x_4206_ = v___x_4202_;
v_isShared_4207_ = v_isSharedCheck_4211_;
goto v_resetjp_4205_;
}
else
{
lean_inc(v_a_4204_);
lean_inc(v_a_4203_);
lean_dec(v___x_4202_);
v___x_4206_ = lean_box(0);
v_isShared_4207_ = v_isSharedCheck_4211_;
goto v_resetjp_4205_;
}
v_resetjp_4205_:
{
lean_object* v___x_4209_; 
if (v_isShared_4207_ == 0)
{
v___x_4209_ = v___x_4206_;
goto v_reusejp_4208_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v_a_4203_);
lean_ctor_set(v_reuseFailAlloc_4210_, 1, v_a_4204_);
v___x_4209_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4208_;
}
v_reusejp_4208_:
{
return v___x_4209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportDbgIssue_x21______1___boxed(lean_object* v_x_4212_, lean_object* v_a_4213_, lean_object* v_a_4214_){
_start:
{
lean_object* v_res_4215_; 
v_res_4215_ = l_Lean_Meta_Sym___aux__Lean__Meta__Sym__SymM______macroRules__Lean__Meta__Sym__doElemReportDbgIssue_x21______1(v_x_4212_, v_a_4213_, v_a_4214_);
lean_dec_ref(v_a_4213_);
return v_res_4215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIssues___redArg(lean_object* v_a_4216_){
_start:
{
lean_object* v___x_4218_; lean_object* v_issues_4219_; uint8_t v_tag_4220_; 
v___x_4218_ = lean_st_ref_get(v_a_4216_);
v_issues_4219_ = lean_ctor_get(v___x_4218_, 10);
lean_inc(v_issues_4219_);
lean_dec(v___x_4218_);
v_tag_4220_ = 0;
struct lean_results_1 _res = {v_issues_4219_, v_tag_4220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIssues___redArg___boxed(lean_object* v_a_4221_, lean_object* v_a_4222_){
_start:
{
lean_object* v_res_4223_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIssues___redArg(v_a_4221_);
v_res_4223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4223_, 0, _res.v0);
}
lean_dec(v_a_4221_);
return v_res_4223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getIssues(lean_object* v_a_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_, lean_object* v_a_4228_, lean_object* v_a_4229_){
_start:
{
return l_Lean_Meta_Sym_getIssues___redArg(v_a_4225_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getIssues___boxed(lean_object* v_a_4233_, lean_object* v_a_4234_, lean_object* v_a_4235_, lean_object* v_a_4236_, lean_object* v_a_4237_, lean_object* v_a_4238_, lean_object* v_a_4239_){
_start:
{
lean_object* v_res_4240_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIssues(v_a_4233_, v_a_4234_, v_a_4235_, v_a_4236_, v_a_4237_, v_a_4238_);
v_res_4240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4240_, 0, _res.v0);
}
lean_dec(v_a_4238_);
lean_dec_ref(v_a_4237_);
lean_dec(v_a_4236_);
lean_dec_ref(v_a_4235_);
lean_dec(v_a_4234_);
lean_dec_ref(v_a_4233_);
return v_res_4240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0(lean_object* v_a_4241_, lean_object* v_issues_4242_, lean_object* v_a_x3f_4243_){
_start:
{
lean_object* v___x_4245_; lean_object* v_share_4246_; lean_object* v_maxFVar_4247_; lean_object* v_proofInstInfo_4248_; lean_object* v_proofInstInfoFVar_4249_; lean_object* v_letValue_4250_; lean_object* v_inferType_4251_; lean_object* v_getLevel_4252_; lean_object* v_congrInfo_4253_; lean_object* v_defEqI_4254_; lean_object* v_extensions_4255_; lean_object* v_issues_4256_; lean_object* v_canon_4257_; lean_object* v_instanceOverrides_4258_; uint8_t v_debug_4259_; lean_object* v___x_4261_; uint8_t v_isShared_4262_; uint8_t v_isSharedCheck_4270_; 
v___x_4245_ = lean_st_ref_take(v_a_4241_);
v_share_4246_ = lean_ctor_get(v___x_4245_, 0);
v_maxFVar_4247_ = lean_ctor_get(v___x_4245_, 1);
v_proofInstInfo_4248_ = lean_ctor_get(v___x_4245_, 2);
v_proofInstInfoFVar_4249_ = lean_ctor_get(v___x_4245_, 3);
v_letValue_4250_ = lean_ctor_get(v___x_4245_, 4);
v_inferType_4251_ = lean_ctor_get(v___x_4245_, 5);
v_getLevel_4252_ = lean_ctor_get(v___x_4245_, 6);
v_congrInfo_4253_ = lean_ctor_get(v___x_4245_, 7);
v_defEqI_4254_ = lean_ctor_get(v___x_4245_, 8);
v_extensions_4255_ = lean_ctor_get(v___x_4245_, 9);
v_issues_4256_ = lean_ctor_get(v___x_4245_, 10);
v_canon_4257_ = lean_ctor_get(v___x_4245_, 11);
v_instanceOverrides_4258_ = lean_ctor_get(v___x_4245_, 12);
v_debug_4259_ = lean_ctor_get_uint8(v___x_4245_, sizeof(void*)*13);
v_isSharedCheck_4270_ = !lean_is_exclusive(v___x_4245_);
if (v_isSharedCheck_4270_ == 0)
{
v___x_4261_ = v___x_4245_;
v_isShared_4262_ = v_isSharedCheck_4270_;
goto v_resetjp_4260_;
}
else
{
lean_inc(v_instanceOverrides_4258_);
lean_inc(v_canon_4257_);
lean_inc(v_issues_4256_);
lean_inc(v_extensions_4255_);
lean_inc(v_defEqI_4254_);
lean_inc(v_congrInfo_4253_);
lean_inc(v_getLevel_4252_);
lean_inc(v_inferType_4251_);
lean_inc(v_letValue_4250_);
lean_inc(v_proofInstInfoFVar_4249_);
lean_inc(v_proofInstInfo_4248_);
lean_inc(v_maxFVar_4247_);
lean_inc(v_share_4246_);
lean_dec(v___x_4245_);
v___x_4261_ = lean_box(0);
v_isShared_4262_ = v_isSharedCheck_4270_;
goto v_resetjp_4260_;
}
v_resetjp_4260_:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4266_; 
v___x_4263_ = lean_box(0);
v___x_4264_ = l_List_appendTR___redArg(v_issues_4256_, v_issues_4242_);
if (v_isShared_4262_ == 0)
{
lean_ctor_set(v___x_4261_, 10, v___x_4264_);
v___x_4266_ = v___x_4261_;
goto v_reusejp_4265_;
}
else
{
lean_object* v_reuseFailAlloc_4269_; 
v_reuseFailAlloc_4269_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_4269_, 0, v_share_4246_);
lean_ctor_set(v_reuseFailAlloc_4269_, 1, v_maxFVar_4247_);
lean_ctor_set(v_reuseFailAlloc_4269_, 2, v_proofInstInfo_4248_);
lean_ctor_set(v_reuseFailAlloc_4269_, 3, v_proofInstInfoFVar_4249_);
lean_ctor_set(v_reuseFailAlloc_4269_, 4, v_letValue_4250_);
lean_ctor_set(v_reuseFailAlloc_4269_, 5, v_inferType_4251_);
lean_ctor_set(v_reuseFailAlloc_4269_, 6, v_getLevel_4252_);
lean_ctor_set(v_reuseFailAlloc_4269_, 7, v_congrInfo_4253_);
lean_ctor_set(v_reuseFailAlloc_4269_, 8, v_defEqI_4254_);
lean_ctor_set(v_reuseFailAlloc_4269_, 9, v_extensions_4255_);
lean_ctor_set(v_reuseFailAlloc_4269_, 10, v___x_4264_);
lean_ctor_set(v_reuseFailAlloc_4269_, 11, v_canon_4257_);
lean_ctor_set(v_reuseFailAlloc_4269_, 12, v_instanceOverrides_4258_);
lean_ctor_set_uint8(v_reuseFailAlloc_4269_, sizeof(void*)*13, v_debug_4259_);
v___x_4266_ = v_reuseFailAlloc_4269_;
goto v_reusejp_4265_;
}
v_reusejp_4265_:
{
lean_object* v___x_4267_; uint8_t v_tag_4268_; 
v___x_4267_ = lean_st_ref_put(v_a_4241_, v___x_4266_);
v_tag_4268_ = 0;
struct lean_results_1 _res = {v___x_4263_, v_tag_4268_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0___boxed(lean_object* v_a_4271_, lean_object* v_issues_4272_, lean_object* v_a_x3f_4273_, lean_object* v___y_4274_){
_start:
{
lean_object* v_res_4275_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0(v_a_4271_, v_issues_4272_, v_a_x3f_4273_);
v_res_4275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4275_, 0, _res.v0);
}
lean_dec(v_a_x3f_4273_);
lean_dec(v_a_4271_);
return v_res_4275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withNewIssueContext___redArg(lean_object* v_x_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_, lean_object* v_a_4279_, lean_object* v_a_4280_, lean_object* v_a_4281_, lean_object* v_a_4282_){
_start:
{
lean_object* v___x_4284_; lean_object* v_issues_4285_; lean_object* v___x_4286_; lean_object* v_share_4287_; lean_object* v_maxFVar_4288_; lean_object* v_proofInstInfo_4289_; lean_object* v_proofInstInfoFVar_4290_; lean_object* v_letValue_4291_; lean_object* v_inferType_4292_; lean_object* v_getLevel_4293_; lean_object* v_congrInfo_4294_; lean_object* v_defEqI_4295_; lean_object* v_extensions_4296_; lean_object* v_canon_4297_; lean_object* v_instanceOverrides_4298_; uint8_t v_debug_4299_; lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4325_; 
v___x_4284_ = lean_st_ref_get(v_a_4278_);
v_issues_4285_ = lean_ctor_get(v___x_4284_, 10);
lean_inc(v_issues_4285_);
lean_dec(v___x_4284_);
v___x_4286_ = lean_st_ref_take(v_a_4278_);
v_share_4287_ = lean_ctor_get(v___x_4286_, 0);
v_maxFVar_4288_ = lean_ctor_get(v___x_4286_, 1);
v_proofInstInfo_4289_ = lean_ctor_get(v___x_4286_, 2);
v_proofInstInfoFVar_4290_ = lean_ctor_get(v___x_4286_, 3);
v_letValue_4291_ = lean_ctor_get(v___x_4286_, 4);
v_inferType_4292_ = lean_ctor_get(v___x_4286_, 5);
v_getLevel_4293_ = lean_ctor_get(v___x_4286_, 6);
v_congrInfo_4294_ = lean_ctor_get(v___x_4286_, 7);
v_defEqI_4295_ = lean_ctor_get(v___x_4286_, 8);
v_extensions_4296_ = lean_ctor_get(v___x_4286_, 9);
v_canon_4297_ = lean_ctor_get(v___x_4286_, 11);
v_instanceOverrides_4298_ = lean_ctor_get(v___x_4286_, 12);
v_debug_4299_ = lean_ctor_get_uint8(v___x_4286_, sizeof(void*)*13);
v_isSharedCheck_4325_ = !lean_is_exclusive(v___x_4286_);
if (v_isSharedCheck_4325_ == 0)
{
lean_object* v_unused_4326_; 
v_unused_4326_ = lean_ctor_get(v___x_4286_, 10);
lean_dec(v_unused_4326_);
v___x_4301_ = v___x_4286_;
v_isShared_4302_ = v_isSharedCheck_4325_;
goto v_resetjp_4300_;
}
else
{
lean_inc(v_instanceOverrides_4298_);
lean_inc(v_canon_4297_);
lean_inc(v_extensions_4296_);
lean_inc(v_defEqI_4295_);
lean_inc(v_congrInfo_4294_);
lean_inc(v_getLevel_4293_);
lean_inc(v_inferType_4292_);
lean_inc(v_letValue_4291_);
lean_inc(v_proofInstInfoFVar_4290_);
lean_inc(v_proofInstInfo_4289_);
lean_inc(v_maxFVar_4288_);
lean_inc(v_share_4287_);
lean_dec(v___x_4286_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4325_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v___x_4303_; lean_object* v___x_4305_; 
v___x_4303_ = lean_box(0);
if (v_isShared_4302_ == 0)
{
lean_ctor_set(v___x_4301_, 10, v___x_4303_);
v___x_4305_ = v___x_4301_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4324_; 
v_reuseFailAlloc_4324_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_4324_, 0, v_share_4287_);
lean_ctor_set(v_reuseFailAlloc_4324_, 1, v_maxFVar_4288_);
lean_ctor_set(v_reuseFailAlloc_4324_, 2, v_proofInstInfo_4289_);
lean_ctor_set(v_reuseFailAlloc_4324_, 3, v_proofInstInfoFVar_4290_);
lean_ctor_set(v_reuseFailAlloc_4324_, 4, v_letValue_4291_);
lean_ctor_set(v_reuseFailAlloc_4324_, 5, v_inferType_4292_);
lean_ctor_set(v_reuseFailAlloc_4324_, 6, v_getLevel_4293_);
lean_ctor_set(v_reuseFailAlloc_4324_, 7, v_congrInfo_4294_);
lean_ctor_set(v_reuseFailAlloc_4324_, 8, v_defEqI_4295_);
lean_ctor_set(v_reuseFailAlloc_4324_, 9, v_extensions_4296_);
lean_ctor_set(v_reuseFailAlloc_4324_, 10, v___x_4303_);
lean_ctor_set(v_reuseFailAlloc_4324_, 11, v_canon_4297_);
lean_ctor_set(v_reuseFailAlloc_4324_, 12, v_instanceOverrides_4298_);
lean_ctor_set_uint8(v_reuseFailAlloc_4324_, sizeof(void*)*13, v_debug_4299_);
v___x_4305_ = v_reuseFailAlloc_4324_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
lean_object* v___x_4306_; lean_object* v_r_4307_; 
v___x_4306_ = lean_st_ref_put(v_a_4278_, v___x_4305_);
lean_inc(v_a_4282_);
lean_inc_ref(v_a_4281_);
lean_inc(v_a_4280_);
lean_inc_ref(v_a_4279_);
lean_inc(v_a_4278_);
lean_inc_ref(v_a_4277_);
v_r_4307_ = lean_apply_7(v_x_4276_, v_a_4277_, v_a_4278_, v_a_4279_, v_a_4280_, v_a_4281_, v_a_4282_, lean_box(0));
if (lean_ptr_tag(v_r_4307_) == 0)
{
lean_object* v_a_4308_; lean_object* v___x_4310_; uint8_t v_isShared_4311_; uint8_t v_isSharedCheck_4318_; 
v_a_4308_ = lean_ctor_get(v_r_4307_, 0);
v_isSharedCheck_4318_ = !lean_is_exclusive(v_r_4307_);
if (v_isSharedCheck_4318_ == 0)
{
v___x_4310_ = v_r_4307_;
v_isShared_4311_ = v_isSharedCheck_4318_;
goto v_resetjp_4309_;
}
else
{
lean_inc(v_a_4308_);
lean_dec(v_r_4307_);
v___x_4310_ = lean_box(0);
v_isShared_4311_ = v_isSharedCheck_4318_;
goto v_resetjp_4309_;
}
v_resetjp_4309_:
{
lean_object* v___x_4313_; 
lean_inc(v_a_4308_);
if (v_isShared_4311_ == 0)
{
lean_ctor_set_tag(v___x_4310_, 1);
v___x_4313_ = v___x_4310_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4317_; 
v_reuseFailAlloc_4317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4317_, 0, v_a_4308_);
v___x_4313_ = v_reuseFailAlloc_4317_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
lean_object* v___y_4314_; uint8_t v___y_4315_; uint8_t v_tag_4316_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0(v_a_4278_, v_issues_4285_, v___x_4313_);
v___y_4314_ = _res.v0;
v___y_4315_ = _res.v1;
}
lean_dec_ref(v___x_4313_);
lean_dec(v___y_4314_);
v_tag_4316_ = 0;
struct lean_results_1 _res = {v_a_4308_, v_tag_4316_};
return _res;
}
}
}
else
{
lean_object* v_a_4319_; lean_object* v___x_4320_; lean_object* v___y_4321_; uint8_t v___y_4322_; uint8_t v_tag_4323_; 
v_a_4319_ = lean_ctor_get(v_r_4307_, 0);
lean_inc(v_a_4319_);
lean_dec_ref_known(v_r_4307_, 1);
v___x_4320_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withNewIssueContext___redArg___lam__0(v_a_4278_, v_issues_4285_, v___x_4320_);
v___y_4321_ = _res.v0;
v___y_4322_ = _res.v1;
}
lean_dec(v___y_4321_);
v_tag_4323_ = 1;
struct lean_results_1 _res = {v_a_4319_, v_tag_4323_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withNewIssueContext___redArg___boxed(lean_object* v_x_4327_, lean_object* v_a_4328_, lean_object* v_a_4329_, lean_object* v_a_4330_, lean_object* v_a_4331_, lean_object* v_a_4332_, lean_object* v_a_4333_, lean_object* v_a_4334_){
_start:
{
lean_object* v_res_4335_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withNewIssueContext___redArg(v_x_4327_, v_a_4328_, v_a_4329_, v_a_4330_, v_a_4331_, v_a_4332_, v_a_4333_);
v_res_4335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4335_, 0, _res.v0);
}
lean_dec(v_a_4333_);
lean_dec_ref(v_a_4332_);
lean_dec(v_a_4331_);
lean_dec_ref(v_a_4330_);
lean_dec(v_a_4329_);
lean_dec_ref(v_a_4328_);
return v_res_4335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withNewIssueContext(lean_object* v_00_u03b1_4336_, lean_object* v_x_4337_, lean_object* v_a_4338_, lean_object* v_a_4339_, lean_object* v_a_4340_, lean_object* v_a_4341_, lean_object* v_a_4342_, lean_object* v_a_4343_){
_start:
{
return l_Lean_Meta_Sym_withNewIssueContext___redArg(v_x_4337_, v_a_4338_, v_a_4339_, v_a_4340_, v_a_4341_, v_a_4342_, v_a_4343_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withNewIssueContext___boxed(lean_object* v_00_u03b1_4347_, lean_object* v_x_4348_, lean_object* v_a_4349_, lean_object* v_a_4350_, lean_object* v_a_4351_, lean_object* v_a_4352_, lean_object* v_a_4353_, lean_object* v_a_4354_, lean_object* v_a_4355_){
_start:
{
lean_object* v_res_4356_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withNewIssueContext(v_00_u03b1_4347_, v_x_4348_, v_a_4349_, v_a_4350_, v_a_4351_, v_a_4352_, v_a_4353_, v_a_4354_);
v_res_4356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4356_, 0, _res.v0);
}
lean_dec(v_a_4354_);
lean_dec_ref(v_a_4353_);
lean_dec(v_a_4352_);
lean_dec_ref(v_a_4351_);
lean_dec(v_a_4350_);
lean_dec_ref(v_a_4349_);
return v_res_4356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_4357_, lean_object* v_vals_4358_, lean_object* v_k_4359_, lean_object* v_miss_4360_, size_t v_i_4361_){
_start:
{
size_t v___x_4366_; uint8_t v___x_4367_; 
v___x_4366_ = lean_array_size(v_keys_4357_);
v___x_4367_ = lean_usize_dec_lt(v_i_4361_, v___x_4366_);
if (v___x_4367_ == 0)
{
lean_inc(v_miss_4360_);
return v_miss_4360_;
}
else
{
lean_object* v_fst_4368_; lean_object* v_snd_4369_; lean_object* v_key_4370_; lean_object* v_fst_4371_; lean_object* v_snd_4372_; size_t v___x_4373_; size_t v___x_4374_; uint8_t v___x_4375_; 
v_fst_4368_ = lean_ctor_get(v_k_4359_, 0);
v_snd_4369_ = lean_ctor_get(v_k_4359_, 1);
v_key_4370_ = lean_array_uget_borrowed(v_keys_4357_, v_i_4361_);
v_fst_4371_ = lean_ctor_get(v_key_4370_, 0);
v_snd_4372_ = lean_ctor_get(v_key_4370_, 1);
v___x_4373_ = lean_ptr_addr(v_fst_4368_);
v___x_4374_ = lean_ptr_addr(v_fst_4371_);
v___x_4375_ = lean_usize_dec_eq(v___x_4373_, v___x_4374_);
if (v___x_4375_ == 0)
{
goto v___jp_4362_;
}
else
{
size_t v___x_4376_; size_t v___x_4377_; uint8_t v___x_4378_; 
v___x_4376_ = lean_ptr_addr(v_snd_4369_);
v___x_4377_ = lean_ptr_addr(v_snd_4372_);
v___x_4378_ = lean_usize_dec_eq(v___x_4376_, v___x_4377_);
if (v___x_4378_ == 0)
{
goto v___jp_4362_;
}
else
{
lean_object* v___x_4379_; lean_object* v___x_4380_; 
v___x_4379_ = lean_array_uget_borrowed(v_vals_4358_, v_i_4361_);
lean_inc(v___x_4379_);
v___x_4380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4380_, 0, v___x_4379_);
return v___x_4380_;
}
}
}
v___jp_4362_:
{
size_t v___x_4363_; size_t v___x_4364_; 
v___x_4363_ = ((size_t)1ULL);
v___x_4364_ = lean_usize_add(v_i_4361_, v___x_4363_);
v_i_4361_ = v___x_4364_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_4381_, lean_object* v_vals_4382_, lean_object* v_k_4383_, lean_object* v_miss_4384_, lean_object* v_i_4385_){
_start:
{
size_t v_i_boxed_4386_; lean_object* v_res_4387_; 
v_i_boxed_4386_ = lean_unbox_usize(v_i_4385_);
lean_dec(v_i_4385_);
v_res_4387_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg(v_keys_4381_, v_vals_4382_, v_k_4383_, v_miss_4384_, v_i_boxed_4386_);
lean_dec(v_miss_4384_);
lean_dec_ref(v_k_4383_);
lean_dec_ref(v_vals_4382_);
lean_dec_ref(v_keys_4381_);
return v_res_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg(lean_object* v_x_4388_, size_t v_x_4389_, lean_object* v_x_4390_){
_start:
{
if (lean_ptr_tag(v_x_4388_) == 0)
{
lean_object* v_es_4391_; lean_object* v___x_4392_; size_t v___x_4393_; size_t v___x_4394_; lean_object* v_j_4395_; lean_object* v___x_4396_; 
v_es_4391_ = lean_ctor_get(v_x_4388_, 0);
v___x_4392_ = lean_box(2);
v___x_4393_ = ((size_t)31ULL);
v___x_4394_ = lean_usize_land(v_x_4389_, v___x_4393_);
v_j_4395_ = lean_usize_to_nat(v___x_4394_);
v___x_4396_ = lean_array_get_borrowed(v___x_4392_, v_es_4391_, v_j_4395_);
lean_dec(v_j_4395_);
switch(lean_obj_tag(v___x_4396_))
{
case 0:
{
lean_object* v_key_4397_; lean_object* v_val_4398_; lean_object* v_fst_4399_; lean_object* v_snd_4400_; lean_object* v_fst_4401_; lean_object* v_snd_4402_; size_t v___x_4403_; size_t v___x_4404_; uint8_t v___x_4405_; 
v_key_4397_ = lean_ctor_get(v___x_4396_, 0);
v_val_4398_ = lean_ctor_get(v___x_4396_, 1);
v_fst_4399_ = lean_ctor_get(v_x_4390_, 0);
v_snd_4400_ = lean_ctor_get(v_x_4390_, 1);
v_fst_4401_ = lean_ctor_get(v_key_4397_, 0);
v_snd_4402_ = lean_ctor_get(v_key_4397_, 1);
v___x_4403_ = lean_ptr_addr(v_fst_4399_);
v___x_4404_ = lean_ptr_addr(v_fst_4401_);
v___x_4405_ = lean_usize_dec_eq(v___x_4403_, v___x_4404_);
if (v___x_4405_ == 0)
{
lean_object* v___x_4406_; 
v___x_4406_ = lean_box(0);
return v___x_4406_;
}
else
{
size_t v___x_4407_; size_t v___x_4408_; uint8_t v___x_4409_; 
v___x_4407_ = lean_ptr_addr(v_snd_4400_);
v___x_4408_ = lean_ptr_addr(v_snd_4402_);
v___x_4409_ = lean_usize_dec_eq(v___x_4407_, v___x_4408_);
if (v___x_4409_ == 0)
{
lean_object* v___x_4410_; 
v___x_4410_ = lean_box(0);
return v___x_4410_;
}
else
{
lean_object* v___x_4411_; 
lean_inc(v_val_4398_);
v___x_4411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4411_, 0, v_val_4398_);
return v___x_4411_;
}
}
}
case 1:
{
lean_object* v_node_4412_; size_t v___x_4413_; size_t v___x_4414_; 
v_node_4412_ = lean_ctor_get(v___x_4396_, 0);
v___x_4413_ = ((size_t)5ULL);
v___x_4414_ = lean_usize_shift_right(v_x_4389_, v___x_4413_);
v_x_4388_ = v_node_4412_;
v_x_4389_ = v___x_4414_;
goto _start;
}
case 2:
{
lean_object* v___x_4416_; 
v___x_4416_ = lean_box(0);
return v___x_4416_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_4417_; lean_object* v_vs_4418_; lean_object* v___x_4419_; size_t v_i_4420_; lean_object* v___x_4421_; 
v_ks_4417_ = lean_ctor_get(v_x_4388_, 0);
v_vs_4418_ = lean_ctor_get(v_x_4388_, 1);
v___x_4419_ = lean_box(0);
v_i_4420_ = ((size_t)0ULL);
v___x_4421_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg(v_ks_4417_, v_vs_4418_, v_x_4390_, v___x_4419_, v_i_4420_);
return v___x_4421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg___boxed(lean_object* v_x_4422_, lean_object* v_x_4423_, lean_object* v_x_4424_){
_start:
{
size_t v_x_2650__boxed_4425_; lean_object* v_res_4426_; 
v_x_2650__boxed_4425_ = lean_unbox_usize(v_x_4423_);
lean_dec(v_x_4423_);
v_res_4426_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg(v_x_4422_, v_x_2650__boxed_4425_, v_x_4424_);
lean_dec_ref(v_x_4424_);
lean_dec_ref(v_x_4422_);
return v_res_4426_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg(lean_object* v_x_4427_, lean_object* v_x_4428_){
_start:
{
lean_object* v_fst_4429_; lean_object* v_snd_4430_; size_t v___x_4431_; size_t v___x_4432_; size_t v___x_4433_; uint64_t v___x_4434_; size_t v___x_4435_; size_t v___x_4436_; uint64_t v___x_4437_; uint64_t v___x_4438_; size_t v___x_4439_; lean_object* v___x_4440_; 
v_fst_4429_ = lean_ctor_get(v_x_4428_, 0);
v_snd_4430_ = lean_ctor_get(v_x_4428_, 1);
v___x_4431_ = lean_ptr_addr(v_fst_4429_);
v___x_4432_ = ((size_t)3ULL);
v___x_4433_ = lean_usize_shift_right(v___x_4431_, v___x_4432_);
v___x_4434_ = lean_usize_to_uint64(v___x_4433_);
v___x_4435_ = lean_ptr_addr(v_snd_4430_);
v___x_4436_ = lean_usize_shift_right(v___x_4435_, v___x_4432_);
v___x_4437_ = lean_usize_to_uint64(v___x_4436_);
v___x_4438_ = lean_uint64_mix_hash(v___x_4434_, v___x_4437_);
v___x_4439_ = lean_uint64_to_usize(v___x_4438_);
v___x_4440_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg(v_x_4427_, v___x_4439_, v_x_4428_);
return v___x_4440_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg___boxed(lean_object* v_x_4441_, lean_object* v_x_4442_){
_start:
{
lean_object* v_res_4443_; 
v_res_4443_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg(v_x_4441_, v_x_4442_);
lean_dec_ref(v_x_4442_);
lean_dec_ref(v_x_4441_);
return v_res_4443_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_4444_, lean_object* v_x_4445_, lean_object* v_x_4446_, lean_object* v_x_4447_){
_start:
{
lean_object* v_ks_4448_; lean_object* v_vs_4449_; lean_object* v___x_4451_; uint8_t v_isShared_4452_; uint8_t v_isSharedCheck_4485_; 
v_ks_4448_ = lean_ctor_get(v_x_4444_, 0);
v_vs_4449_ = lean_ctor_get(v_x_4444_, 1);
v_isSharedCheck_4485_ = !lean_is_exclusive(v_x_4444_);
if (v_isSharedCheck_4485_ == 0)
{
v___x_4451_ = v_x_4444_;
v_isShared_4452_ = v_isSharedCheck_4485_;
goto v_resetjp_4450_;
}
else
{
lean_inc(v_vs_4449_);
lean_inc(v_ks_4448_);
lean_dec(v_x_4444_);
v___x_4451_ = lean_box(0);
v_isShared_4452_ = v_isSharedCheck_4485_;
goto v_resetjp_4450_;
}
v_resetjp_4450_:
{
lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4460_ = lean_array_get_size(v_ks_4448_);
v___x_4461_ = lean_nat_dec_lt(v_x_4445_, v___x_4460_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; 
lean_del_object(v___x_4451_);
lean_dec(v_x_4445_);
v___x_4462_ = lean_array_push(v_ks_4448_, v_x_4446_);
v___x_4463_ = lean_array_push(v_vs_4449_, v_x_4447_);
v___x_4464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4464_, 0, v___x_4462_);
lean_ctor_set(v___x_4464_, 1, v___x_4463_);
return v___x_4464_;
}
else
{
lean_object* v_fst_4465_; lean_object* v_snd_4466_; lean_object* v_k_x27_4467_; lean_object* v_fst_4468_; lean_object* v_snd_4469_; lean_object* v___x_4471_; uint8_t v_isShared_4472_; uint8_t v_isSharedCheck_4484_; 
v_fst_4465_ = lean_ctor_get(v_x_4446_, 0);
v_snd_4466_ = lean_ctor_get(v_x_4446_, 1);
v_k_x27_4467_ = lean_array_fget(v_ks_4448_, v_x_4445_);
v_fst_4468_ = lean_ctor_get(v_k_x27_4467_, 0);
v_snd_4469_ = lean_ctor_get(v_k_x27_4467_, 1);
v_isSharedCheck_4484_ = !lean_is_exclusive(v_k_x27_4467_);
if (v_isSharedCheck_4484_ == 0)
{
v___x_4471_ = v_k_x27_4467_;
v_isShared_4472_ = v_isSharedCheck_4484_;
goto v_resetjp_4470_;
}
else
{
lean_inc(v_snd_4469_);
lean_inc(v_fst_4468_);
lean_dec(v_k_x27_4467_);
v___x_4471_ = lean_box(0);
v_isShared_4472_ = v_isSharedCheck_4484_;
goto v_resetjp_4470_;
}
v_resetjp_4470_:
{
size_t v___x_4473_; size_t v___x_4474_; uint8_t v___x_4475_; 
v___x_4473_ = lean_ptr_addr(v_fst_4465_);
v___x_4474_ = lean_ptr_addr(v_fst_4468_);
lean_dec(v_fst_4468_);
v___x_4475_ = lean_usize_dec_eq(v___x_4473_, v___x_4474_);
if (v___x_4475_ == 0)
{
lean_del_object(v___x_4471_);
lean_dec(v_snd_4469_);
goto v___jp_4453_;
}
else
{
size_t v___x_4476_; size_t v___x_4477_; uint8_t v___x_4478_; 
v___x_4476_ = lean_ptr_addr(v_snd_4466_);
v___x_4477_ = lean_ptr_addr(v_snd_4469_);
lean_dec(v_snd_4469_);
v___x_4478_ = lean_usize_dec_eq(v___x_4476_, v___x_4477_);
if (v___x_4478_ == 0)
{
lean_del_object(v___x_4471_);
goto v___jp_4453_;
}
else
{
lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4482_; 
lean_del_object(v___x_4451_);
v___x_4479_ = lean_array_fset(v_ks_4448_, v_x_4445_, v_x_4446_);
v___x_4480_ = lean_array_fset(v_vs_4449_, v_x_4445_, v_x_4447_);
lean_dec(v_x_4445_);
if (v_isShared_4472_ == 0)
{
lean_ctor_set_tag(v___x_4471_, 1);
lean_ctor_set(v___x_4471_, 1, v___x_4480_);
lean_ctor_set(v___x_4471_, 0, v___x_4479_);
v___x_4482_ = v___x_4471_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v___x_4479_);
lean_ctor_set(v_reuseFailAlloc_4483_, 1, v___x_4480_);
v___x_4482_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
return v___x_4482_;
}
}
}
}
}
v___jp_4453_:
{
lean_object* v___x_4455_; 
if (v_isShared_4452_ == 0)
{
v___x_4455_ = v___x_4451_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4459_; 
v_reuseFailAlloc_4459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4459_, 0, v_ks_4448_);
lean_ctor_set(v_reuseFailAlloc_4459_, 1, v_vs_4449_);
v___x_4455_ = v_reuseFailAlloc_4459_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
lean_object* v___x_4456_; lean_object* v___x_4457_; 
v___x_4456_ = lean_unsigned_to_nat(1u);
v___x_4457_ = lean_nat_add(v_x_4445_, v___x_4456_);
lean_dec(v_x_4445_);
v_x_4444_ = v___x_4455_;
v_x_4445_ = v___x_4457_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4___redArg(lean_object* v_n_4486_, lean_object* v_k_4487_, lean_object* v_v_4488_){
_start:
{
lean_object* v___x_4489_; lean_object* v___x_4490_; 
v___x_4489_ = lean_unsigned_to_nat(0u);
v___x_4490_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4_spec__5___redArg(v_n_4486_, v___x_4489_, v_k_4487_, v_v_4488_);
return v___x_4490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(lean_object* v_x_4491_, size_t v_x_4492_, size_t v_x_4493_, lean_object* v_x_4494_, lean_object* v_x_4495_){
_start:
{
if (lean_ptr_tag(v_x_4491_) == 0)
{
lean_object* v_es_4496_; size_t v___x_4497_; size_t v___x_4498_; lean_object* v_j_4499_; lean_object* v___x_4500_; uint8_t v___x_4501_; 
v_es_4496_ = lean_ctor_get(v_x_4491_, 0);
v___x_4497_ = ((size_t)31ULL);
v___x_4498_ = lean_usize_land(v_x_4492_, v___x_4497_);
v_j_4499_ = lean_usize_to_nat(v___x_4498_);
v___x_4500_ = lean_array_get_size(v_es_4496_);
v___x_4501_ = lean_nat_dec_lt(v_j_4499_, v___x_4500_);
if (v___x_4501_ == 0)
{
lean_dec(v_j_4499_);
lean_dec(v_x_4495_);
lean_dec_ref(v_x_4494_);
return v_x_4491_;
}
else
{
lean_object* v___x_4503_; uint8_t v_isShared_4504_; uint8_t v_isSharedCheck_4551_; 
lean_inc_ref(v_es_4496_);
v_isSharedCheck_4551_ = !lean_is_exclusive(v_x_4491_);
if (v_isSharedCheck_4551_ == 0)
{
lean_object* v_unused_4552_; 
v_unused_4552_ = lean_ctor_get(v_x_4491_, 0);
lean_dec(v_unused_4552_);
v___x_4503_ = v_x_4491_;
v_isShared_4504_ = v_isSharedCheck_4551_;
goto v_resetjp_4502_;
}
else
{
lean_dec(v_x_4491_);
v___x_4503_ = lean_box(0);
v_isShared_4504_ = v_isSharedCheck_4551_;
goto v_resetjp_4502_;
}
v_resetjp_4502_:
{
lean_object* v_xs_4505_; lean_object* v_v_4506_; lean_object* v___x_4507_; lean_object* v_xs_x27_4508_; lean_object* v___y_4510_; 
v_xs_4505_ = lean_ensure_exclusive_array(v_es_4496_);
v_v_4506_ = lean_array_fget_borrowed(v_xs_4505_, v_j_4499_);
v___x_4507_ = lean_box(0);
v_xs_x27_4508_ = lean_array_fset_exclusive_no_dec(v_xs_4505_, v_j_4499_, v___x_4507_);
switch(lean_obj_tag(v_v_4506_))
{
case 0:
{
lean_object* v_key_4515_; lean_object* v_val_4516_; lean_object* v___x_4518_; uint8_t v_isShared_4519_; uint8_t v_isSharedCheck_4536_; 
v_key_4515_ = lean_ctor_get(v_v_4506_, 0);
v_val_4516_ = lean_ctor_get(v_v_4506_, 1);
v_isSharedCheck_4536_ = !lean_is_exclusive(v_v_4506_);
if (v_isSharedCheck_4536_ == 0)
{
v___x_4518_ = v_v_4506_;
v_isShared_4519_ = v_isSharedCheck_4536_;
goto v_resetjp_4517_;
}
else
{
lean_inc(v_val_4516_);
lean_inc(v_key_4515_);
lean_dec(v_v_4506_);
v___x_4518_ = lean_box(0);
v_isShared_4519_ = v_isSharedCheck_4536_;
goto v_resetjp_4517_;
}
v_resetjp_4517_:
{
lean_object* v_fst_4523_; lean_object* v_snd_4524_; lean_object* v_fst_4525_; lean_object* v_snd_4526_; size_t v___x_4527_; size_t v___x_4528_; uint8_t v___x_4529_; 
v_fst_4523_ = lean_ctor_get(v_x_4494_, 0);
v_snd_4524_ = lean_ctor_get(v_x_4494_, 1);
v_fst_4525_ = lean_ctor_get(v_key_4515_, 0);
v_snd_4526_ = lean_ctor_get(v_key_4515_, 1);
v___x_4527_ = lean_ptr_addr(v_fst_4523_);
v___x_4528_ = lean_ptr_addr(v_fst_4525_);
v___x_4529_ = lean_usize_dec_eq(v___x_4527_, v___x_4528_);
if (v___x_4529_ == 0)
{
lean_del_object(v___x_4518_);
goto v___jp_4520_;
}
else
{
size_t v___x_4530_; size_t v___x_4531_; uint8_t v___x_4532_; 
v___x_4530_ = lean_ptr_addr(v_snd_4524_);
v___x_4531_ = lean_ptr_addr(v_snd_4526_);
v___x_4532_ = lean_usize_dec_eq(v___x_4530_, v___x_4531_);
if (v___x_4532_ == 0)
{
lean_del_object(v___x_4518_);
goto v___jp_4520_;
}
else
{
lean_object* v___x_4534_; 
lean_dec(v_val_4516_);
lean_dec(v_key_4515_);
if (v_isShared_4519_ == 0)
{
lean_ctor_set(v___x_4518_, 1, v_x_4495_);
lean_ctor_set(v___x_4518_, 0, v_x_4494_);
v___x_4534_ = v___x_4518_;
goto v_reusejp_4533_;
}
else
{
lean_object* v_reuseFailAlloc_4535_; 
v_reuseFailAlloc_4535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4535_, 0, v_x_4494_);
lean_ctor_set(v_reuseFailAlloc_4535_, 1, v_x_4495_);
v___x_4534_ = v_reuseFailAlloc_4535_;
goto v_reusejp_4533_;
}
v_reusejp_4533_:
{
v___y_4510_ = v___x_4534_;
goto v___jp_4509_;
}
}
}
v___jp_4520_:
{
lean_object* v___x_4521_; lean_object* v___x_4522_; 
v___x_4521_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_4515_, v_val_4516_, v_x_4494_, v_x_4495_);
v___x_4522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4522_, 0, v___x_4521_);
v___y_4510_ = v___x_4522_;
goto v___jp_4509_;
}
}
}
case 1:
{
lean_object* v_node_4537_; lean_object* v___x_4539_; uint8_t v_isShared_4540_; uint8_t v_isSharedCheck_4549_; 
v_node_4537_ = lean_ctor_get(v_v_4506_, 0);
v_isSharedCheck_4549_ = !lean_is_exclusive(v_v_4506_);
if (v_isSharedCheck_4549_ == 0)
{
v___x_4539_ = v_v_4506_;
v_isShared_4540_ = v_isSharedCheck_4549_;
goto v_resetjp_4538_;
}
else
{
lean_inc(v_node_4537_);
lean_dec(v_v_4506_);
v___x_4539_ = lean_box(0);
v_isShared_4540_ = v_isSharedCheck_4549_;
goto v_resetjp_4538_;
}
v_resetjp_4538_:
{
size_t v___x_4541_; size_t v___x_4542_; size_t v___x_4543_; size_t v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4547_; 
v___x_4541_ = ((size_t)5ULL);
v___x_4542_ = lean_usize_shift_right(v_x_4492_, v___x_4541_);
v___x_4543_ = ((size_t)1ULL);
v___x_4544_ = lean_usize_add(v_x_4493_, v___x_4543_);
v___x_4545_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(v_node_4537_, v___x_4542_, v___x_4544_, v_x_4494_, v_x_4495_);
if (v_isShared_4540_ == 0)
{
lean_ctor_set(v___x_4539_, 0, v___x_4545_);
v___x_4547_ = v___x_4539_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4548_; 
v_reuseFailAlloc_4548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4548_, 0, v___x_4545_);
v___x_4547_ = v_reuseFailAlloc_4548_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
v___y_4510_ = v___x_4547_;
goto v___jp_4509_;
}
}
}
case 2:
{
lean_object* v___x_4550_; 
v___x_4550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4550_, 0, v_x_4494_);
lean_ctor_set(v___x_4550_, 1, v_x_4495_);
v___y_4510_ = v___x_4550_;
goto v___jp_4509_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4509_:
{
lean_object* v___x_4511_; lean_object* v___x_4513_; 
v___x_4511_ = lean_array_fset(v_xs_x27_4508_, v_j_4499_, v___y_4510_);
lean_dec(v_j_4499_);
if (v_isShared_4504_ == 0)
{
lean_ctor_set(v___x_4503_, 0, v___x_4511_);
v___x_4513_ = v___x_4503_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v___x_4511_);
v___x_4513_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
return v___x_4513_;
}
}
}
}
}
else
{
lean_object* v_ks_4553_; lean_object* v_vs_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4572_; 
v_ks_4553_ = lean_ctor_get(v_x_4491_, 0);
v_vs_4554_ = lean_ctor_get(v_x_4491_, 1);
v_isSharedCheck_4572_ = !lean_is_exclusive(v_x_4491_);
if (v_isSharedCheck_4572_ == 0)
{
v___x_4556_ = v_x_4491_;
v_isShared_4557_ = v_isSharedCheck_4572_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_vs_4554_);
lean_inc(v_ks_4553_);
lean_dec(v_x_4491_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4572_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4559_; 
if (v_isShared_4557_ == 0)
{
v___x_4559_ = v___x_4556_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4571_; 
v_reuseFailAlloc_4571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4571_, 0, v_ks_4553_);
lean_ctor_set(v_reuseFailAlloc_4571_, 1, v_vs_4554_);
v___x_4559_ = v_reuseFailAlloc_4571_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
lean_object* v_newNode_4560_; size_t v___x_4561_; uint8_t v___x_4562_; 
v_newNode_4560_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4___redArg(v___x_4559_, v_x_4494_, v_x_4495_);
v___x_4561_ = ((size_t)7ULL);
v___x_4562_ = lean_usize_dec_le(v___x_4561_, v_x_4493_);
if (v___x_4562_ == 0)
{
lean_object* v___x_4563_; lean_object* v___x_4564_; uint8_t v___x_4565_; 
v___x_4563_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_4560_);
v___x_4564_ = lean_unsigned_to_nat(4u);
v___x_4565_ = lean_nat_dec_lt(v___x_4563_, v___x_4564_);
lean_dec(v___x_4563_);
if (v___x_4565_ == 0)
{
lean_object* v_ks_4566_; lean_object* v_vs_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; 
v_ks_4566_ = lean_ctor_get(v_newNode_4560_, 0);
lean_inc_ref(v_ks_4566_);
v_vs_4567_ = lean_ctor_get(v_newNode_4560_, 1);
lean_inc_ref(v_vs_4567_);
lean_dec_ref(v_newNode_4560_);
v___x_4568_ = lean_unsigned_to_nat(0u);
v___x_4569_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getLetValueS_x3f_spec__1_spec__2___redArg___closed__0);
v___x_4570_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg(v_x_4493_, v_ks_4566_, v_vs_4567_, v___x_4568_, v___x_4569_);
lean_dec_ref(v_vs_4567_);
lean_dec_ref(v_ks_4566_);
return v___x_4570_;
}
else
{
return v_newNode_4560_;
}
}
else
{
return v_newNode_4560_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg(size_t v_depth_4573_, lean_object* v_keys_4574_, lean_object* v_vals_4575_, lean_object* v_i_4576_, lean_object* v_entries_4577_){
_start:
{
lean_object* v___x_4578_; uint8_t v___x_4579_; 
v___x_4578_ = lean_array_get_size(v_keys_4574_);
v___x_4579_ = lean_nat_dec_lt(v_i_4576_, v___x_4578_);
if (v___x_4579_ == 0)
{
lean_dec(v_i_4576_);
return v_entries_4577_;
}
else
{
lean_object* v_k_4580_; lean_object* v_fst_4581_; lean_object* v_snd_4582_; lean_object* v_v_4583_; size_t v___x_4584_; size_t v___x_4585_; size_t v___x_4586_; uint64_t v___x_4587_; size_t v___x_4588_; size_t v___x_4589_; uint64_t v___x_4590_; uint64_t v___x_4591_; size_t v_h_4592_; size_t v___x_4593_; lean_object* v___x_4594_; size_t v___x_4595_; size_t v___x_4596_; size_t v___x_4597_; size_t v_h_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v_k_4580_ = lean_array_fget_borrowed(v_keys_4574_, v_i_4576_);
v_fst_4581_ = lean_ctor_get(v_k_4580_, 0);
v_snd_4582_ = lean_ctor_get(v_k_4580_, 1);
v_v_4583_ = lean_array_fget_borrowed(v_vals_4575_, v_i_4576_);
v___x_4584_ = lean_ptr_addr(v_fst_4581_);
v___x_4585_ = ((size_t)3ULL);
v___x_4586_ = lean_usize_shift_right(v___x_4584_, v___x_4585_);
v___x_4587_ = lean_usize_to_uint64(v___x_4586_);
v___x_4588_ = lean_ptr_addr(v_snd_4582_);
v___x_4589_ = lean_usize_shift_right(v___x_4588_, v___x_4585_);
v___x_4590_ = lean_usize_to_uint64(v___x_4589_);
v___x_4591_ = lean_uint64_mix_hash(v___x_4587_, v___x_4590_);
v_h_4592_ = lean_uint64_to_usize(v___x_4591_);
v___x_4593_ = ((size_t)5ULL);
v___x_4594_ = lean_unsigned_to_nat(1u);
v___x_4595_ = ((size_t)1ULL);
v___x_4596_ = lean_usize_sub(v_depth_4573_, v___x_4595_);
v___x_4597_ = lean_usize_mul(v___x_4593_, v___x_4596_);
v_h_4598_ = lean_usize_shift_right(v_h_4592_, v___x_4597_);
v___x_4599_ = lean_nat_add(v_i_4576_, v___x_4594_);
lean_dec(v_i_4576_);
lean_inc(v_v_4583_);
lean_inc(v_k_4580_);
v___x_4600_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(v_entries_4577_, v_h_4598_, v_depth_4573_, v_k_4580_, v_v_4583_);
v_i_4576_ = v___x_4599_;
v_entries_4577_ = v___x_4600_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_4602_, lean_object* v_keys_4603_, lean_object* v_vals_4604_, lean_object* v_i_4605_, lean_object* v_entries_4606_){
_start:
{
size_t v_depth_boxed_4607_; lean_object* v_res_4608_; 
v_depth_boxed_4607_ = lean_unbox_usize(v_depth_4602_);
lean_dec(v_depth_4602_);
v_res_4608_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg(v_depth_boxed_4607_, v_keys_4603_, v_vals_4604_, v_i_4605_, v_entries_4606_);
lean_dec_ref(v_vals_4604_);
lean_dec_ref(v_keys_4603_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg___boxed(lean_object* v_x_4609_, lean_object* v_x_4610_, lean_object* v_x_4611_, lean_object* v_x_4612_, lean_object* v_x_4613_){
_start:
{
size_t v_x_2855__boxed_4614_; size_t v_x_2856__boxed_4615_; lean_object* v_res_4616_; 
v_x_2855__boxed_4614_ = lean_unbox_usize(v_x_4610_);
lean_dec(v_x_4610_);
v_x_2856__boxed_4615_ = lean_unbox_usize(v_x_4611_);
lean_dec(v_x_4611_);
v_res_4616_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(v_x_4609_, v_x_2855__boxed_4614_, v_x_2856__boxed_4615_, v_x_4612_, v_x_4613_);
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1___redArg(lean_object* v_x_4617_, lean_object* v_x_4618_, lean_object* v_x_4619_){
_start:
{
lean_object* v_fst_4620_; lean_object* v_snd_4621_; size_t v___x_4622_; size_t v___x_4623_; size_t v___x_4624_; uint64_t v___x_4625_; size_t v___x_4626_; size_t v___x_4627_; uint64_t v___x_4628_; uint64_t v___x_4629_; size_t v___x_4630_; size_t v___x_4631_; lean_object* v___x_4632_; 
v_fst_4620_ = lean_ctor_get(v_x_4618_, 0);
v_snd_4621_ = lean_ctor_get(v_x_4618_, 1);
v___x_4622_ = lean_ptr_addr(v_fst_4620_);
v___x_4623_ = ((size_t)3ULL);
v___x_4624_ = lean_usize_shift_right(v___x_4622_, v___x_4623_);
v___x_4625_ = lean_usize_to_uint64(v___x_4624_);
v___x_4626_ = lean_ptr_addr(v_snd_4621_);
v___x_4627_ = lean_usize_shift_right(v___x_4626_, v___x_4623_);
v___x_4628_ = lean_usize_to_uint64(v___x_4627_);
v___x_4629_ = lean_uint64_mix_hash(v___x_4625_, v___x_4628_);
v___x_4630_ = lean_uint64_to_usize(v___x_4629_);
v___x_4631_ = ((size_t)1ULL);
v___x_4632_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(v_x_4617_, v___x_4630_, v___x_4631_, v_x_4618_, v_x_4619_);
return v___x_4632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDefEqI___redArg(lean_object* v_s_4633_, lean_object* v_t_4634_, lean_object* v_a_4635_, lean_object* v_a_4636_, lean_object* v_a_4637_, lean_object* v_a_4638_, lean_object* v_a_4639_){
_start:
{
lean_object* v_key_4641_; lean_object* v___x_4642_; lean_object* v_defEqI_4643_; lean_object* v___x_4644_; 
lean_inc_ref(v_t_4634_);
lean_inc_ref(v_s_4633_);
v_key_4641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_4641_, 0, v_s_4633_);
lean_ctor_set(v_key_4641_, 1, v_t_4634_);
v___x_4642_ = lean_st_ref_get(v_a_4635_);
v_defEqI_4643_ = lean_ctor_get(v___x_4642_, 8);
lean_inc_ref(v_defEqI_4643_);
lean_dec(v___x_4642_);
v___x_4644_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg(v_defEqI_4643_, v_key_4641_);
lean_dec_ref(v_defEqI_4643_);
if (lean_obj_tag(v___x_4644_) == 1)
{
lean_object* v_val_4645_; uint8_t v_tag_4646_; 
lean_dec_ref_known(v_key_4641_, 2);
lean_dec_ref(v_t_4634_);
lean_dec_ref(v_s_4633_);
v_val_4645_ = lean_ctor_get(v___x_4644_, 0);
lean_inc(v_val_4645_);
lean_dec_ref_known(v___x_4644_, 1);
v_tag_4646_ = 0;
struct lean_results_1 _res = {v_val_4645_, v_tag_4646_};
return _res;
}
else
{
lean_object* v___y_4647_; uint8_t v___y_4648_; 
lean_dec(v___x_4644_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqI(v_s_4633_, v_t_4634_, v_a_4636_, v_a_4637_, v_a_4638_, v_a_4639_);
v___y_4647_ = _res.v0;
v___y_4648_ = _res.v1;
}
if (v___y_4648_ == 0)
{
lean_object* v___x_4649_; lean_object* v_share_4650_; lean_object* v_maxFVar_4651_; lean_object* v_proofInstInfo_4652_; lean_object* v_proofInstInfoFVar_4653_; lean_object* v_letValue_4654_; lean_object* v_inferType_4655_; lean_object* v_getLevel_4656_; lean_object* v_congrInfo_4657_; lean_object* v_defEqI_4658_; lean_object* v_extensions_4659_; lean_object* v_issues_4660_; lean_object* v_canon_4661_; lean_object* v_instanceOverrides_4662_; uint8_t v_debug_4663_; lean_object* v___x_4665_; uint8_t v_isShared_4666_; uint8_t v_isSharedCheck_4673_; 
v___x_4649_ = lean_st_ref_take(v_a_4635_);
v_share_4650_ = lean_ctor_get(v___x_4649_, 0);
v_maxFVar_4651_ = lean_ctor_get(v___x_4649_, 1);
v_proofInstInfo_4652_ = lean_ctor_get(v___x_4649_, 2);
v_proofInstInfoFVar_4653_ = lean_ctor_get(v___x_4649_, 3);
v_letValue_4654_ = lean_ctor_get(v___x_4649_, 4);
v_inferType_4655_ = lean_ctor_get(v___x_4649_, 5);
v_getLevel_4656_ = lean_ctor_get(v___x_4649_, 6);
v_congrInfo_4657_ = lean_ctor_get(v___x_4649_, 7);
v_defEqI_4658_ = lean_ctor_get(v___x_4649_, 8);
v_extensions_4659_ = lean_ctor_get(v___x_4649_, 9);
v_issues_4660_ = lean_ctor_get(v___x_4649_, 10);
v_canon_4661_ = lean_ctor_get(v___x_4649_, 11);
v_instanceOverrides_4662_ = lean_ctor_get(v___x_4649_, 12);
v_debug_4663_ = lean_ctor_get_uint8(v___x_4649_, sizeof(void*)*13);
v_isSharedCheck_4673_ = !lean_is_exclusive(v___x_4649_);
if (v_isSharedCheck_4673_ == 0)
{
v___x_4665_ = v___x_4649_;
v_isShared_4666_ = v_isSharedCheck_4673_;
goto v_resetjp_4664_;
}
else
{
lean_inc(v_instanceOverrides_4662_);
lean_inc(v_canon_4661_);
lean_inc(v_issues_4660_);
lean_inc(v_extensions_4659_);
lean_inc(v_defEqI_4658_);
lean_inc(v_congrInfo_4657_);
lean_inc(v_getLevel_4656_);
lean_inc(v_inferType_4655_);
lean_inc(v_letValue_4654_);
lean_inc(v_proofInstInfoFVar_4653_);
lean_inc(v_proofInstInfo_4652_);
lean_inc(v_maxFVar_4651_);
lean_inc(v_share_4650_);
lean_dec(v___x_4649_);
v___x_4665_ = lean_box(0);
v_isShared_4666_ = v_isSharedCheck_4673_;
goto v_resetjp_4664_;
}
v_resetjp_4664_:
{
lean_object* v___x_4667_; lean_object* v___x_4669_; 
lean_inc(v___y_4647_);
v___x_4667_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1___redArg(v_defEqI_4658_, v_key_4641_, v___y_4647_);
if (v_isShared_4666_ == 0)
{
lean_ctor_set(v___x_4665_, 8, v___x_4667_);
v___x_4669_ = v___x_4665_;
goto v_reusejp_4668_;
}
else
{
lean_object* v_reuseFailAlloc_4672_; 
v_reuseFailAlloc_4672_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_4672_, 0, v_share_4650_);
lean_ctor_set(v_reuseFailAlloc_4672_, 1, v_maxFVar_4651_);
lean_ctor_set(v_reuseFailAlloc_4672_, 2, v_proofInstInfo_4652_);
lean_ctor_set(v_reuseFailAlloc_4672_, 3, v_proofInstInfoFVar_4653_);
lean_ctor_set(v_reuseFailAlloc_4672_, 4, v_letValue_4654_);
lean_ctor_set(v_reuseFailAlloc_4672_, 5, v_inferType_4655_);
lean_ctor_set(v_reuseFailAlloc_4672_, 6, v_getLevel_4656_);
lean_ctor_set(v_reuseFailAlloc_4672_, 7, v_congrInfo_4657_);
lean_ctor_set(v_reuseFailAlloc_4672_, 8, v___x_4667_);
lean_ctor_set(v_reuseFailAlloc_4672_, 9, v_extensions_4659_);
lean_ctor_set(v_reuseFailAlloc_4672_, 10, v_issues_4660_);
lean_ctor_set(v_reuseFailAlloc_4672_, 11, v_canon_4661_);
lean_ctor_set(v_reuseFailAlloc_4672_, 12, v_instanceOverrides_4662_);
lean_ctor_set_uint8(v_reuseFailAlloc_4672_, sizeof(void*)*13, v_debug_4663_);
v___x_4669_ = v_reuseFailAlloc_4672_;
goto v_reusejp_4668_;
}
v_reusejp_4668_:
{
lean_object* v___x_4670_; uint8_t v_tag_4671_; 
v___x_4670_ = lean_st_ref_put(v_a_4635_, v___x_4669_);
v_tag_4671_ = 0;
struct lean_results_1 _res = {v___y_4647_, v_tag_4671_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_key_4641_, 2);
struct lean_results_1 _res = {v___y_4647_, v___y_4648_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDefEqI___redArg___boxed(lean_object* v_s_4674_, lean_object* v_t_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_, lean_object* v_a_4678_, lean_object* v_a_4679_, lean_object* v_a_4680_, lean_object* v_a_4681_){
_start:
{
lean_object* v_res_4682_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqI___redArg(v_s_4674_, v_t_4675_, v_a_4676_, v_a_4677_, v_a_4678_, v_a_4679_, v_a_4680_);
v_res_4682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4682_, 0, _res.v0);
}
lean_dec(v_a_4680_);
lean_dec_ref(v_a_4679_);
lean_dec(v_a_4678_);
lean_dec_ref(v_a_4677_);
lean_dec(v_a_4676_);
return v_res_4682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isDefEqI(lean_object* v_s_4683_, lean_object* v_t_4684_, lean_object* v_a_4685_, lean_object* v_a_4686_, lean_object* v_a_4687_, lean_object* v_a_4688_, lean_object* v_a_4689_, lean_object* v_a_4690_){
_start:
{
return l_Lean_Meta_Sym_isDefEqI___redArg(v_s_4683_, v_t_4684_, v_a_4686_, v_a_4687_, v_a_4688_, v_a_4689_, v_a_4690_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isDefEqI___boxed(lean_object* v_s_4694_, lean_object* v_t_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_, lean_object* v_a_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_){
_start:
{
lean_object* v_res_4703_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqI(v_s_4694_, v_t_4695_, v_a_4696_, v_a_4697_, v_a_4698_, v_a_4699_, v_a_4700_, v_a_4701_);
v_res_4703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4703_, 0, _res.v0);
}
lean_dec(v_a_4701_);
lean_dec_ref(v_a_4700_);
lean_dec(v_a_4699_);
lean_dec_ref(v_a_4698_);
lean_dec(v_a_4697_);
lean_dec_ref(v_a_4696_);
return v_res_4703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0(lean_object* v_00_u03b2_4704_, lean_object* v_x_4705_, lean_object* v_x_4706_){
_start:
{
lean_object* v___x_4707_; 
v___x_4707_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___redArg(v_x_4705_, v_x_4706_);
return v___x_4707_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0___boxed(lean_object* v_00_u03b2_4708_, lean_object* v_x_4709_, lean_object* v_x_4710_){
_start:
{
lean_object* v_res_4711_; 
v_res_4711_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0(v_00_u03b2_4708_, v_x_4709_, v_x_4710_);
lean_dec_ref(v_x_4710_);
lean_dec_ref(v_x_4709_);
return v_res_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1(lean_object* v_00_u03b2_4712_, lean_object* v_x_4713_, lean_object* v_x_4714_, lean_object* v_x_4715_){
_start:
{
lean_object* v___x_4716_; 
v___x_4716_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1___redArg(v_x_4713_, v_x_4714_, v_x_4715_);
return v___x_4716_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0(lean_object* v_00_u03b2_4717_, lean_object* v_x_4718_, size_t v_x_4719_, lean_object* v_x_4720_){
_start:
{
lean_object* v___x_4721_; 
v___x_4721_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___redArg(v_x_4718_, v_x_4719_, v_x_4720_);
return v___x_4721_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4722_, lean_object* v_x_4723_, lean_object* v_x_4724_, lean_object* v_x_4725_){
_start:
{
size_t v_x_3135__boxed_4726_; lean_object* v_res_4727_; 
v_x_3135__boxed_4726_ = lean_unbox_usize(v_x_4724_);
lean_dec(v_x_4724_);
v_res_4727_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0(v_00_u03b2_4722_, v_x_4723_, v_x_3135__boxed_4726_, v_x_4725_);
lean_dec_ref(v_x_4725_);
lean_dec_ref(v_x_4723_);
return v_res_4727_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2(lean_object* v_00_u03b2_4728_, lean_object* v_x_4729_, size_t v_x_4730_, size_t v_x_4731_, lean_object* v_x_4732_, lean_object* v_x_4733_){
_start:
{
lean_object* v___x_4734_; 
v___x_4734_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___redArg(v_x_4729_, v_x_4730_, v_x_4731_, v_x_4732_, v_x_4733_);
return v___x_4734_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4735_, lean_object* v_x_4736_, lean_object* v_x_4737_, lean_object* v_x_4738_, lean_object* v_x_4739_, lean_object* v_x_4740_){
_start:
{
size_t v_x_3146__boxed_4741_; size_t v_x_3147__boxed_4742_; lean_object* v_res_4743_; 
v_x_3146__boxed_4741_ = lean_unbox_usize(v_x_4737_);
lean_dec(v_x_4737_);
v_x_3147__boxed_4742_ = lean_unbox_usize(v_x_4738_);
lean_dec(v_x_4738_);
v_res_4743_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2(v_00_u03b2_4735_, v_x_4736_, v_x_3146__boxed_4741_, v_x_3147__boxed_4742_, v_x_4739_, v_x_4740_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_4744_, lean_object* v_keys_4745_, lean_object* v_vals_4746_, lean_object* v_heq_4747_, lean_object* v_k_4748_, lean_object* v_miss_4749_, size_t v_i_4750_){
_start:
{
lean_object* v___x_4751_; 
v___x_4751_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___redArg(v_keys_4745_, v_vals_4746_, v_k_4748_, v_miss_4749_, v_i_4750_);
return v___x_4751_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_4752_, lean_object* v_keys_4753_, lean_object* v_vals_4754_, lean_object* v_heq_4755_, lean_object* v_k_4756_, lean_object* v_miss_4757_, lean_object* v_i_4758_){
_start:
{
size_t v_i_boxed_4759_; lean_object* v_res_4760_; 
v_i_boxed_4759_ = lean_unbox_usize(v_i_4758_);
lean_dec(v_i_4758_);
v_res_4760_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_isDefEqI_spec__0_spec__0_spec__1(v_00_u03b2_4752_, v_keys_4753_, v_vals_4754_, v_heq_4755_, v_k_4756_, v_miss_4757_, v_i_boxed_4759_);
lean_dec(v_miss_4757_);
lean_dec_ref(v_k_4756_);
lean_dec_ref(v_vals_4754_);
lean_dec_ref(v_keys_4753_);
return v_res_4760_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_4761_, lean_object* v_n_4762_, lean_object* v_k_4763_, lean_object* v_v_4764_){
_start:
{
lean_object* v___x_4765_; 
v___x_4765_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4___redArg(v_n_4762_, v_k_4763_, v_v_4764_);
return v___x_4765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_4766_, size_t v_depth_4767_, lean_object* v_keys_4768_, lean_object* v_vals_4769_, lean_object* v_heq_4770_, lean_object* v_i_4771_, lean_object* v_entries_4772_){
_start:
{
lean_object* v___x_4773_; 
v___x_4773_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___redArg(v_depth_4767_, v_keys_4768_, v_vals_4769_, v_i_4771_, v_entries_4772_);
return v___x_4773_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_4774_, lean_object* v_depth_4775_, lean_object* v_keys_4776_, lean_object* v_vals_4777_, lean_object* v_heq_4778_, lean_object* v_i_4779_, lean_object* v_entries_4780_){
_start:
{
size_t v_depth_boxed_4781_; lean_object* v_res_4782_; 
v_depth_boxed_4781_ = lean_unbox_usize(v_depth_4775_);
lean_dec(v_depth_4775_);
v_res_4782_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__5(v_00_u03b2_4774_, v_depth_boxed_4781_, v_keys_4776_, v_vals_4777_, v_heq_4778_, v_i_4779_, v_entries_4780_);
lean_dec_ref(v_vals_4777_);
lean_dec_ref(v_keys_4776_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_4783_, lean_object* v_x_4784_, lean_object* v_x_4785_, lean_object* v_x_4786_, lean_object* v_x_4787_){
_start:
{
lean_object* v___x_4788_; 
v___x_4788_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_isDefEqI_spec__1_spec__2_spec__4_spec__5___redArg(v_x_4784_, v_x_4785_, v_x_4786_, v_x_4787_);
return v___x_4788_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__0(void){
_start:
{
lean_object* v___x_4789_; lean_object* v___f_4790_; 
v___x_4789_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_4790_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4790_, 0, v___x_4789_);
return v___f_4790_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__1(void){
_start:
{
lean_object* v___x_4791_; lean_object* v___f_4792_; 
v___x_4791_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_4792_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_4792_, 0, v___x_4791_);
return v___f_4792_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2(void){
_start:
{
lean_object* v___f_4793_; lean_object* v___f_4794_; lean_object* v___x_4795_; 
v___f_4793_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__1, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__1_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__1);
v___f_4794_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__0, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__0_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__0);
v___x_4795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4795_, 0, v___f_4794_);
lean_ctor_set(v___x_4795_, 1, v___f_4793_);
return v___x_4795_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__3(void){
_start:
{
lean_object* v___x_4796_; lean_object* v___f_4797_; 
v___x_4796_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2);
v___f_4797_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4797_, 0, v___x_4796_);
return v___f_4797_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__4(void){
_start:
{
lean_object* v___x_4798_; lean_object* v___f_4799_; 
v___x_4798_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__2);
v___f_4799_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_4799_, 0, v___x_4798_);
return v___f_4799_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5(void){
_start:
{
lean_object* v___f_4800_; lean_object* v___f_4801_; lean_object* v___x_4802_; 
v___f_4800_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__4, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__4_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__4);
v___f_4801_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__3, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__3_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__3);
v___x_4802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4802_, 0, v___f_4801_);
lean_ctor_set(v___x_4802_, 1, v___f_4800_);
return v___x_4802_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__6(void){
_start:
{
lean_object* v___x_4803_; lean_object* v___f_4804_; 
v___x_4803_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5);
v___f_4804_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4804_, 0, v___x_4803_);
return v___f_4804_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__7(void){
_start:
{
lean_object* v___x_4805_; lean_object* v___f_4806_; 
v___x_4805_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__5);
v___f_4806_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_4806_, 0, v___x_4805_);
return v___f_4806_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8(void){
_start:
{
lean_object* v___f_4807_; lean_object* v___f_4808_; lean_object* v___x_4809_; 
v___f_4807_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__7, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__7_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__7);
v___f_4808_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__6, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__6_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__6);
v___x_4809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4809_, 0, v___f_4808_);
lean_ctor_set(v___x_4809_, 1, v___f_4807_);
return v___x_4809_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__9(void){
_start:
{
lean_object* v___x_4810_; lean_object* v___f_4811_; 
v___x_4810_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8);
v___f_4811_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4811_, 0, v___x_4810_);
return v___f_4811_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__10(void){
_start:
{
lean_object* v___x_4812_; lean_object* v___f_4813_; 
v___x_4812_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__8);
v___f_4813_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_4813_, 0, v___x_4812_);
return v___f_4813_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__11(void){
_start:
{
lean_object* v___f_4814_; lean_object* v___f_4815_; lean_object* v___x_4816_; 
v___f_4814_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__10, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__10_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__10);
v___f_4815_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__9, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__9_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__9);
v___x_4816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4816_, 0, v___f_4815_);
lean_ctor_set(v___x_4816_, 1, v___f_4814_);
return v___x_4816_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__16(void){
_start:
{
lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; 
v___x_4821_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_4822_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__15));
v___x_4823_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__14));
v___x_4824_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_4823_, v___x_4822_, v___x_4821_);
return v___x_4824_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__17(void){
_start:
{
lean_object* v___x_4825_; lean_object* v___f_4826_; lean_object* v___f_4827_; lean_object* v___x_4828_; 
v___x_4825_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__16, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__16_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__16);
v___f_4826_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__13));
v___f_4827_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__12));
v___x_4828_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_4827_, v___f_4826_, v___x_4825_);
return v___x_4828_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__18(void){
_start:
{
lean_object* v___x_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; lean_object* v___x_4832_; 
v___x_4829_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__17, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__17_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__17);
v___x_4830_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__15));
v___x_4831_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__14));
v___x_4832_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_4831_, v___x_4830_, v___x_4829_);
return v___x_4832_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__19(void){
_start:
{
lean_object* v___x_4833_; lean_object* v___f_4834_; lean_object* v___f_4835_; lean_object* v___x_4836_; 
v___x_4833_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__18, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__18_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__18);
v___f_4834_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__13));
v___f_4835_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__12));
v___x_4836_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_4835_, v___f_4834_, v___x_4833_);
return v___x_4836_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__20(void){
_start:
{
lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___f_4839_; 
v___x_4837_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__15));
v___x_4838_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_4839_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4839_, 0, v___x_4838_);
lean_closure_set(v___f_4839_, 1, v___x_4837_);
return v___f_4839_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__21(void){
_start:
{
lean_object* v___f_4840_; lean_object* v___f_4841_; lean_object* v___f_4842_; 
v___f_4840_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__13));
v___f_4841_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__20, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__20_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__20);
v___f_4842_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4842_, 0, v___f_4841_);
lean_closure_set(v___f_4842_, 1, v___f_4840_);
return v___f_4842_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__23(void){
_start:
{
lean_object* v___x_4844_; lean_object* v___x_4845_; 
v___x_4844_ = ((lean_object*)(l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__22));
v___x_4845_ = l_Lean_stringToMessageData(v___x_4844_);
return v___x_4845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg(){
_start:
{
lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v_toApplicative_4849_; lean_object* v___x_4851_; uint8_t v_isShared_4852_; uint8_t v_isSharedCheck_4916_; 
v___x_4847_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0, &l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__0);
v___x_4848_ = l_StateRefT_x27_instMonad___redArg(v___x_4847_);
v_toApplicative_4849_ = lean_ctor_get(v___x_4848_, 0);
v_isSharedCheck_4916_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4916_ == 0)
{
lean_object* v_unused_4917_; 
v_unused_4917_ = lean_ctor_get(v___x_4848_, 1);
lean_dec(v_unused_4917_);
v___x_4851_ = v___x_4848_;
v_isShared_4852_ = v_isSharedCheck_4916_;
goto v_resetjp_4850_;
}
else
{
lean_inc(v_toApplicative_4849_);
lean_dec(v___x_4848_);
v___x_4851_ = lean_box(0);
v_isShared_4852_ = v_isSharedCheck_4916_;
goto v_resetjp_4850_;
}
v_resetjp_4850_:
{
lean_object* v_toFunctor_4853_; lean_object* v_toSeq_4854_; lean_object* v_toSeqLeft_4855_; lean_object* v_toSeqRight_4856_; lean_object* v___x_4858_; uint8_t v_isShared_4859_; uint8_t v_isSharedCheck_4914_; 
v_toFunctor_4853_ = lean_ctor_get(v_toApplicative_4849_, 0);
v_toSeq_4854_ = lean_ctor_get(v_toApplicative_4849_, 2);
v_toSeqLeft_4855_ = lean_ctor_get(v_toApplicative_4849_, 3);
v_toSeqRight_4856_ = lean_ctor_get(v_toApplicative_4849_, 4);
v_isSharedCheck_4914_ = !lean_is_exclusive(v_toApplicative_4849_);
if (v_isSharedCheck_4914_ == 0)
{
lean_object* v_unused_4915_; 
v_unused_4915_ = lean_ctor_get(v_toApplicative_4849_, 1);
lean_dec(v_unused_4915_);
v___x_4858_ = v_toApplicative_4849_;
v_isShared_4859_ = v_isSharedCheck_4914_;
goto v_resetjp_4857_;
}
else
{
lean_inc(v_toSeqRight_4856_);
lean_inc(v_toSeqLeft_4855_);
lean_inc(v_toSeq_4854_);
lean_inc(v_toFunctor_4853_);
lean_dec(v_toApplicative_4849_);
v___x_4858_ = lean_box(0);
v_isShared_4859_ = v_isSharedCheck_4914_;
goto v_resetjp_4857_;
}
v_resetjp_4857_:
{
lean_object* v___f_4860_; lean_object* v___f_4861_; lean_object* v___f_4862_; lean_object* v___f_4863_; lean_object* v___x_4864_; lean_object* v___f_4865_; lean_object* v___f_4866_; lean_object* v___f_4867_; lean_object* v___x_4869_; 
v___f_4860_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__1));
v___f_4861_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__2));
lean_inc_ref(v_toFunctor_4853_);
v___f_4862_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4862_, 0, v_toFunctor_4853_);
v___f_4863_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4863_, 0, v_toFunctor_4853_);
v___x_4864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4864_, 0, v___f_4862_);
lean_ctor_set(v___x_4864_, 1, v___f_4863_);
v___f_4865_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4865_, 0, v_toSeqRight_4856_);
v___f_4866_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4866_, 0, v_toSeqLeft_4855_);
v___f_4867_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4867_, 0, v_toSeq_4854_);
if (v_isShared_4859_ == 0)
{
lean_ctor_set(v___x_4858_, 4, v___f_4865_);
lean_ctor_set(v___x_4858_, 3, v___f_4866_);
lean_ctor_set(v___x_4858_, 2, v___f_4867_);
lean_ctor_set(v___x_4858_, 1, v___f_4860_);
lean_ctor_set(v___x_4858_, 0, v___x_4864_);
v___x_4869_ = v___x_4858_;
goto v_reusejp_4868_;
}
else
{
lean_object* v_reuseFailAlloc_4913_; 
v_reuseFailAlloc_4913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4913_, 0, v___x_4864_);
lean_ctor_set(v_reuseFailAlloc_4913_, 1, v___f_4860_);
lean_ctor_set(v_reuseFailAlloc_4913_, 2, v___f_4867_);
lean_ctor_set(v_reuseFailAlloc_4913_, 3, v___f_4866_);
lean_ctor_set(v_reuseFailAlloc_4913_, 4, v___f_4865_);
v___x_4869_ = v_reuseFailAlloc_4913_;
goto v_reusejp_4868_;
}
v_reusejp_4868_:
{
lean_object* v___x_4871_; 
if (v_isShared_4852_ == 0)
{
lean_ctor_set(v___x_4851_, 1, v___f_4861_);
lean_ctor_set(v___x_4851_, 0, v___x_4869_);
v___x_4871_ = v___x_4851_;
goto v_reusejp_4870_;
}
else
{
lean_object* v_reuseFailAlloc_4912_; 
v_reuseFailAlloc_4912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4912_, 0, v___x_4869_);
lean_ctor_set(v_reuseFailAlloc_4912_, 1, v___f_4861_);
v___x_4871_ = v_reuseFailAlloc_4912_;
goto v_reusejp_4870_;
}
v_reusejp_4870_:
{
lean_object* v___x_4872_; lean_object* v_toApplicative_4873_; lean_object* v___x_4875_; uint8_t v_isShared_4876_; uint8_t v_isSharedCheck_4910_; 
v___x_4872_ = l_StateRefT_x27_instMonad___redArg(v___x_4871_);
v_toApplicative_4873_ = lean_ctor_get(v___x_4872_, 0);
v_isSharedCheck_4910_ = !lean_is_exclusive(v___x_4872_);
if (v_isSharedCheck_4910_ == 0)
{
lean_object* v_unused_4911_; 
v_unused_4911_ = lean_ctor_get(v___x_4872_, 1);
lean_dec(v_unused_4911_);
v___x_4875_ = v___x_4872_;
v_isShared_4876_ = v_isSharedCheck_4910_;
goto v_resetjp_4874_;
}
else
{
lean_inc(v_toApplicative_4873_);
lean_dec(v___x_4872_);
v___x_4875_ = lean_box(0);
v_isShared_4876_ = v_isSharedCheck_4910_;
goto v_resetjp_4874_;
}
v_resetjp_4874_:
{
lean_object* v_toFunctor_4877_; lean_object* v_toSeq_4878_; lean_object* v_toSeqLeft_4879_; lean_object* v_toSeqRight_4880_; lean_object* v___x_4882_; uint8_t v_isShared_4883_; uint8_t v_isSharedCheck_4908_; 
v_toFunctor_4877_ = lean_ctor_get(v_toApplicative_4873_, 0);
v_toSeq_4878_ = lean_ctor_get(v_toApplicative_4873_, 2);
v_toSeqLeft_4879_ = lean_ctor_get(v_toApplicative_4873_, 3);
v_toSeqRight_4880_ = lean_ctor_get(v_toApplicative_4873_, 4);
v_isSharedCheck_4908_ = !lean_is_exclusive(v_toApplicative_4873_);
if (v_isSharedCheck_4908_ == 0)
{
lean_object* v_unused_4909_; 
v_unused_4909_ = lean_ctor_get(v_toApplicative_4873_, 1);
lean_dec(v_unused_4909_);
v___x_4882_ = v_toApplicative_4873_;
v_isShared_4883_ = v_isSharedCheck_4908_;
goto v_resetjp_4881_;
}
else
{
lean_inc(v_toSeqRight_4880_);
lean_inc(v_toSeqLeft_4879_);
lean_inc(v_toSeq_4878_);
lean_inc(v_toFunctor_4877_);
lean_dec(v_toApplicative_4873_);
v___x_4882_ = lean_box(0);
v_isShared_4883_ = v_isSharedCheck_4908_;
goto v_resetjp_4881_;
}
v_resetjp_4881_:
{
lean_object* v___f_4884_; lean_object* v___f_4885_; lean_object* v___f_4886_; lean_object* v___f_4887_; lean_object* v___x_4888_; lean_object* v___f_4889_; lean_object* v___f_4890_; lean_object* v___f_4891_; lean_object* v___x_4893_; 
v___f_4884_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__3));
v___f_4885_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_shareCommonWithoutChecks_spec__1___closed__4));
lean_inc_ref(v_toFunctor_4877_);
v___f_4886_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4886_, 0, v_toFunctor_4877_);
v___f_4887_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4887_, 0, v_toFunctor_4877_);
v___x_4888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4888_, 0, v___f_4886_);
lean_ctor_set(v___x_4888_, 1, v___f_4887_);
v___f_4889_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4889_, 0, v_toSeqRight_4880_);
v___f_4890_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4890_, 0, v_toSeqLeft_4879_);
v___f_4891_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4891_, 0, v_toSeq_4878_);
if (v_isShared_4883_ == 0)
{
lean_ctor_set(v___x_4882_, 4, v___f_4889_);
lean_ctor_set(v___x_4882_, 3, v___f_4890_);
lean_ctor_set(v___x_4882_, 2, v___f_4891_);
lean_ctor_set(v___x_4882_, 1, v___f_4884_);
lean_ctor_set(v___x_4882_, 0, v___x_4888_);
v___x_4893_ = v___x_4882_;
goto v_reusejp_4892_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v___x_4888_);
lean_ctor_set(v_reuseFailAlloc_4907_, 1, v___f_4884_);
lean_ctor_set(v_reuseFailAlloc_4907_, 2, v___f_4891_);
lean_ctor_set(v_reuseFailAlloc_4907_, 3, v___f_4890_);
lean_ctor_set(v_reuseFailAlloc_4907_, 4, v___f_4889_);
v___x_4893_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4892_;
}
v_reusejp_4892_:
{
lean_object* v___x_4895_; 
if (v_isShared_4876_ == 0)
{
lean_ctor_set(v___x_4875_, 1, v___f_4885_);
lean_ctor_set(v___x_4875_, 0, v___x_4893_);
v___x_4895_ = v___x_4875_;
goto v_reusejp_4894_;
}
else
{
lean_object* v_reuseFailAlloc_4906_; 
v_reuseFailAlloc_4906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4906_, 0, v___x_4893_);
lean_ctor_set(v_reuseFailAlloc_4906_, 1, v___f_4885_);
v___x_4895_ = v_reuseFailAlloc_4906_;
goto v_reusejp_4894_;
}
v_reusejp_4894_:
{
lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v_toMonadRef_4900_; lean_object* v___f_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___x_4905_; 
v___x_4896_ = l_StateRefT_x27_instMonad___redArg(v___x_4895_);
v___x_4897_ = l_ReaderT_instMonad___redArg(v___x_4896_);
v___x_4898_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__11, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__11_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__11);
v___x_4899_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__19, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__19_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__19);
v_toMonadRef_4900_ = lean_ctor_get(v___x_4899_, 0);
v___f_4901_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__21, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__21_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__21);
lean_inc_ref(v___x_4897_);
v___x_4902_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_4901_, v___x_4897_);
lean_inc_ref(v_toMonadRef_4900_);
v___x_4903_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4903_, 0, v___x_4898_);
lean_ctor_set(v___x_4903_, 1, v_toMonadRef_4900_);
lean_ctor_set(v___x_4903_, 2, v___x_4902_);
v___x_4904_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__23, &l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__23_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___redArg___closed__23);
v___x_4905_ = l_Lean_throwError___redArg(v___x_4897_, v___x_4903_, v___x_4904_);
return v___x_4905_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg___boxed(lean_object* v___dummy_4918_){
_start:
{
lean_object* v_res_4919_; 
v_res_4919_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v_res_4919_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instInhabitedSymM___closed__0(void){
_start:
{
lean_object* v___x_4920_; 
v___x_4920_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_4920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instInhabitedSymM(lean_object* v_00_u03b1_4921_){
_start:
{
lean_object* v___x_4922_; 
v___x_4922_ = lean_obj_once(&l_Lean_Meta_Sym_instInhabitedSymM___closed__0, &l_Lean_Meta_Sym_instInhabitedSymM___closed__0_once, _init_l_Lean_Meta_Sym_instInhabitedSymM___closed__0);
return v___x_4922_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg(lean_object* v_ext_4923_, lean_object* v_extensions_4924_){
_start:
{
lean_object* v_id_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; uint8_t v_tag_4929_; 
v_id_4926_ = lean_ctor_get(v_ext_4923_, 0);
v___x_4927_ = l_Lean_Meta_Sym_instInhabitedSymExtensionState;
v___x_4928_ = lean_array_get_borrowed(v___x_4927_, v_extensions_4924_, v_id_4926_);
v_tag_4929_ = 0;
lean_inc(v___x_4928_);
struct lean_results_1 _res = {v___x_4928_, v_tag_4929_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg___boxed(lean_object* v_ext_4930_, lean_object* v_extensions_4931_, lean_object* v_a_4932_){
_start:
{
lean_object* v_res_4933_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg(v_ext_4930_, v_extensions_4931_);
v_res_4933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4933_, 0, _res.v0);
}
lean_dec_ref(v_extensions_4931_);
lean_dec_ref(v_ext_4930_);
return v_res_4933_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl(lean_object* v_00_u03c3_4934_, lean_object* v_ext_4935_, lean_object* v_extensions_4936_){
_start:
{
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg(v_ext_4935_, v_extensions_4936_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___boxed(lean_object* v_00_u03c3_4940_, lean_object* v_ext_4941_, lean_object* v_extensions_4942_, lean_object* v_a_4943_){
_start:
{
lean_object* v_res_4944_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl(v_00_u03c3_4940_, v_ext_4941_, v_extensions_4942_);
v_res_4944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4944_, 0, _res.v0);
}
lean_dec_ref(v_extensions_4942_);
lean_dec_ref(v_ext_4941_);
return v_res_4944_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymExtension_getState___redArg(lean_object* v_ext_4945_, lean_object* v_a_4946_, lean_object* v_a_4947_){
_start:
{
lean_object* v___x_4949_; lean_object* v_extensions_4950_; lean_object* v_ref_4951_; lean_object* v___y_4952_; uint8_t v___y_4953_; 
v___x_4949_ = lean_st_ref_get(v_a_4946_);
v_extensions_4950_ = lean_ctor_get(v___x_4949_, 9);
lean_inc_ref(v_extensions_4950_);
lean_dec(v___x_4949_);
v_ref_4951_ = lean_ctor_get(v_a_4947_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_getStateCoreImpl___redArg(v_ext_4945_, v_extensions_4950_);
v___y_4952_ = _res.v0;
v___y_4953_ = _res.v1;
}
lean_dec_ref(v_extensions_4950_);
if (v___y_4953_ == 0)
{
uint8_t v_tag_4954_; 
v_tag_4954_ = 0;
struct lean_results_1 _res = {v___y_4952_, v_tag_4954_};
return _res;
}
else
{
lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; uint8_t v_tag_4959_; 
v___x_4955_ = lean_io_error_to_string(v___y_4952_);
v___x_4956_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4956_, 0, v___x_4955_);
v___x_4957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4957_, 0, v___x_4956_);
lean_inc(v_ref_4951_);
v___x_4958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4958_, 0, v_ref_4951_);
lean_ctor_set(v___x_4958_, 1, v___x_4957_);
v_tag_4959_ = 1;
struct lean_results_1 _res = {v___x_4958_, v_tag_4959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymExtension_getState___redArg___boxed(lean_object* v_ext_4960_, lean_object* v_a_4961_, lean_object* v_a_4962_, lean_object* v_a_4963_){
_start:
{
lean_object* v_res_4964_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymExtension_getState___redArg(v_ext_4960_, v_a_4961_, v_a_4962_);
v_res_4964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4964_, 0, _res.v0);
}
lean_dec_ref(v_a_4962_);
lean_dec(v_a_4961_);
lean_dec_ref(v_ext_4960_);
return v_res_4964_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_SymExtension_getState(lean_object* v_00_u03c3_4965_, lean_object* v_ext_4966_, lean_object* v_a_4967_, lean_object* v_a_4968_, lean_object* v_a_4969_, lean_object* v_a_4970_, lean_object* v_a_4971_, lean_object* v_a_4972_){
_start:
{
return l_Lean_Meta_Sym_SymExtension_getState___redArg(v_ext_4966_, v_a_4968_, v_a_4971_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_SymExtension_getState___boxed(lean_object* v_00_u03c3_4976_, lean_object* v_ext_4977_, lean_object* v_a_4978_, lean_object* v_a_4979_, lean_object* v_a_4980_, lean_object* v_a_4981_, lean_object* v_a_4982_, lean_object* v_a_4983_, lean_object* v_a_4984_){
_start:
{
lean_object* v_res_4985_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymExtension_getState(v_00_u03c3_4976_, v_ext_4977_, v_a_4978_, v_a_4979_, v_a_4980_, v_a_4981_, v_a_4982_, v_a_4983_);
v_res_4985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4985_, 0, _res.v0);
}
lean_dec(v_a_4983_);
lean_dec_ref(v_a_4982_);
lean_dec(v_a_4981_);
lean_dec_ref(v_a_4980_);
lean_dec(v_a_4979_);
lean_dec_ref(v_a_4978_);
lean_dec_ref(v_ext_4977_);
return v_res_4985_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object* v_ext_4986_, lean_object* v_f_4987_, lean_object* v_a_4988_){
_start:
{
lean_object* v___x_4990_; lean_object* v_share_4991_; lean_object* v_maxFVar_4992_; lean_object* v_proofInstInfo_4993_; lean_object* v_proofInstInfoFVar_4994_; lean_object* v_letValue_4995_; lean_object* v_inferType_4996_; lean_object* v_getLevel_4997_; lean_object* v_congrInfo_4998_; lean_object* v_defEqI_4999_; lean_object* v_extensions_5000_; lean_object* v_issues_5001_; lean_object* v_canon_5002_; lean_object* v_instanceOverrides_5003_; uint8_t v_debug_5004_; lean_object* v___x_5006_; uint8_t v_isShared_5007_; uint8_t v_isSharedCheck_5024_; 
v___x_4990_ = lean_st_ref_take(v_a_4988_);
v_share_4991_ = lean_ctor_get(v___x_4990_, 0);
v_maxFVar_4992_ = lean_ctor_get(v___x_4990_, 1);
v_proofInstInfo_4993_ = lean_ctor_get(v___x_4990_, 2);
v_proofInstInfoFVar_4994_ = lean_ctor_get(v___x_4990_, 3);
v_letValue_4995_ = lean_ctor_get(v___x_4990_, 4);
v_inferType_4996_ = lean_ctor_get(v___x_4990_, 5);
v_getLevel_4997_ = lean_ctor_get(v___x_4990_, 6);
v_congrInfo_4998_ = lean_ctor_get(v___x_4990_, 7);
v_defEqI_4999_ = lean_ctor_get(v___x_4990_, 8);
v_extensions_5000_ = lean_ctor_get(v___x_4990_, 9);
v_issues_5001_ = lean_ctor_get(v___x_4990_, 10);
v_canon_5002_ = lean_ctor_get(v___x_4990_, 11);
v_instanceOverrides_5003_ = lean_ctor_get(v___x_4990_, 12);
v_debug_5004_ = lean_ctor_get_uint8(v___x_4990_, sizeof(void*)*13);
v_isSharedCheck_5024_ = !lean_is_exclusive(v___x_4990_);
if (v_isSharedCheck_5024_ == 0)
{
v___x_5006_ = v___x_4990_;
v_isShared_5007_ = v_isSharedCheck_5024_;
goto v_resetjp_5005_;
}
else
{
lean_inc(v_instanceOverrides_5003_);
lean_inc(v_canon_5002_);
lean_inc(v_issues_5001_);
lean_inc(v_extensions_5000_);
lean_inc(v_defEqI_4999_);
lean_inc(v_congrInfo_4998_);
lean_inc(v_getLevel_4997_);
lean_inc(v_inferType_4996_);
lean_inc(v_letValue_4995_);
lean_inc(v_proofInstInfoFVar_4994_);
lean_inc(v_proofInstInfo_4993_);
lean_inc(v_maxFVar_4992_);
lean_inc(v_share_4991_);
lean_dec(v___x_4990_);
v___x_5006_ = lean_box(0);
v_isShared_5007_ = v_isSharedCheck_5024_;
goto v_resetjp_5005_;
}
v_resetjp_5005_:
{
lean_object* v_id_5008_; lean_object* v___x_5009_; lean_object* v___y_5011_; lean_object* v___x_5017_; uint8_t v___x_5018_; 
v_id_5008_ = lean_ctor_get(v_ext_4986_, 0);
v___x_5009_ = lean_box(0);
v___x_5017_ = lean_array_get_size(v_extensions_5000_);
v___x_5018_ = lean_nat_dec_lt(v_id_5008_, v___x_5017_);
if (v___x_5018_ == 0)
{
lean_dec(v_f_4987_);
v___y_5011_ = v_extensions_5000_;
goto v___jp_5010_;
}
else
{
lean_object* v_xs_5019_; lean_object* v_v_5020_; lean_object* v_xs_x27_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; 
v_xs_5019_ = lean_ensure_exclusive_array(v_extensions_5000_);
v_v_5020_ = lean_array_fget_borrowed(v_xs_5019_, v_id_5008_);
v_xs_x27_5021_ = lean_array_fset_exclusive_no_dec(v_xs_5019_, v_id_5008_, v___x_5009_);
v___x_5022_ = lean_apply_1(v_f_4987_, v_v_5020_);
v___x_5023_ = lean_array_fset(v_xs_x27_5021_, v_id_5008_, v___x_5022_);
v___y_5011_ = v___x_5023_;
goto v___jp_5010_;
}
v___jp_5010_:
{
lean_object* v___x_5013_; 
if (v_isShared_5007_ == 0)
{
lean_ctor_set(v___x_5006_, 9, v___y_5011_);
v___x_5013_ = v___x_5006_;
goto v_reusejp_5012_;
}
else
{
lean_object* v_reuseFailAlloc_5016_; 
v_reuseFailAlloc_5016_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_5016_, 0, v_share_4991_);
lean_ctor_set(v_reuseFailAlloc_5016_, 1, v_maxFVar_4992_);
lean_ctor_set(v_reuseFailAlloc_5016_, 2, v_proofInstInfo_4993_);
lean_ctor_set(v_reuseFailAlloc_5016_, 3, v_proofInstInfoFVar_4994_);
lean_ctor_set(v_reuseFailAlloc_5016_, 4, v_letValue_4995_);
lean_ctor_set(v_reuseFailAlloc_5016_, 5, v_inferType_4996_);
lean_ctor_set(v_reuseFailAlloc_5016_, 6, v_getLevel_4997_);
lean_ctor_set(v_reuseFailAlloc_5016_, 7, v_congrInfo_4998_);
lean_ctor_set(v_reuseFailAlloc_5016_, 8, v_defEqI_4999_);
lean_ctor_set(v_reuseFailAlloc_5016_, 9, v___y_5011_);
lean_ctor_set(v_reuseFailAlloc_5016_, 10, v_issues_5001_);
lean_ctor_set(v_reuseFailAlloc_5016_, 11, v_canon_5002_);
lean_ctor_set(v_reuseFailAlloc_5016_, 12, v_instanceOverrides_5003_);
lean_ctor_set_uint8(v_reuseFailAlloc_5016_, sizeof(void*)*13, v_debug_5004_);
v___x_5013_ = v_reuseFailAlloc_5016_;
goto v_reusejp_5012_;
}
v_reusejp_5012_:
{
lean_object* v___x_5014_; uint8_t v_tag_5015_; 
v___x_5014_ = lean_st_ref_put(v_a_4988_, v___x_5013_);
v_tag_5015_ = 0;
struct lean_results_1 _res = {v___x_5009_, v_tag_5015_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg___boxed(lean_object* v_ext_5025_, lean_object* v_f_5026_, lean_object* v_a_5027_, lean_object* v_a_5028_){
_start:
{
lean_object* v_res_5029_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v_ext_5025_, v_f_5026_, v_a_5027_);
v_res_5029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5029_, 0, _res.v0);
}
lean_dec(v_a_5027_);
lean_dec_ref(v_ext_5025_);
return v_res_5029_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl(lean_object* v_00_u03c3_5030_, lean_object* v_ext_5031_, lean_object* v_f_5032_, lean_object* v_a_5033_, lean_object* v_a_5034_, lean_object* v_a_5035_, lean_object* v_a_5036_, lean_object* v_a_5037_, lean_object* v_a_5038_){
_start:
{
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v_ext_5031_, v_f_5032_, v_a_5034_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___boxed(lean_object* v_00_u03c3_5042_, lean_object* v_ext_5043_, lean_object* v_f_5044_, lean_object* v_a_5045_, lean_object* v_a_5046_, lean_object* v_a_5047_, lean_object* v_a_5048_, lean_object* v_a_5049_, lean_object* v_a_5050_, lean_object* v_a_5051_){
_start:
{
lean_object* v_res_5052_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl(v_00_u03c3_5042_, v_ext_5043_, v_f_5044_, v_a_5045_, v_a_5046_, v_a_5047_, v_a_5048_, v_a_5049_, v_a_5050_);
v_res_5052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5052_, 0, _res.v0);
}
lean_dec(v_a_5050_);
lean_dec_ref(v_a_5049_);
lean_dec(v_a_5048_);
lean_dec_ref(v_a_5047_);
lean_dec(v_a_5046_);
lean_dec_ref(v_a_5045_);
lean_dec_ref(v_ext_5043_);
return v_res_5052_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareCommon(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CongrTheorems(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_AlphaShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CongrTheorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_3481378630____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Sym_sym_debug = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Sym_sym_debug);
lean_dec_ref(res);
res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_2410647589____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Sym_instInhabitedSymExtensionState = _init_l_Lean_Meta_Sym_instInhabitedSymExtensionState();
lean_mark_persistent(l_Lean_Meta_Sym_instInhabitedSymExtensionState);
res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_initFn_00___x40_Lean_Meta_Sym_SymM_1317853661____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_SymM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_AlphaShareCommon(uint8_t builtin);
lean_object* initialize_Lean_Meta_CongrTheorems(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_AlphaShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CongrTheorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_SymM(builtin);
}
#ifdef __cplusplus
}
#endif
