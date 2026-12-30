// Lean compiler output
// Module: Lean.Compiler.LCNF.ExplicitBoxing
// Imports: public import Lean.Compiler.LCNF.CompilerM public import Lean.Compiler.LCNF.PassManager import Lean.Compiler.LCNF.ElimDead import Lean.Compiler.LCNF.PhaseExt import Lean.Compiler.LCNF.AuxDeclCache import Lean.Runtime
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_closureMaxArgs;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isVoid(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Nat_isPossibleRef(lean_object*);
lean_object* l_Lean_Compiler_LCNF_CtorInfo_type(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_cacheAuxDecl___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isScalar(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LitValue_impureTypeScalarNumLit(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updatePapImp___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_ResultLayout_types(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadVars(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateFVarImp___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "boxed"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "res"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 61, 90, 23, 143, 26, 140, 228)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__3_value),LEAN_SCALAR_PTR_LITERAL(201, 206, 29, 183, 206, 15, 98, 41)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_addBoxedVersions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addBoxedVersions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "_boxed_const"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(112, 157, 119, 166, 190, 88, 106, 4)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__1_value;
static const lean_array_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetImp"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Compiler.LCNF.ExplicitBoxing"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 106, .m_capacity = 106, .m_length = 105, .m_data = "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.Code.explicitBoxing.tryCorrectLetDeclType"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tagged"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__3_value),LEAN_SCALAR_PTR_LITERAL(167, 57, 252, 162, 142, 133, 51, 193)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "obj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__6_value),LEAN_SCALAR_PTR_LITERAL(240, 235, 44, 74, 242, 121, 239, 90)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__9_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__9_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__10_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.Code.explicitBoxing.visitLet"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.Code.explicitBoxing"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_explicitBoxing___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "explicitBoxing"};
static const lean_object* l_Lean_Compiler_LCNF_explicitBoxing___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_explicitBoxing___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 162, 141, 185, 247, 139, 72, 40)}};
static const lean_object* l_Lean_Compiler_LCNF_explicitBoxing___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_explicitBoxing___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_explicitBoxing___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_explicitBoxing___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__1_value),((lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__2_value),LEAN_SCALAR_PTR_LITERAL(2, 2, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_explicitBoxing___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_explicitBoxing = (const lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_explicitBoxing___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 96, 99, 100, 223, 46, 216, 101)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ExplicitBoxing"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(41, 42, 222, 16, 111, 249, 179, 156)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(108, 8, 207, 169, 143, 212, 226, 30)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(109, 143, 6, 108, 3, 197, 95, 68)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(11, 136, 18, 33, 69, 107, 44, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(182, 225, 110, 155, 173, 102, 72, 215)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(27, 17, 232, 84, 94, 206, 128, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 177, 146, 111, 253, 172, 137, 144)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(71, 38, 219, 234, 30, 215, 82, 129)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(217, 205, 136, 29, 104, 99, 34, 251)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(124, 89, 48, 194, 67, 193, 228, 59)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(184, 138, 155, 10, 111, 76, 192, 98)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)(((size_t)(654907530) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(45, 112, 151, 245, 157, 42, 188, 100)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(78, 83, 245, 87, 79, 251, 66, 10)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(34, 243, 209, 85, 135, 207, 4, 169)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(187, 126, 28, 226, 12, 101, 145, 238)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion_spec__0(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_4_ == 0)
{
lean_object* v___x_5_; lean_object* v_type_6_; uint8_t v_borrow_7_; uint8_t v___x_8_; uint8_t v___x_9_; 
v___x_5_ = lean_array_uget_borrowed(v_as_1_, v_i_2_);
v_type_6_ = lean_ctor_get(v___x_5_, 2);
v_borrow_7_ = lean_ctor_get_uint8(v___x_5_, sizeof(void*)*3);
v___x_8_ = 1;
v___x_9_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_6_);
if (v___x_9_ == 0)
{
if (v_borrow_7_ == 0)
{
uint8_t v___x_10_; 
v___x_10_ = l_Lean_Expr_isVoid(v_type_6_);
if (v___x_10_ == 0)
{
size_t v___x_11_; size_t v___x_12_; 
v___x_11_ = ((size_t)1ULL);
v___x_12_ = lean_usize_add(v_i_2_, v___x_11_);
v_i_2_ = v___x_12_;
goto _start;
}
else
{
return v___x_8_;
}
}
else
{
return v___x_8_;
}
}
else
{
return v___x_8_;
}
}
else
{
uint8_t v___x_14_; 
v___x_14_ = 0;
return v___x_14_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion_spec__0___boxed(lean_object* v_as_15_, lean_object* v_i_16_, lean_object* v_stop_17_){
_start:
{
size_t v_i_boxed_18_; size_t v_stop_boxed_19_; uint8_t v_res_20_; lean_object* v_r_21_; 
v_i_boxed_18_ = lean_unbox_usize(v_i_16_);
lean_dec(v_i_16_);
v_stop_boxed_19_ = lean_unbox_usize(v_stop_17_);
lean_dec(v_stop_17_);
v_res_20_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion_spec__0(v_as_15_, v_i_boxed_18_, v_stop_boxed_19_);
lean_dec_ref(v_as_15_);
v_r_21_ = lean_box(v_res_20_);
return v_r_21_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(lean_object* v_sig_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_name_25_; lean_object* v_type_26_; lean_object* v_params_27_; lean_object* v___x_28_; lean_object* v___x_45_; lean_object* v___x_46_; uint8_t v___x_47_; 
v_name_25_ = lean_ctor_get(v_sig_22_, 0);
lean_inc(v_name_25_);
v_type_26_ = lean_ctor_get(v_sig_22_, 2);
lean_inc_ref(v_type_26_);
v_params_27_ = lean_ctor_get(v_sig_22_, 3);
lean_inc_ref(v_params_27_);
lean_dec_ref(v_sig_22_);
v___x_28_ = lean_st_ref_get(v_a_23_);
v___x_45_ = lean_unsigned_to_nat(0u);
v___x_46_ = lean_array_get_size(v_params_27_);
v___x_47_ = lean_nat_dec_lt(v___x_45_, v___x_46_);
if (v___x_47_ == 0)
{
lean_dec(v___x_28_);
lean_dec_ref(v_type_26_);
goto v___jp_33_;
}
else
{
uint8_t v___x_48_; 
v___x_48_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_26_);
lean_dec_ref(v_type_26_);
if (v___x_48_ == 0)
{
lean_object* v_env_49_; 
v_env_49_ = lean_ctor_get(v___x_28_, 0);
lean_inc_ref(v_env_49_);
lean_dec(v___x_28_);
if (v___x_47_ == 0)
{
goto v___jp_50_;
}
else
{
size_t v___x_52_; size_t v___x_53_; uint8_t v___x_54_; 
v___x_52_ = ((size_t)0ULL);
v___x_53_ = lean_usize_of_nat(v___x_46_);
v___x_54_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion_spec__0(v_params_27_, v___x_52_, v___x_53_);
if (v___x_54_ == 0)
{
goto v___jp_50_;
}
else
{
lean_dec_ref(v_env_49_);
lean_dec_ref(v_params_27_);
lean_dec(v_name_25_);
goto v___jp_29_;
}
}
v___jp_50_:
{
uint8_t v___x_51_; 
lean_inc(v_name_25_);
v___x_51_ = l_Lean_isExtern(v_env_49_, v_name_25_);
lean_dec_ref(v_env_49_);
if (v___x_51_ == 0)
{
goto v___jp_33_;
}
else
{
lean_dec_ref(v_params_27_);
lean_dec(v_name_25_);
goto v___jp_29_;
}
}
}
else
{
lean_dec(v___x_28_);
lean_dec_ref(v_params_27_);
lean_dec(v_name_25_);
goto v___jp_29_;
}
}
v___jp_29_:
{
uint8_t v___x_30_; uint8_t v_tag_31_; lean_object* v___x_32_; 
v___x_30_ = 1;
v_tag_31_ = 0;
v___x_32_ = lean_box(v___x_30_);
struct lean_results_1 _res = {v___x_32_, v_tag_31_};
return _res;
}
v___jp_33_:
{
lean_object* v___x_34_; lean_object* v___x_35_; uint8_t v___x_36_; 
v___x_34_ = l_Lean_closureMaxArgs;
v___x_35_ = lean_array_get_size(v_params_27_);
lean_dec_ref(v_params_27_);
v___x_36_ = lean_nat_dec_lt(v___x_34_, v___x_35_);
if (v___x_36_ == 0)
{
lean_object* v___y_37_; uint8_t v___y_38_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_name_25_, v_a_23_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
if (!lean_is_scalar(v___y_37_))
{
uint8_t v___x_41_; uint8_t v_tag_42_; lean_object* v___x_43_; 
lean_dec_ref_known(v___y_37_, 1);
v___x_41_ = 1;
v_tag_42_ = 0;
v___x_43_ = lean_box(v___x_41_);
struct lean_results_1 _res = {v___x_43_, v_tag_42_};
return _res;
}
else
{
uint8_t v_tag_39_; lean_object* v___x_40_; 
v_tag_39_ = 0;
v___x_40_ = lean_box(v___x_36_);
struct lean_results_1 _res = {v___x_40_, v_tag_39_};
return _res;
}
}
else
{
uint8_t v_tag_44_; 
v_tag_44_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_44_};
return _res;
}
}
else
{
lean_dec(v_name_25_);
goto v___jp_29_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg___boxed(lean_object* v_sig_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(v_sig_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_a_56_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion(lean_object* v_sig_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(v_sig_59_, v_a_63_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___boxed(lean_object* v_sig_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion(v_sig_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0(size_t v_sz_74_, size_t v_i_75_, lean_object* v_bs_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
uint8_t v___x_82_; 
v___x_82_ = lean_usize_dec_lt(v_i_75_, v_sz_74_);
if (v___x_82_ == 0)
{
uint8_t v_tag_83_; 
v_tag_83_ = 0;
struct lean_results_1 _res = {v_bs_76_, v_tag_83_};
return _res;
}
else
{
lean_object* v_v_84_; lean_object* v_binderName_85_; lean_object* v_type_86_; lean_object* v___x_87_; lean_object* v_bs_x27_88_; uint8_t v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; lean_object* v___y_92_; uint8_t v___y_93_; 
v_v_84_ = lean_array_uget_borrowed(v_bs_76_, v_i_75_);
v_binderName_85_ = lean_ctor_get(v_v_84_, 1);
lean_inc(v_binderName_85_);
v_type_86_ = lean_ctor_get(v_v_84_, 2);
lean_inc_ref(v_type_86_);
v___x_87_ = lean_unsigned_to_nat(0u);
v_bs_x27_88_ = lean_array_uset(v_bs_76_, v_i_75_, v___x_87_);
v___x_89_ = 1;
v___x_90_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_86_);
lean_dec_ref(v_type_86_);
v___x_91_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v___x_89_, v_binderName_85_, v___x_90_, v___x_91_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
v___y_92_ = _res.v0;
v___y_93_ = _res.v1;
}
if (v___y_93_ == 0)
{
size_t v___x_94_; size_t v___x_95_; lean_object* v___x_96_; 
v___x_94_ = ((size_t)1ULL);
v___x_95_ = lean_usize_add(v_i_75_, v___x_94_);
v___x_96_ = lean_array_uset(v_bs_x27_88_, v_i_75_, v___y_92_);
v_i_75_ = v___x_95_;
v_bs_76_ = v___x_96_;
goto _start;
}
else
{
uint8_t v_tag_99_; 
lean_dec_ref(v_bs_x27_88_);
v_tag_99_ = 1;
struct lean_results_1 _res = {v___y_92_, v_tag_99_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0___boxed(lean_object* v_sz_100_, lean_object* v_i_101_, lean_object* v_bs_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
size_t v_sz_boxed_108_; size_t v_i_boxed_109_; lean_object* v_res_110_; 
v_sz_boxed_108_ = lean_unbox_usize(v_sz_100_);
lean_dec(v_sz_100_);
v_i_boxed_109_ = lean_unbox_usize(v_i_101_);
lean_dec(v_i_101_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0(v_sz_boxed_108_, v_i_boxed_109_, v_bs_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1(lean_object* v_as_112_, size_t v_sz_113_, size_t v_i_114_, lean_object* v_b_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v_a_122_; uint8_t v___x_127_; 
v___x_127_ = lean_usize_dec_lt(v_i_114_, v_sz_113_);
if (v___x_127_ == 0)
{
uint8_t v_tag_128_; 
v_tag_128_ = 0;
struct lean_results_1 _res = {v_b_115_, v_tag_128_};
return _res;
}
else
{
lean_object* v_snd_129_; lean_object* v_snd_130_; lean_object* v_fst_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_197_; 
v_snd_129_ = lean_ctor_get(v_b_115_, 1);
lean_inc(v_snd_129_);
v_snd_130_ = lean_ctor_get(v_snd_129_, 1);
lean_inc(v_snd_130_);
v_fst_131_ = lean_ctor_get(v_b_115_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v_b_115_);
if (v_isSharedCheck_197_ == 0)
{
lean_object* v_unused_198_; 
v_unused_198_ = lean_ctor_get(v_b_115_, 1);
lean_dec(v_unused_198_);
v___x_133_ = v_b_115_;
v_isShared_134_ = v_isSharedCheck_197_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_fst_131_);
lean_dec(v_b_115_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_197_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v_fst_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_195_; 
v_fst_135_ = lean_ctor_get(v_snd_129_, 0);
v_isSharedCheck_195_ = !lean_is_exclusive(v_snd_129_);
if (v_isSharedCheck_195_ == 0)
{
lean_object* v_unused_196_; 
v_unused_196_ = lean_ctor_get(v_snd_129_, 1);
lean_dec(v_unused_196_);
v___x_137_ = v_snd_129_;
v_isShared_138_ = v_isSharedCheck_195_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_fst_135_);
lean_dec(v_snd_129_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_195_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v_array_139_; lean_object* v_start_140_; lean_object* v_stop_141_; uint8_t v___x_142_; 
v_array_139_ = lean_ctor_get(v_snd_130_, 0);
v_start_140_ = lean_ctor_get(v_snd_130_, 1);
v_stop_141_ = lean_ctor_get(v_snd_130_, 2);
v___x_142_ = lean_nat_dec_lt(v_start_140_, v_stop_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_144_; 
if (v_isShared_138_ == 0)
{
v___x_144_ = v___x_137_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_fst_135_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_snd_130_);
v___x_144_ = v_reuseFailAlloc_149_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v___x_146_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v___x_144_);
v___x_146_ = v___x_133_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v_fst_131_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v___x_144_);
v___x_146_ = v_reuseFailAlloc_148_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
uint8_t v_tag_147_; 
v_tag_147_ = 0;
struct lean_results_1 _res = {v___x_146_, v_tag_147_};
return _res;
}
}
}
else
{
lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_191_; 
lean_inc(v_stop_141_);
lean_inc(v_start_140_);
lean_inc_ref(v_array_139_);
v_isSharedCheck_191_ = !lean_is_exclusive(v_snd_130_);
if (v_isSharedCheck_191_ == 0)
{
lean_object* v_unused_192_; lean_object* v_unused_193_; lean_object* v_unused_194_; 
v_unused_192_ = lean_ctor_get(v_snd_130_, 2);
lean_dec(v_unused_192_);
v_unused_193_ = lean_ctor_get(v_snd_130_, 1);
lean_dec(v_unused_193_);
v_unused_194_ = lean_ctor_get(v_snd_130_, 0);
lean_dec(v_unused_194_);
v___x_151_ = v_snd_130_;
v_isShared_152_ = v_isSharedCheck_191_;
goto v_resetjp_150_;
}
else
{
lean_dec(v_snd_130_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_191_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v_a_153_; lean_object* v_binderName_154_; lean_object* v_type_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_160_; 
v_a_153_ = lean_array_uget_borrowed(v_as_112_, v_i_114_);
v_binderName_154_ = lean_ctor_get(v_a_153_, 1);
v_type_155_ = lean_ctor_get(v_a_153_, 2);
v___x_156_ = lean_array_fget(v_array_139_, v_start_140_);
v___x_157_ = lean_unsigned_to_nat(1u);
v___x_158_ = lean_nat_add(v_start_140_, v___x_157_);
lean_dec(v_start_140_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 1, v___x_158_);
v___x_160_ = v___x_151_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_array_139_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v_stop_141_);
v___x_160_ = v_reuseFailAlloc_190_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
uint8_t v___x_161_; 
v___x_161_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_155_);
if (v___x_161_ == 0)
{
lean_object* v_fvarId_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
v_fvarId_162_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_fvarId_162_);
lean_dec(v___x_156_);
v___x_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_163_, 0, v_fvarId_162_);
v___x_164_ = lean_array_push(v_fst_135_, v___x_163_);
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 1, v___x_160_);
lean_ctor_set(v___x_137_, 0, v___x_164_);
v___x_166_ = v___x_137_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v___x_160_);
v___x_166_ = v_reuseFailAlloc_170_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_168_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v___x_166_);
v___x_168_ = v___x_133_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_fst_131_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v___x_166_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
v_a_122_ = v___x_168_;
goto v___jp_121_;
}
}
}
else
{
lean_object* v_fvarId_171_; uint8_t v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___y_176_; uint8_t v___y_177_; 
v_fvarId_171_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_fvarId_171_);
lean_dec(v___x_156_);
v___x_172_ = 1;
v___x_173_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1___closed__0));
lean_inc(v_binderName_154_);
v___x_174_ = l_Lean_Name_str___override(v_binderName_154_, v___x_173_);
v___x_175_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v___x_175_, 0, v_fvarId_171_);
lean_inc_ref(v_type_155_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_172_, v___x_174_, v_type_155_, v___x_175_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
v___y_176_ = _res.v0;
v___y_177_ = _res.v1;
}
if (v___y_177_ == 0)
{
lean_object* v_fvarId_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_184_; 
v_fvarId_178_ = lean_ctor_get(v___y_176_, 0);
lean_inc(v_fvarId_178_);
v___x_179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_179_, 0, v___y_176_);
v___x_180_ = lean_array_push(v_fst_131_, v___x_179_);
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v_fvarId_178_);
v___x_182_ = lean_array_push(v_fst_135_, v___x_181_);
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 1, v___x_160_);
lean_ctor_set(v___x_137_, 0, v___x_182_);
v___x_184_ = v___x_137_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_182_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v___x_160_);
v___x_184_ = v_reuseFailAlloc_188_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
lean_object* v___x_186_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v___x_184_);
lean_ctor_set(v___x_133_, 0, v___x_180_);
v___x_186_ = v___x_133_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v___x_184_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
v_a_122_ = v___x_186_;
goto v___jp_121_;
}
}
}
else
{
uint8_t v_tag_189_; 
lean_dec_ref(v___x_160_);
lean_del_object(v___x_137_);
lean_dec(v_fst_135_);
lean_del_object(v___x_133_);
lean_dec(v_fst_131_);
v_tag_189_ = 1;
struct lean_results_1 _res = {v___y_176_, v_tag_189_};
return _res;
}
}
}
}
}
}
}
}
v___jp_121_:
{
size_t v___x_123_; size_t v___x_124_; 
v___x_123_ = ((size_t)1ULL);
v___x_124_ = lean_usize_add(v_i_114_, v___x_123_);
v_i_114_ = v___x_124_;
v_b_115_ = v_a_122_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1___boxed(lean_object* v_as_199_, lean_object* v_sz_200_, lean_object* v_i_201_, lean_object* v_b_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
size_t v_sz_boxed_208_; size_t v_i_boxed_209_; lean_object* v_res_210_; 
v_sz_boxed_208_ = lean_unbox_usize(v_sz_200_);
lean_dec(v_sz_200_);
v_i_boxed_209_ = lean_unbox_usize(v_i_201_);
lean_dec(v_i_201_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1(v_as_199_, v_sz_boxed_208_, v_i_boxed_209_, v_b_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec_ref(v_as_199_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(lean_object* v_sig_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_name_225_; lean_object* v_type_226_; lean_object* v_params_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_305_; 
v_name_225_ = lean_ctor_get(v_sig_219_, 0);
v_type_226_ = lean_ctor_get(v_sig_219_, 2);
v_params_227_ = lean_ctor_get(v_sig_219_, 3);
v_isSharedCheck_305_ = !lean_is_exclusive(v_sig_219_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; 
v_unused_306_ = lean_ctor_get(v_sig_219_, 1);
lean_dec(v_unused_306_);
v___x_229_ = v_sig_219_;
v_isShared_230_ = v_isSharedCheck_305_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_params_227_);
lean_inc(v_type_226_);
lean_inc(v_name_225_);
lean_dec(v_sig_219_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_305_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
size_t v_sz_231_; size_t v___x_232_; lean_object* v___y_233_; uint8_t v___y_234_; 
v_sz_231_ = lean_array_size(v_params_227_);
v___x_232_ = ((size_t)0ULL);
lean_inc_ref(v_params_227_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0(v_sz_231_, v___x_232_, v_params_227_, v_a_220_, v_a_221_, v_a_222_, v_a_223_);
v___y_233_ = _res.v0;
v___y_234_ = _res.v1;
}
if (v___y_234_ == 0)
{
lean_object* v_value_236_; lean_object* v___y_237_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v___x_253_ = lean_unsigned_to_nat(0u);
v___x_254_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0));
v___x_255_ = lean_array_get_size(v_params_227_);
v___x_256_ = lean_mk_empty_array_with_capacity(v___x_255_);
v___x_257_ = lean_array_get_size(v___y_233_);
lean_inc(v___y_233_);
v___x_258_ = l_Array_toSubarray___redArg(v___y_233_, v___x_253_, v___x_257_);
v___x_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_259_, 0, v___x_256_);
lean_ctor_set(v___x_259_, 1, v___x_258_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_254_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1(v_params_227_, v_sz_231_, v___x_232_, v___x_260_, v_a_220_, v_a_221_, v_a_222_, v_a_223_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
lean_dec_ref(v_params_227_);
if (v___y_262_ == 0)
{
lean_object* v_snd_263_; lean_object* v_fst_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_302_; 
v_snd_263_ = lean_ctor_get(v___y_261_, 1);
v_fst_264_ = lean_ctor_get(v___y_261_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v___y_261_);
if (v_isSharedCheck_302_ == 0)
{
v___x_266_ = v___y_261_;
v_isShared_267_ = v_isSharedCheck_302_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_snd_263_);
lean_inc(v_fst_264_);
lean_dec(v___y_261_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_302_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v_fst_268_; lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_300_; 
v_fst_268_ = lean_ctor_get(v_snd_263_, 0);
v_isSharedCheck_300_ = !lean_is_exclusive(v_snd_263_);
if (v_isSharedCheck_300_ == 0)
{
lean_object* v_unused_301_; 
v_unused_301_ = lean_ctor_get(v_snd_263_, 1);
lean_dec(v_unused_301_);
v___x_270_ = v_snd_263_;
v_isShared_271_ = v_isSharedCheck_300_;
goto v_resetjp_269_;
}
else
{
lean_inc(v_fst_268_);
lean_dec(v_snd_263_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_300_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
uint8_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_272_ = 1;
v___x_273_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__2));
lean_inc(v_name_225_);
if (v_isShared_271_ == 0)
{
lean_ctor_set_tag(v___x_270_, 9);
lean_ctor_set(v___x_270_, 1, v_fst_268_);
lean_ctor_set(v___x_270_, 0, v_name_225_);
v___x_275_ = v___x_270_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_name_225_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_fst_268_);
v___x_275_ = v_reuseFailAlloc_299_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
lean_object* v___y_276_; uint8_t v___y_277_; 
lean_inc_ref(v_type_226_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_272_, v___x_273_, v_type_226_, v___x_275_, v_a_220_, v_a_221_, v_a_222_, v_a_223_);
v___y_276_ = _res.v0;
v___y_277_ = _res.v1;
}
if (v___y_277_ == 0)
{
lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
lean_inc(v___y_276_);
v___x_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_278_, 0, v___y_276_);
v___x_279_ = lean_array_push(v_fst_264_, v___x_278_);
v___x_280_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_226_);
if (v___x_280_ == 0)
{
lean_object* v_fvarId_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
lean_del_object(v___x_266_);
v_fvarId_281_ = lean_ctor_get(v___y_276_, 0);
lean_inc(v_fvarId_281_);
lean_dec(v___y_276_);
v___x_282_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_282_, 0, v_fvarId_281_);
v___x_283_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___x_279_, v___x_282_);
lean_dec_ref(v___x_279_);
v_value_236_ = v___x_283_;
v___y_237_ = v_a_223_;
goto v___jp_235_;
}
else
{
lean_object* v_fvarId_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_288_; 
v_fvarId_284_ = lean_ctor_get(v___y_276_, 0);
lean_inc(v_fvarId_284_);
lean_dec(v___y_276_);
v___x_285_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__4));
v___x_286_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_226_);
lean_inc_ref(v_type_226_);
if (v_isShared_267_ == 0)
{
lean_ctor_set_tag(v___x_266_, 13);
lean_ctor_set(v___x_266_, 1, v_fvarId_284_);
lean_ctor_set(v___x_266_, 0, v_type_226_);
v___x_288_ = v___x_266_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_type_226_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_fvarId_284_);
v___x_288_ = v_reuseFailAlloc_297_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
lean_object* v___y_289_; uint8_t v___y_290_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_272_, v___x_285_, v___x_286_, v___x_288_, v_a_220_, v_a_221_, v_a_222_, v_a_223_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v_fvarId_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v_fvarId_291_ = lean_ctor_get(v___y_289_, 0);
lean_inc(v_fvarId_291_);
v___x_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_292_, 0, v___y_289_);
v___x_293_ = lean_array_push(v___x_279_, v___x_292_);
v___x_294_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_294_, 0, v_fvarId_291_);
v___x_295_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___x_293_, v___x_294_);
lean_dec_ref(v___x_293_);
v_value_236_ = v___x_295_;
v___y_237_ = v_a_223_;
goto v___jp_235_;
}
else
{
uint8_t v_tag_296_; 
lean_dec_ref(v___x_279_);
lean_dec(v___y_233_);
lean_del_object(v___x_229_);
lean_dec_ref(v_type_226_);
lean_dec(v_name_225_);
v_tag_296_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_296_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_298_; 
lean_del_object(v___x_266_);
lean_dec(v_fst_264_);
lean_dec(v___y_233_);
lean_del_object(v___x_229_);
lean_dec_ref(v_type_226_);
lean_dec(v_name_225_);
v_tag_298_ = 1;
struct lean_results_1 _res = {v___y_276_, v_tag_298_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_303_; 
lean_dec(v___y_233_);
lean_del_object(v___x_229_);
lean_dec_ref(v_type_226_);
lean_dec(v_name_225_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_303_};
return _res;
}
v___jp_235_:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; lean_object* v___x_243_; 
v___x_238_ = l_Lean_Compiler_LCNF_mkBoxedName(v_name_225_);
v___x_239_ = lean_box(0);
v___x_240_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_226_);
lean_dec_ref(v_type_226_);
v___x_241_ = 1;
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 3, v___y_233_);
lean_ctor_set(v___x_229_, 2, v___x_240_);
lean_ctor_set(v___x_229_, 1, v___x_239_);
lean_ctor_set(v___x_229_, 0, v___x_238_);
v___x_243_ = v___x_229_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_252_, 2, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_252_, 3, v___y_233_);
v___x_243_ = v_reuseFailAlloc_252_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
lean_object* v___x_244_; uint8_t v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*4, v___x_241_);
v___x_244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_244_, 0, v_value_236_);
v___x_245_ = 0;
v___x_246_ = lean_box(0);
v___x_247_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_247_, 0, v___x_243_);
lean_ctor_set(v___x_247_, 1, v___x_244_);
lean_ctor_set(v___x_247_, 2, v___x_246_);
lean_ctor_set_uint8(v___x_247_, sizeof(void*)*3, v___x_245_);
lean_inc_ref(v___x_247_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___x_247_, v___y_237_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
uint8_t v_tag_250_; 
lean_dec(v___y_248_);
v_tag_250_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_250_};
return _res;
}
else
{
uint8_t v_tag_251_; 
lean_dec_ref_known(v___x_247_, 3);
v_tag_251_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_251_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_304_; 
lean_del_object(v___x_229_);
lean_dec_ref(v_params_227_);
lean_dec_ref(v_type_226_);
lean_dec(v_name_225_);
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_233_, v_tag_304_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___boxed(lean_object* v_sig_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
lean_object* v_res_313_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(v_sig_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v_res_313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_313_, 0, _res.v0);
}
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
return v_res_313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(lean_object* v_as_314_, size_t v_i_315_, size_t v_stop_316_, lean_object* v_b_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
lean_object* v_a_324_; uint8_t v___x_329_; 
v___x_329_ = lean_usize_dec_eq(v_i_315_, v_stop_316_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; lean_object* v_toSignature_331_; lean_object* v___y_332_; uint8_t v___y_333_; 
v___x_330_ = lean_array_uget_borrowed(v_as_314_, v_i_315_);
v_toSignature_331_ = lean_ctor_get(v___x_330_, 0);
lean_inc_ref(v_toSignature_331_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(v_toSignature_331_, v___y_321_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
if (v___y_333_ == 0)
{
uint8_t v___x_334_; 
v___x_334_ = lean_unbox(v___y_332_);
lean_dec(v___y_332_);
if (v___x_334_ == 0)
{
v_a_324_ = v_b_317_;
goto v___jp_323_;
}
else
{
lean_object* v___y_335_; uint8_t v___y_336_; 
lean_inc_ref(v_toSignature_331_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(v_toSignature_331_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
if (v___y_336_ == 0)
{
lean_object* v___x_337_; 
v___x_337_ = lean_array_push(v_b_317_, v___y_335_);
v_a_324_ = v___x_337_;
goto v___jp_323_;
}
else
{
uint8_t v_tag_338_; 
lean_dec_ref(v_b_317_);
v_tag_338_ = 1;
struct lean_results_1 _res = {v___y_335_, v_tag_338_};
return _res;
}
}
}
else
{
uint8_t v_tag_339_; 
lean_dec_ref(v_b_317_);
v_tag_339_ = 1;
struct lean_results_1 _res = {v___y_332_, v_tag_339_};
return _res;
}
}
else
{
uint8_t v_tag_340_; 
v_tag_340_ = 0;
struct lean_results_1 _res = {v_b_317_, v_tag_340_};
return _res;
}
v___jp_323_:
{
size_t v___x_325_; size_t v___x_326_; 
v___x_325_ = ((size_t)1ULL);
v___x_326_ = lean_usize_add(v_i_315_, v___x_325_);
v_i_315_ = v___x_326_;
v_b_317_ = v_a_324_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0___boxed(lean_object* v_as_341_, lean_object* v_i_342_, lean_object* v_stop_343_, lean_object* v_b_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
size_t v_i_boxed_350_; size_t v_stop_boxed_351_; lean_object* v_res_352_; 
v_i_boxed_350_ = lean_unbox_usize(v_i_342_);
lean_dec(v_i_342_);
v_stop_boxed_351_ = lean_unbox_usize(v_stop_343_);
lean_dec(v_stop_343_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(v_as_341_, v_i_boxed_350_, v_stop_boxed_351_, v_b_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec_ref(v_as_341_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(lean_object* v_as_355_, lean_object* v_start_356_, lean_object* v_stop_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_363_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0));
v___x_364_ = lean_nat_dec_lt(v_start_356_, v_stop_357_);
if (v___x_364_ == 0)
{
uint8_t v_tag_365_; 
v_tag_365_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_365_};
return _res;
}
else
{
lean_object* v___x_366_; uint8_t v___x_367_; 
v___x_366_ = lean_array_get_size(v_as_355_);
v___x_367_ = lean_nat_dec_le(v_stop_357_, v___x_366_);
if (v___x_367_ == 0)
{
uint8_t v___x_368_; 
v___x_368_ = lean_nat_dec_lt(v_start_356_, v___x_366_);
if (v___x_368_ == 0)
{
uint8_t v_tag_369_; 
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_369_};
return _res;
}
else
{
size_t v___x_370_; size_t v___x_371_; 
v___x_370_ = lean_usize_of_nat(v_start_356_);
v___x_371_ = lean_usize_of_nat(v___x_366_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(v_as_355_, v___x_370_, v___x_371_, v___x_363_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
}
}
else
{
size_t v___x_374_; size_t v___x_375_; 
v___x_374_ = lean_usize_of_nat(v_start_356_);
v___x_375_ = lean_usize_of_nat(v_stop_357_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(v_as_355_, v___x_374_, v___x_375_, v___x_363_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___boxed(lean_object* v_as_378_, lean_object* v_start_379_, lean_object* v_stop_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(v_as_378_, v_start_379_, v_stop_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v_stop_380_);
lean_dec(v_start_379_);
lean_dec_ref(v_as_378_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_addBoxedVersions(lean_object* v_decls_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___y_395_; uint8_t v___y_396_; 
v___x_393_ = lean_unsigned_to_nat(0u);
v___x_394_ = lean_array_get_size(v_decls_387_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(v_decls_387_, v___x_393_, v___x_394_, v_a_388_, v_a_389_, v_a_390_, v_a_391_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
if (v___y_396_ == 0)
{
lean_object* v___x_397_; uint8_t v_tag_398_; 
v___x_397_ = l_Array_append___redArg(v_decls_387_, v___y_395_);
lean_dec(v___y_395_);
v_tag_398_ = 0;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
else
{
lean_dec_ref(v_decls_387_);
struct lean_results_1 _res = {v___y_395_, v___y_396_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addBoxedVersions___boxed(lean_object* v_decls_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_addBoxedVersions(v_decls_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
lean_dec(v_a_403_);
lean_dec_ref(v_a_402_);
lean_dec(v_a_401_);
lean_dec_ref(v_a_400_);
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg(lean_object* v_a_406_){
_start:
{
lean_object* v_currDeclResultType_408_; uint8_t v_tag_409_; 
v_currDeclResultType_408_ = lean_ctor_get(v_a_406_, 1);
v_tag_409_ = 0;
lean_inc_ref(v_currDeclResultType_408_);
struct lean_results_1 _res = {v_currDeclResultType_408_, v_tag_409_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg___boxed(lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg(v_a_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec_ref(v_a_410_);
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType(lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_currDeclResultType_420_; uint8_t v_tag_421_; 
v_currDeclResultType_420_ = lean_ctor_get(v_a_413_, 1);
v_tag_421_ = 0;
lean_inc_ref(v_currDeclResultType_420_);
struct lean_results_1 _res = {v_currDeclResultType_420_, v_tag_421_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___boxed(lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType(v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
lean_dec(v_a_427_);
lean_dec_ref(v_a_426_);
lean_dec(v_a_425_);
lean_dec_ref(v_a_424_);
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
return v_res_429_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(lean_object* v_t_u2081_430_, lean_object* v_t_u2082_431_){
_start:
{
uint8_t v___y_433_; uint8_t v___x_436_; uint8_t v___x_437_; 
v___x_436_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_t_u2081_430_);
v___x_437_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_t_u2082_431_);
if (v___x_437_ == 0)
{
if (v___x_436_ == 0)
{
uint8_t v___x_438_; 
v___x_438_ = 1;
v___y_433_ = v___x_438_;
goto v___jp_432_;
}
else
{
return v___x_437_;
}
}
else
{
if (v___x_436_ == 0)
{
return v___x_436_;
}
else
{
v___y_433_ = v___x_436_;
goto v___jp_432_;
}
}
v___jp_432_:
{
uint8_t v___x_434_; 
v___x_434_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_t_u2081_430_);
if (v___x_434_ == 0)
{
return v___y_433_;
}
else
{
uint8_t v___x_435_; 
v___x_435_ = lean_expr_eqv(v_t_u2081_430_, v_t_u2082_431_);
return v___x_435_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing___boxed(lean_object* v_t_u2081_439_, lean_object* v_t_u2082_440_){
_start:
{
uint8_t v_res_441_; lean_object* v_r_442_; 
v_res_441_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v_t_u2081_439_, v_t_u2082_440_);
lean_dec_ref(v_t_u2082_440_);
lean_dec_ref(v_t_u2081_439_);
v_r_442_ = lean_box(v_res_441_);
return v_r_442_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(lean_object* v_x_445_, lean_object* v_xType_446_, lean_object* v_a_447_){
_start:
{
lean_object* v___y_450_; 
if (lean_ptr_tag(v_xType_446_) == 4)
{
lean_object* v_declName_468_; 
v_declName_468_ = lean_ctor_get(v_xType_446_, 0);
if (lean_obj_tag(v_declName_468_) == 1)
{
lean_object* v_pre_469_; 
v_pre_469_ = lean_ctor_get(v_declName_468_, 0);
if (lean_obj_tag(v_pre_469_) == 0)
{
lean_object* v_us_470_; lean_object* v_str_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v_us_470_ = lean_ctor_get(v_xType_446_, 1);
v_str_471_ = lean_ctor_get(v_declName_468_, 1);
v___x_472_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__0));
v___x_473_ = lean_string_dec_eq(v_str_471_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__1));
v___x_475_ = lean_string_dec_eq(v_str_471_, v___x_474_);
if (v___x_475_ == 0)
{
v___y_450_ = v_a_447_;
goto v___jp_449_;
}
else
{
if (lean_obj_tag(v_us_470_) == 0)
{
goto v___jp_465_;
}
else
{
v___y_450_ = v_a_447_;
goto v___jp_449_;
}
}
}
else
{
if (lean_obj_tag(v_us_470_) == 0)
{
goto v___jp_465_;
}
else
{
v___y_450_ = v_a_447_;
goto v___jp_449_;
}
}
}
else
{
v___y_450_ = v_a_447_;
goto v___jp_449_;
}
}
else
{
v___y_450_ = v_a_447_;
goto v___jp_449_;
}
}
else
{
v___y_450_ = v_a_447_;
goto v___jp_449_;
}
v___jp_449_:
{
uint8_t v___x_451_; lean_object* v___y_452_; uint8_t v___y_453_; 
v___x_451_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_451_, v_x_445_, v___y_450_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
if (lean_obj_tag(v___y_452_) == 1)
{
lean_object* v_val_454_; 
v_val_454_ = lean_ctor_get(v___y_452_, 0);
switch(lean_obj_tag(v_val_454_))
{
case 0:
{
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
case 9:
{
lean_object* v_args_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v_args_455_ = lean_ctor_get(v_val_454_, 1);
v___x_456_ = lean_array_get_size(v_args_455_);
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_458_ = lean_nat_dec_eq(v___x_456_, v___x_457_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; uint8_t v_tag_460_; 
lean_dec_ref_known(v___y_452_, 1);
v___x_459_ = lean_box(0);
v_tag_460_ = 0;
struct lean_results_1 _res = {v___x_459_, v_tag_460_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
}
default: 
{
lean_object* v___x_461_; uint8_t v_tag_462_; 
lean_dec_ref_known(v___y_452_, 1);
v___x_461_ = lean_box(0);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_462_};
return _res;
}
}
}
else
{
lean_object* v___x_463_; uint8_t v_tag_464_; 
lean_dec(v___y_452_);
v___x_463_ = lean_box(0);
v_tag_464_ = 0;
struct lean_results_1 _res = {v___x_463_, v_tag_464_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
}
v___jp_465_:
{
lean_object* v___x_466_; uint8_t v_tag_467_; 
v___x_466_ = lean_box(0);
v_tag_467_ = 0;
struct lean_results_1 _res = {v___x_466_, v_tag_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___boxed(lean_object* v_x_476_, lean_object* v_xType_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(v_x_476_, v_xType_477_, v_a_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v_a_478_);
lean_dec_ref(v_xType_477_);
lean_dec(v_x_476_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing(lean_object* v_x_481_, lean_object* v_xType_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(v_x_481_, v_xType_482_, v_a_486_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___boxed(lean_object* v_x_492_, lean_object* v_xType_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing(v_x_492_, v_xType_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v_a_499_);
lean_dec_ref(v_a_498_);
lean_dec(v_a_497_);
lean_dec_ref(v_a_496_);
lean_dec(v_a_495_);
lean_dec_ref(v_a_494_);
lean_dec_ref(v_xType_493_);
lean_dec(v_x_492_);
return v_res_501_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(lean_object* v_fvarId_507_, lean_object* v_fvarIdType_508_, lean_object* v_expectedType_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_){
_start:
{
uint8_t v___x_517_; 
v___x_517_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_expectedType_509_);
if (v___x_517_ == 0)
{
uint8_t v___x_518_; lean_object* v___y_519_; uint8_t v___y_520_; 
v___x_518_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(v_fvarId_507_, v_fvarIdType_508_, v_a_513_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
if (!lean_is_scalar(v___y_519_))
{
lean_object* v_val_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_592_; 
lean_dec(v_fvarId_507_);
v_val_523_ = lean_ctor_get(v___y_519_, 0);
v_isSharedCheck_592_ = !lean_is_exclusive(v___y_519_);
if (v_isSharedCheck_592_ == 0)
{
v___x_525_ = v___y_519_;
v_isShared_526_ = v_isSharedCheck_592_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_val_523_);
lean_dec(v___y_519_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_592_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
uint8_t v___x_527_; lean_object* v___x_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
v___x_527_ = 1;
v___x_528_ = lean_box(0);
lean_inc_ref(v_fvarIdType_508_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_527_, v___x_528_, v_fvarIdType_508_, v_val_523_, v_a_512_, v_a_513_, v_a_514_, v_a_515_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v_fvarId_531_; lean_object* v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v_fvarId_531_ = lean_ctor_get(v___y_529_, 0);
lean_inc(v_fvarId_531_);
v___x_532_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_532_, 0, v_fvarIdType_508_);
lean_ctor_set(v___x_532_, 1, v_fvarId_531_);
lean_inc_ref(v_expectedType_509_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_527_, v___x_528_, v_expectedType_509_, v___x_532_, v_a_512_, v_a_513_, v_a_514_, v_a_515_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
lean_object* v_fvarId_535_; lean_object* v___x_537_; 
v_fvarId_535_ = lean_ctor_get(v___y_533_, 0);
lean_inc(v_fvarId_535_);
if (v_isShared_526_ == 0)
{
lean_ctor_set_tag(v___x_525_, 5);
lean_ctor_set(v___x_525_, 0, v_fvarId_535_);
v___x_537_ = v___x_525_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_fvarId_535_);
v___x_537_ = v_reuseFailAlloc_589_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v_currDecl_541_; lean_object* v_nextAuxIdx_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_587_; 
v___x_538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_538_, 0, v___y_533_);
lean_ctor_set(v___x_538_, 1, v___x_537_);
v___x_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_539_, 0, v___y_529_);
lean_ctor_set(v___x_539_, 1, v___x_538_);
v___x_540_ = lean_st_ref_get(v_a_511_);
v_currDecl_541_ = lean_ctor_get(v_a_510_, 0);
v_nextAuxIdx_542_ = lean_ctor_get(v___x_540_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; 
v_unused_588_ = lean_ctor_get(v___x_540_, 0);
lean_dec(v_unused_588_);
v___x_544_ = v___x_540_;
v_isShared_545_ = v_isSharedCheck_587_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_nextAuxIdx_542_);
lean_dec(v___x_540_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_587_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___y_555_; uint8_t v___y_556_; 
v___x_546_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__1));
v___x_547_ = lean_name_append_index_after(v___x_546_, v_nextAuxIdx_542_);
lean_inc(v_currDecl_541_);
v___x_548_ = l_Lean_Name_append(v_currDecl_541_, v___x_547_);
v___x_549_ = lean_box(0);
v___x_550_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__2));
lean_inc(v___x_548_);
v___x_551_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_551_, 0, v___x_548_);
lean_ctor_set(v___x_551_, 1, v___x_549_);
lean_ctor_set(v___x_551_, 2, v_expectedType_509_);
lean_ctor_set(v___x_551_, 3, v___x_550_);
lean_ctor_set_uint8(v___x_551_, sizeof(void*)*4, v___x_518_);
v___x_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_552_, 0, v___x_539_);
v___x_553_ = lean_box(0);
v___x_554_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_554_, 0, v___x_551_);
lean_ctor_set(v___x_554_, 1, v___x_552_);
lean_ctor_set(v___x_554_, 2, v___x_553_);
lean_ctor_set_uint8(v___x_554_, sizeof(void*)*3, v___x_517_);
lean_inc_ref(v___x_554_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_cacheAuxDecl___redArg(v___x_527_, v___x_554_, v_a_514_, v_a_515_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
if (v___y_556_ == 0)
{
if (!lean_is_scalar(v___y_555_))
{
lean_object* v_declName_578_; lean_object* v___y_579_; uint8_t v___y_580_; 
lean_dec(v___x_548_);
v_declName_578_ = lean_ctor_get(v___y_555_, 0);
lean_inc(v_declName_578_);
lean_dec_ref_known(v___y_555_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseDecl(v___x_527_, v___x_554_, v_a_512_, v_a_513_, v_a_514_, v_a_515_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
lean_object* v___x_582_; 
lean_dec(v___y_579_);
if (v_isShared_545_ == 0)
{
lean_ctor_set_tag(v___x_544_, 9);
lean_ctor_set(v___x_544_, 1, v___x_550_);
lean_ctor_set(v___x_544_, 0, v_declName_578_);
v___x_582_ = v___x_544_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v_declName_578_);
lean_ctor_set(v_reuseFailAlloc_584_, 1, v___x_550_);
v___x_582_ = v_reuseFailAlloc_584_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
uint8_t v_tag_583_; 
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
}
else
{
uint8_t v_tag_585_; 
lean_dec(v_declName_578_);
lean_del_object(v___x_544_);
v_tag_585_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_585_};
return _res;
}
}
else
{
lean_object* v___x_557_; lean_object* v_auxDecls_558_; lean_object* v_nextAuxIdx_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_577_; 
v___x_557_ = lean_st_ref_take(v_a_511_);
v_auxDecls_558_ = lean_ctor_get(v___x_557_, 0);
v_nextAuxIdx_559_ = lean_ctor_get(v___x_557_, 1);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_577_ == 0)
{
v___x_561_ = v___x_557_;
v_isShared_562_ = v_isSharedCheck_577_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_nextAuxIdx_559_);
lean_inc(v_auxDecls_558_);
lean_dec(v___x_557_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_577_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_567_; 
lean_inc_ref(v___x_554_);
v___x_563_ = lean_array_push(v_auxDecls_558_, v___x_554_);
v___x_564_ = lean_unsigned_to_nat(1u);
v___x_565_ = lean_nat_add(v_nextAuxIdx_559_, v___x_564_);
lean_dec(v_nextAuxIdx_559_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v___x_565_);
lean_ctor_set(v___x_561_, 0, v___x_563_);
v___x_567_ = v___x_561_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_563_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v___x_565_);
v___x_567_ = v_reuseFailAlloc_576_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_568_; lean_object* v___y_569_; uint8_t v___y_570_; 
v___x_568_ = lean_st_ref_put(v_a_511_, v___x_567_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___x_554_, v_a_515_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v___x_572_; 
lean_dec(v___y_569_);
if (v_isShared_545_ == 0)
{
lean_ctor_set_tag(v___x_544_, 9);
lean_ctor_set(v___x_544_, 1, v___x_550_);
lean_ctor_set(v___x_544_, 0, v___x_548_);
v___x_572_ = v___x_544_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v___x_550_);
v___x_572_ = v_reuseFailAlloc_574_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
uint8_t v_tag_573_; 
v_tag_573_ = 0;
struct lean_results_1 _res = {v___x_572_, v_tag_573_};
return _res;
}
}
else
{
uint8_t v_tag_575_; 
lean_dec(v___x_548_);
lean_del_object(v___x_544_);
v_tag_575_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_575_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_586_; 
lean_dec_ref_known(v___x_554_, 3);
lean_dec(v___x_548_);
lean_del_object(v___x_544_);
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_555_, v_tag_586_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_590_; 
lean_dec(v___y_529_);
lean_del_object(v___x_525_);
lean_dec_ref(v_expectedType_509_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_590_};
return _res;
}
}
else
{
uint8_t v_tag_591_; 
lean_del_object(v___x_525_);
lean_dec_ref(v_expectedType_509_);
lean_dec_ref(v_fvarIdType_508_);
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_591_};
return _res;
}
}
}
else
{
lean_object* v___x_521_; uint8_t v_tag_522_; 
lean_dec_ref(v_expectedType_509_);
v___x_521_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_521_, 0, v_fvarIdType_508_);
lean_ctor_set(v___x_521_, 1, v_fvarId_507_);
v_tag_522_ = 0;
struct lean_results_1 _res = {v___x_521_, v_tag_522_};
return _res;
}
}
else
{
uint8_t v_tag_593_; 
lean_dec_ref(v_expectedType_509_);
lean_dec_ref(v_fvarIdType_508_);
lean_dec(v_fvarId_507_);
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_593_};
return _res;
}
}
else
{
lean_object* v___x_594_; uint8_t v_tag_595_; 
lean_dec_ref(v_expectedType_509_);
lean_dec_ref(v_fvarIdType_508_);
v___x_594_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v___x_594_, 0, v_fvarId_507_);
v_tag_595_ = 0;
struct lean_results_1 _res = {v___x_594_, v_tag_595_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___boxed(lean_object* v_fvarId_596_, lean_object* v_fvarIdType_597_, lean_object* v_expectedType_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_){
_start:
{
lean_object* v_res_606_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_596_, v_fvarIdType_597_, v_expectedType_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
v_res_606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_606_, 0, _res.v0);
}
lean_dec(v_a_604_);
lean_dec_ref(v_a_603_);
lean_dec(v_a_602_);
lean_dec_ref(v_a_601_);
lean_dec(v_a_600_);
lean_dec_ref(v_a_599_);
return v_res_606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded(lean_object* v_fvarId_607_, lean_object* v_expectedType_608_, lean_object* v_k_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_){
_start:
{
lean_object* v___y_617_; uint8_t v___y_618_; 
lean_inc(v_fvarId_607_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_607_, v_a_612_, v_a_613_, v_a_614_, v_a_615_);
v___y_617_ = _res.v0;
v___y_618_ = _res.v1;
}
if (v___y_618_ == 0)
{
uint8_t v___x_619_; 
v___x_619_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_617_, v_expectedType_608_);
if (v___x_619_ == 0)
{
lean_object* v___y_620_; uint8_t v___y_621_; 
lean_inc_ref(v_expectedType_608_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_607_, v___y_617_, v_expectedType_608_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
uint8_t v___x_622_; lean_object* v___x_623_; lean_object* v___y_624_; uint8_t v___y_625_; 
v___x_622_ = 1;
v___x_623_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_622_, v___x_623_, v_expectedType_608_, v___y_620_, v_a_612_, v_a_613_, v_a_614_, v_a_615_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
lean_object* v_fvarId_626_; lean_object* v___x_627_; 
v_fvarId_626_ = lean_ctor_get(v___y_624_, 0);
lean_inc(v_a_615_);
lean_inc_ref(v_a_614_);
lean_inc(v_a_613_);
lean_inc_ref(v_a_612_);
lean_inc(v_a_611_);
lean_inc_ref(v_a_610_);
lean_inc(v_fvarId_626_);
v___x_627_ = lean_apply_8(v_k_609_, v_fvarId_626_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, lean_box(0));
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_object* v_a_628_; lean_object* v___x_629_; uint8_t v_tag_630_; 
v_a_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_628_);
lean_dec_ref_known(v___x_627_, 1);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___y_624_);
lean_ctor_set(v___x_629_, 1, v_a_628_);
v_tag_630_ = 0;
struct lean_results_1 _res = {v___x_629_, v_tag_630_};
return _res;
}
else
{
lean_dec(v___y_624_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_627_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_627_);
lean_dec_ref(v___x_627_);
return _res;
}
}
else
{
uint8_t v_tag_631_; 
lean_dec_ref(v_k_609_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_624_, v_tag_631_};
return _res;
}
}
else
{
uint8_t v_tag_632_; 
lean_dec_ref(v_k_609_);
lean_dec_ref(v_expectedType_608_);
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_632_};
return _res;
}
}
else
{
lean_object* v___x_633_; 
lean_dec(v___y_617_);
lean_dec_ref(v_expectedType_608_);
lean_inc(v_a_615_);
lean_inc_ref(v_a_614_);
lean_inc(v_a_613_);
lean_inc_ref(v_a_612_);
lean_inc(v_a_611_);
lean_inc_ref(v_a_610_);
v___x_633_ = lean_apply_8(v_k_609_, v_fvarId_607_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_633_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_633_);
lean_dec_ref(v___x_633_);
return _res;
}
}
else
{
uint8_t v_tag_634_; 
lean_dec_ref(v_k_609_);
lean_dec_ref(v_expectedType_608_);
lean_dec(v_fvarId_607_);
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_617_, v_tag_634_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded___boxed(lean_object* v_fvarId_635_, lean_object* v_expectedType_636_, lean_object* v_k_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded(v_fvarId_635_, v_expectedType_636_, v_k_637_, v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
v_res_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_645_, 0, _res.v0);
}
lean_dec(v_a_643_);
lean_dec_ref(v_a_642_);
lean_dec(v_a_641_);
lean_dec_ref(v_a_640_);
lean_dec(v_a_639_);
lean_dec_ref(v_a_638_);
return v_res_645_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(lean_object* v_arg_646_, lean_object* v_k_647_, lean_object* v_x_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateFVarImp___redArg(v_arg_646_, v_x_648_);
lean_inc(v___y_654_);
lean_inc_ref(v___y_653_);
lean_inc(v___y_652_);
lean_inc_ref(v___y_651_);
lean_inc(v___y_650_);
lean_inc_ref(v___y_649_);
v___x_657_ = lean_apply_8(v_k_647_, v___x_656_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_657_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_657_);
lean_dec_ref(v___x_657_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0___boxed(lean_object* v_arg_658_, lean_object* v_k_659_, lean_object* v_x_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
lean_object* v_res_668_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(v_arg_658_, v_k_659_, v_x_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_);
v_res_668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_668_, 0, _res.v0);
}
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
return v_res_668_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded(lean_object* v_arg_669_, lean_object* v_expectedType_670_, lean_object* v_k_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
if (!lean_is_scalar(v_arg_669_))
{
lean_object* v_fvarId_680_; lean_object* v___y_681_; uint8_t v___y_682_; 
v_fvarId_680_ = lean_ctor_get(v_arg_669_, 0);
lean_inc(v_fvarId_680_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_680_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
uint8_t v___x_683_; 
v___x_683_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_681_, v_expectedType_670_);
if (v___x_683_ == 0)
{
lean_object* v___y_684_; uint8_t v___y_685_; 
lean_inc_ref(v_expectedType_670_);
lean_inc(v_fvarId_680_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_680_, v___y_681_, v_expectedType_670_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
uint8_t v___x_686_; lean_object* v___x_687_; lean_object* v___y_688_; uint8_t v___y_689_; 
v___x_686_ = 1;
v___x_687_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_686_, v___x_687_, v_expectedType_670_, v___y_684_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
lean_object* v_fvarId_690_; lean_object* v___y_691_; uint8_t v___y_692_; 
v_fvarId_690_ = lean_ctor_get(v___y_688_, 0);
lean_inc(v_fvarId_690_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(v_arg_669_, v_k_671_, v_fvarId_690_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
if (v___y_692_ == 0)
{
lean_object* v___x_693_; uint8_t v_tag_694_; 
v___x_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_693_, 0, v___y_688_);
lean_ctor_set(v___x_693_, 1, v___y_691_);
v_tag_694_ = 0;
struct lean_results_1 _res = {v___x_693_, v_tag_694_};
return _res;
}
else
{
lean_dec(v___y_688_);
struct lean_results_1 _res = {v___y_691_, v___y_692_};
return _res;
}
}
else
{
uint8_t v_tag_695_; 
lean_dec_ref_known(v_arg_669_, 1);
lean_dec_ref(v_k_671_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_688_, v_tag_695_};
return _res;
}
}
else
{
uint8_t v_tag_696_; 
lean_dec_ref_known(v_arg_669_, 1);
lean_dec_ref(v_k_671_);
lean_dec_ref(v_expectedType_670_);
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_684_, v_tag_696_};
return _res;
}
}
else
{
lean_inc(v_fvarId_680_);
lean_dec(v___y_681_);
lean_dec_ref(v_expectedType_670_);
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(v_arg_669_, v_k_671_, v_fvarId_680_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
}
}
else
{
uint8_t v_tag_699_; 
lean_dec_ref_known(v_arg_669_, 1);
lean_dec_ref(v_k_671_);
lean_dec_ref(v_expectedType_670_);
v_tag_699_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_699_};
return _res;
}
}
else
{
lean_object* v___x_679_; 
lean_dec_ref(v_expectedType_670_);
lean_inc(v_a_677_);
lean_inc_ref(v_a_676_);
lean_inc(v_a_675_);
lean_inc_ref(v_a_674_);
lean_inc(v_a_673_);
lean_inc_ref(v_a_672_);
v___x_679_ = lean_apply_8(v_k_671_, v_arg_669_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_679_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_679_);
lean_dec_ref(v___x_679_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___boxed(lean_object* v_arg_700_, lean_object* v_expectedType_701_, lean_object* v_k_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_res_710_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded(v_arg_700_, v_expectedType_701_, v_k_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_);
v_res_710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_710_, 0, _res.v0);
}
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
lean_dec(v_a_706_);
lean_dec_ref(v_a_705_);
lean_dec(v_a_704_);
lean_dec_ref(v_a_703_);
return v_res_710_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(lean_object* v_upperBound_711_, lean_object* v_args_712_, lean_object* v_typeFromIdx_713_, lean_object* v_a_714_, lean_object* v_b_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_a_724_; uint8_t v___x_729_; 
v___x_729_ = lean_nat_dec_lt(v_a_714_, v_upperBound_711_);
if (v___x_729_ == 0)
{
uint8_t v_tag_730_; 
lean_dec(v_a_714_);
lean_dec_ref(v_typeFromIdx_713_);
v_tag_730_ = 0;
struct lean_results_1 _res = {v_b_715_, v_tag_730_};
return _res;
}
else
{
lean_object* v_fst_731_; lean_object* v_snd_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_774_; 
v_fst_731_ = lean_ctor_get(v_b_715_, 0);
v_snd_732_ = lean_ctor_get(v_b_715_, 1);
v_isSharedCheck_774_ = !lean_is_exclusive(v_b_715_);
if (v_isSharedCheck_774_ == 0)
{
v___x_734_ = v_b_715_;
v_isShared_735_ = v_isSharedCheck_774_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_snd_732_);
lean_inc(v_fst_731_);
lean_dec(v_b_715_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_774_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
lean_object* v___x_736_; 
v___x_736_ = lean_array_fget(v_args_712_, v_a_714_);
if (!lean_is_scalar(v___x_736_))
{
lean_object* v_fvarId_741_; lean_object* v___x_742_; lean_object* v___y_743_; uint8_t v___y_744_; 
v_fvarId_741_ = lean_ctor_get(v___x_736_, 0);
lean_inc_ref(v_typeFromIdx_713_);
lean_inc(v_a_714_);
v___x_742_ = lean_apply_1(v_typeFromIdx_713_, v_a_714_);
lean_inc(v_fvarId_741_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_741_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
uint8_t v___x_745_; 
v___x_745_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_743_, v___x_742_);
if (v___x_745_ == 0)
{
lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_767_; 
lean_inc(v_fvarId_741_);
v_isSharedCheck_767_ = !lean_is_exclusive(v___x_736_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; 
v_unused_768_ = lean_ctor_get(v___x_736_, 0);
lean_dec(v_unused_768_);
v___x_747_ = v___x_736_;
v_isShared_748_ = v_isSharedCheck_767_;
goto v_resetjp_746_;
}
else
{
lean_dec(v___x_736_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_767_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___y_749_; uint8_t v___y_750_; 
lean_inc_ref(v___x_742_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_741_, v___y_743_, v___x_742_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
if (v___y_750_ == 0)
{
uint8_t v___x_751_; lean_object* v___x_752_; lean_object* v___y_753_; uint8_t v___y_754_; 
v___x_751_ = 1;
v___x_752_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_751_, v___x_752_, v___x_742_, v___y_749_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
v___y_753_ = _res.v0;
v___y_754_ = _res.v1;
}
if (v___y_754_ == 0)
{
lean_object* v_fvarId_755_; lean_object* v___x_757_; 
v_fvarId_755_ = lean_ctor_get(v___y_753_, 0);
lean_inc(v_fvarId_755_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 0, v_fvarId_755_);
v___x_757_ = v___x_747_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_fvarId_755_);
v___x_757_ = v_reuseFailAlloc_764_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_762_; 
v___x_758_ = lean_array_push(v_fst_731_, v___x_757_);
v___x_759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_759_, 0, v___y_753_);
v___x_760_ = lean_array_push(v_snd_732_, v___x_759_);
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 1, v___x_760_);
lean_ctor_set(v___x_734_, 0, v___x_758_);
v___x_762_ = v___x_734_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v___x_760_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
v_a_724_ = v___x_762_;
goto v___jp_723_;
}
}
}
else
{
uint8_t v_tag_765_; 
lean_del_object(v___x_747_);
lean_del_object(v___x_734_);
lean_dec(v_snd_732_);
lean_dec(v_fst_731_);
lean_dec(v_a_714_);
lean_dec_ref(v_typeFromIdx_713_);
v_tag_765_ = 1;
struct lean_results_1 _res = {v___y_753_, v_tag_765_};
return _res;
}
}
else
{
uint8_t v_tag_766_; 
lean_del_object(v___x_747_);
lean_dec_ref(v___x_742_);
lean_del_object(v___x_734_);
lean_dec(v_snd_732_);
lean_dec(v_fst_731_);
lean_dec(v_a_714_);
lean_dec_ref(v_typeFromIdx_713_);
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_749_, v_tag_766_};
return _res;
}
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_771_; 
lean_dec(v___y_743_);
lean_dec_ref(v___x_742_);
v___x_769_ = lean_array_push(v_fst_731_, v___x_736_);
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 0, v___x_769_);
v___x_771_ = v___x_734_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_769_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_snd_732_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
v_a_724_ = v___x_771_;
goto v___jp_723_;
}
}
}
else
{
uint8_t v_tag_773_; 
lean_dec_ref(v___x_742_);
lean_dec_ref_known(v___x_736_, 1);
lean_del_object(v___x_734_);
lean_dec(v_snd_732_);
lean_dec(v_fst_731_);
lean_dec(v_a_714_);
lean_dec_ref(v_typeFromIdx_713_);
v_tag_773_ = 1;
struct lean_results_1 _res = {v___y_743_, v_tag_773_};
return _res;
}
}
else
{
lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_737_ = lean_array_push(v_fst_731_, v___x_736_);
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 0, v___x_737_);
v___x_739_ = v___x_734_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_737_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_snd_732_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
v_a_724_ = v___x_739_;
goto v___jp_723_;
}
}
}
}
v___jp_723_:
{
lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_725_ = lean_unsigned_to_nat(1u);
v___x_726_ = lean_nat_add(v_a_714_, v___x_725_);
lean_dec(v_a_714_);
v_a_714_ = v___x_726_;
v_b_715_ = v_a_724_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg___boxed(lean_object* v_upperBound_775_, lean_object* v_args_776_, lean_object* v_typeFromIdx_777_, lean_object* v_a_778_, lean_object* v_b_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v_res_787_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(v_upperBound_775_, v_args_776_, v_typeFromIdx_777_, v_a_778_, v_b_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
v_res_787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_787_, 0, _res.v0);
}
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec_ref(v_args_776_);
lean_dec(v_upperBound_775_);
return v_res_787_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(lean_object* v_args_788_, lean_object* v_typeFromIdx_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
lean_object* v___x_797_; lean_object* v_newArgs_798_; lean_object* v___x_799_; lean_object* v_casters_800_; lean_object* v___x_801_; lean_object* v___y_802_; uint8_t v___y_803_; 
v___x_797_ = lean_array_get_size(v_args_788_);
v_newArgs_798_ = lean_mk_empty_array_with_capacity(v___x_797_);
v___x_799_ = lean_unsigned_to_nat(0u);
v_casters_800_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0));
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v_newArgs_798_);
lean_ctor_set(v___x_801_, 1, v_casters_800_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(v___x_797_, v_args_788_, v_typeFromIdx_789_, v___x_799_, v___x_801_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
if (v___y_803_ == 0)
{
lean_object* v_fst_804_; lean_object* v_snd_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_813_; 
v_fst_804_ = lean_ctor_get(v___y_802_, 0);
v_snd_805_ = lean_ctor_get(v___y_802_, 1);
v_isSharedCheck_813_ = !lean_is_exclusive(v___y_802_);
if (v_isSharedCheck_813_ == 0)
{
v___x_807_ = v___y_802_;
v_isShared_808_ = v_isSharedCheck_813_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_snd_805_);
lean_inc(v_fst_804_);
lean_dec(v___y_802_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_813_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_810_; 
if (v_isShared_808_ == 0)
{
v___x_810_ = v___x_807_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_fst_804_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_snd_805_);
v___x_810_ = v_reuseFailAlloc_812_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
uint8_t v_tag_811_; 
v_tag_811_ = 0;
struct lean_results_1 _res = {v___x_810_, v_tag_811_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_802_, v___y_803_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux___boxed(lean_object* v_args_814_, lean_object* v_typeFromIdx_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_814_, v_typeFromIdx_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
lean_dec(v_a_817_);
lean_dec_ref(v_a_816_);
lean_dec_ref(v_args_814_);
return v_res_823_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0(lean_object* v_upperBound_824_, lean_object* v_args_825_, lean_object* v_typeFromIdx_826_, lean_object* v_inst_827_, lean_object* v_R_828_, lean_object* v_a_829_, lean_object* v_b_830_, lean_object* v_c_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(v_upperBound_824_, v_args_825_, v_typeFromIdx_826_, v_a_829_, v_b_830_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___boxed(lean_object* v_upperBound_841_, lean_object* v_args_842_, lean_object* v_typeFromIdx_843_, lean_object* v_inst_844_, lean_object* v_R_845_, lean_object* v_a_846_, lean_object* v_b_847_, lean_object* v_c_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
lean_object* v_res_856_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0(v_upperBound_841_, v_args_842_, v_typeFromIdx_843_, v_inst_844_, v_R_845_, v_a_846_, v_b_847_, v_c_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
v_res_856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_856_, 0, _res.v0);
}
lean_dec(v___y_854_);
lean_dec_ref(v___y_853_);
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec_ref(v_args_842_);
lean_dec(v_upperBound_841_);
return v_res_856_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0(void){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0(lean_object* v_ps_858_, lean_object* v_i_859_){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v_type_862_; 
v___x_860_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0);
v___x_861_ = lean_array_get_borrowed(v___x_860_, v_ps_858_, v_i_859_);
v_type_862_ = lean_ctor_get(v___x_861_, 2);
lean_inc_ref(v_type_862_);
return v_type_862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___boxed(lean_object* v_ps_863_, lean_object* v_i_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0(v_ps_863_, v_i_864_);
lean_dec(v_i_864_);
lean_dec_ref(v_ps_863_);
return v_res_865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded(lean_object* v_args_866_, lean_object* v_ps_867_, lean_object* v_k_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v___f_876_; lean_object* v___y_877_; uint8_t v___y_878_; 
v___f_876_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___boxed), 2, 1);
lean_closure_set(v___f_876_, 0, v_ps_867_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_866_, v___f_876_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
if (v___y_878_ == 0)
{
lean_object* v_fst_879_; lean_object* v_snd_880_; lean_object* v___x_881_; 
v_fst_879_ = lean_ctor_get(v___y_877_, 0);
lean_inc(v_fst_879_);
v_snd_880_ = lean_ctor_get(v___y_877_, 1);
lean_inc(v_snd_880_);
lean_dec(v___y_877_);
lean_inc(v_a_874_);
lean_inc_ref(v_a_873_);
lean_inc(v_a_872_);
lean_inc_ref(v_a_871_);
lean_inc(v_a_870_);
lean_inc_ref(v_a_869_);
v___x_881_ = lean_apply_8(v_k_868_, v_fst_879_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, lean_box(0));
if (lean_ptr_tag(v___x_881_) == 0)
{
lean_object* v_a_882_; lean_object* v___x_883_; uint8_t v_tag_884_; 
v_a_882_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_a_882_);
lean_dec_ref_known(v___x_881_, 1);
v___x_883_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_880_, v_a_882_);
lean_dec(v_snd_880_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_883_, v_tag_884_};
return _res;
}
else
{
lean_dec(v_snd_880_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_881_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_881_);
lean_dec_ref(v___x_881_);
return _res;
}
}
else
{
uint8_t v_tag_885_; 
lean_dec_ref(v_k_868_);
v_tag_885_ = 1;
struct lean_results_1 _res = {v___y_877_, v_tag_885_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___boxed(lean_object* v_args_886_, lean_object* v_ps_887_, lean_object* v_k_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_){
_start:
{
lean_object* v_res_896_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded(v_args_886_, v_ps_887_, v_k_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v_a_894_);
lean_dec_ref(v_a_893_);
lean_dec(v_a_892_);
lean_dec_ref(v_a_891_);
lean_dec(v_a_890_);
lean_dec_ref(v_a_889_);
lean_dec_ref(v_args_886_);
return v_res_896_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2(void){
_start:
{
lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_900_ = lean_box(0);
v___x_901_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__1));
v___x_902_ = l_Lean_Expr_const___override(v___x_901_, v___x_900_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0(lean_object* v_x_903_){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2);
return v___x_904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___boxed(lean_object* v_x_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0(v_x_905_);
lean_dec(v_x_905_);
return v_res_906_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded(lean_object* v_args_908_, lean_object* v_k_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_){
_start:
{
lean_object* v___f_917_; lean_object* v___y_918_; uint8_t v___y_919_; 
v___f_917_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_908_, v___f_917_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
if (v___y_919_ == 0)
{
lean_object* v_fst_920_; lean_object* v_snd_921_; lean_object* v___x_922_; 
v_fst_920_ = lean_ctor_get(v___y_918_, 0);
lean_inc(v_fst_920_);
v_snd_921_ = lean_ctor_get(v___y_918_, 1);
lean_inc(v_snd_921_);
lean_dec(v___y_918_);
lean_inc(v_a_915_);
lean_inc_ref(v_a_914_);
lean_inc(v_a_913_);
lean_inc_ref(v_a_912_);
lean_inc(v_a_911_);
lean_inc_ref(v_a_910_);
v___x_922_ = lean_apply_8(v_k_909_, v_fst_920_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, lean_box(0));
if (lean_ptr_tag(v___x_922_) == 0)
{
lean_object* v_a_923_; lean_object* v___x_924_; uint8_t v_tag_925_; 
v_a_923_ = lean_ctor_get(v___x_922_, 0);
lean_inc(v_a_923_);
lean_dec_ref_known(v___x_922_, 1);
v___x_924_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_921_, v_a_923_);
lean_dec(v_snd_921_);
v_tag_925_ = 0;
struct lean_results_1 _res = {v___x_924_, v_tag_925_};
return _res;
}
else
{
lean_dec(v_snd_921_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_922_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_922_);
lean_dec_ref(v___x_922_);
return _res;
}
}
else
{
uint8_t v_tag_926_; 
lean_dec_ref(v_k_909_);
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_918_, v_tag_926_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___boxed(lean_object* v_args_927_, lean_object* v_k_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_res_936_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded(v_args_927_, v_k_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec_ref(v_args_927_);
return v_res_936_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0(void){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(lean_object* v_msg_938_){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0);
v___x_940_ = lean_panic_fn_borrowed(v___x_939_, v_msg_938_);
return v___x_940_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_944_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_945_ = lean_unsigned_to_nat(9u);
v___x_946_ = lean_unsigned_to_nat(649u);
v___x_947_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__1));
v___x_948_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__0));
v___x_949_ = l_mkPanicMessageWithDecl(v___x_948_, v___x_947_, v___x_946_, v___x_945_, v___x_944_);
return v___x_949_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(lean_object* v_code_950_, lean_object* v_decl_951_, lean_object* v_k_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_){
_start:
{
lean_object* v_type_958_; lean_object* v_value_959_; uint8_t v___x_960_; 
v_type_958_ = lean_ctor_get(v_decl_951_, 2);
v_value_959_ = lean_ctor_get(v_decl_951_, 3);
v___x_960_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_958_);
if (v___x_960_ == 0)
{
if (lean_ptr_tag(v_code_950_) == 0)
{
lean_object* v_decl_961_; lean_object* v_k_962_; size_t v___x_963_; size_t v___x_964_; uint8_t v___x_965_; 
v_decl_961_ = lean_ctor_get(v_code_950_, 0);
v_k_962_ = lean_ctor_get(v_code_950_, 1);
v___x_963_ = lean_ptr_addr(v_k_962_);
v___x_964_ = lean_ptr_addr(v_k_952_);
v___x_965_ = lean_usize_dec_eq(v___x_963_, v___x_964_);
if (v___x_965_ == 0)
{
lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_973_; 
v_isSharedCheck_973_ = !lean_is_exclusive(v_code_950_);
if (v_isSharedCheck_973_ == 0)
{
lean_object* v_unused_974_; lean_object* v_unused_975_; 
v_unused_974_ = lean_ctor_get(v_code_950_, 1);
lean_dec(v_unused_974_);
v_unused_975_ = lean_ctor_get(v_code_950_, 0);
lean_dec(v_unused_975_);
v___x_967_ = v_code_950_;
v_isShared_968_ = v_isSharedCheck_973_;
goto v_resetjp_966_;
}
else
{
lean_dec(v_code_950_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_973_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_970_; 
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 1, v_k_952_);
lean_ctor_set(v___x_967_, 0, v_decl_951_);
v___x_970_ = v___x_967_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_decl_951_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v_k_952_);
v___x_970_ = v_reuseFailAlloc_972_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
uint8_t v_tag_971_; 
v_tag_971_ = 0;
struct lean_results_1 _res = {v___x_970_, v_tag_971_};
return _res;
}
}
}
else
{
size_t v___x_976_; size_t v___x_977_; uint8_t v___x_978_; 
v___x_976_ = lean_ptr_addr(v_decl_961_);
v___x_977_ = lean_ptr_addr(v_decl_951_);
v___x_978_ = lean_usize_dec_eq(v___x_976_, v___x_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_986_; 
v_isSharedCheck_986_ = !lean_is_exclusive(v_code_950_);
if (v_isSharedCheck_986_ == 0)
{
lean_object* v_unused_987_; lean_object* v_unused_988_; 
v_unused_987_ = lean_ctor_get(v_code_950_, 1);
lean_dec(v_unused_987_);
v_unused_988_ = lean_ctor_get(v_code_950_, 0);
lean_dec(v_unused_988_);
v___x_980_ = v_code_950_;
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
else
{
lean_dec(v_code_950_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 1, v_k_952_);
lean_ctor_set(v___x_980_, 0, v_decl_951_);
v___x_983_ = v___x_980_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_decl_951_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_k_952_);
v___x_983_ = v_reuseFailAlloc_985_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
uint8_t v_tag_984_; 
v_tag_984_ = 0;
struct lean_results_1 _res = {v___x_983_, v_tag_984_};
return _res;
}
}
}
else
{
uint8_t v_tag_989_; 
lean_dec_ref(v_k_952_);
lean_dec_ref(v_decl_951_);
v_tag_989_ = 0;
struct lean_results_1 _res = {v_code_950_, v_tag_989_};
return _res;
}
}
}
else
{
lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v_tag_992_; 
lean_dec_ref(v_k_952_);
lean_dec_ref(v_decl_951_);
lean_dec_ref(v_code_950_);
v___x_990_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_991_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_990_);
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
}
else
{
uint8_t v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___y_996_; uint8_t v___y_997_; 
lean_dec_ref(v_code_950_);
v___x_993_ = 1;
v___x_994_ = lean_box(0);
v___x_995_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2);
lean_inc(v_value_959_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_993_, v___x_994_, v___x_995_, v_value_959_, v_a_953_, v_a_954_, v_a_955_, v_a_956_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
if (v___y_997_ == 0)
{
lean_object* v_fvarId_998_; lean_object* v___x_999_; lean_object* v___y_1000_; uint8_t v___y_1001_; 
v_fvarId_998_ = lean_ctor_get(v___y_996_, 0);
lean_inc(v_fvarId_998_);
v___x_999_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v___x_999_, 0, v_fvarId_998_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_993_, v_decl_951_, v___x_999_, v_a_954_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
if (v___y_1001_ == 0)
{
lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v_tag_1004_; 
v___x_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___y_1000_);
lean_ctor_set(v___x_1002_, 1, v_k_952_);
v___x_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___y_996_);
lean_ctor_set(v___x_1003_, 1, v___x_1002_);
v_tag_1004_ = 0;
struct lean_results_1 _res = {v___x_1003_, v_tag_1004_};
return _res;
}
else
{
uint8_t v_tag_1005_; 
lean_dec(v___y_996_);
lean_dec_ref(v_k_952_);
v_tag_1005_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1005_};
return _res;
}
}
else
{
uint8_t v_tag_1006_; 
lean_dec_ref(v_k_952_);
lean_dec_ref(v_decl_951_);
v_tag_1006_ = 1;
struct lean_results_1 _res = {v___y_996_, v_tag_1006_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___boxed(lean_object* v_code_1007_, lean_object* v_decl_1008_, lean_object* v_k_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v_res_1015_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(v_code_1007_, v_decl_1008_, v_k_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_);
v_res_1015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1015_, 0, _res.v0);
}
lean_dec(v_a_1013_);
lean_dec_ref(v_a_1012_);
lean_dec(v_a_1011_);
lean_dec_ref(v_a_1010_);
return v_res_1015_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded(lean_object* v_code_1016_, lean_object* v_decl_1017_, lean_object* v_k_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(v_code_1016_, v_decl_1017_, v_k_1018_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___boxed(lean_object* v_code_1028_, lean_object* v_decl_1029_, lean_object* v_k_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded(v_code_1028_, v_decl_1029_, v_k_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec(v_a_1034_);
lean_dec_ref(v_a_1033_);
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(lean_object* v_code_1039_, lean_object* v_decl_1040_, lean_object* v_expType_1041_, lean_object* v_k_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v_type_1050_; lean_object* v_value_1051_; uint8_t v___x_1052_; 
v_type_1050_ = lean_ctor_get(v_decl_1040_, 2);
v_value_1051_ = lean_ctor_get(v_decl_1040_, 3);
v___x_1052_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v_type_1050_, v_expType_1041_);
if (v___x_1052_ == 0)
{
lean_object* v_boxedTy_1053_; uint8_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___y_1056_; uint8_t v___y_1057_; 
lean_dec_ref(v_code_1039_);
v_boxedTy_1053_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_1050_);
v___x_1054_ = 1;
v___x_1055_ = lean_box(0);
lean_inc(v_value_1051_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1054_, v___x_1055_, v_boxedTy_1053_, v_value_1051_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
if (v___y_1057_ == 0)
{
lean_object* v_fvarId_1058_; lean_object* v_type_1059_; lean_object* v___y_1060_; uint8_t v___y_1061_; 
v_fvarId_1058_ = lean_ctor_get(v___y_1056_, 0);
v_type_1059_ = lean_ctor_get(v___y_1056_, 2);
lean_inc_ref(v_type_1050_);
lean_inc_ref(v_type_1059_);
lean_inc(v_fvarId_1058_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_1058_, v_type_1059_, v_type_1050_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_);
v___y_1060_ = _res.v0;
v___y_1061_ = _res.v1;
}
if (v___y_1061_ == 0)
{
lean_object* v___y_1062_; uint8_t v___y_1063_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1054_, v_decl_1040_, v___y_1060_, v_a_1046_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v_tag_1066_; 
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___y_1062_);
lean_ctor_set(v___x_1064_, 1, v_k_1042_);
v___x_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1065_, 0, v___y_1056_);
lean_ctor_set(v___x_1065_, 1, v___x_1064_);
v_tag_1066_ = 0;
struct lean_results_1 _res = {v___x_1065_, v_tag_1066_};
return _res;
}
else
{
uint8_t v_tag_1067_; 
lean_dec(v___y_1056_);
lean_dec_ref(v_k_1042_);
v_tag_1067_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1067_};
return _res;
}
}
else
{
uint8_t v_tag_1068_; 
lean_dec(v___y_1056_);
lean_dec_ref(v_k_1042_);
lean_dec_ref(v_decl_1040_);
v_tag_1068_ = 1;
struct lean_results_1 _res = {v___y_1060_, v_tag_1068_};
return _res;
}
}
else
{
uint8_t v_tag_1069_; 
lean_dec_ref(v_k_1042_);
lean_dec_ref(v_decl_1040_);
v_tag_1069_ = 1;
struct lean_results_1 _res = {v___y_1056_, v_tag_1069_};
return _res;
}
}
else
{
if (lean_ptr_tag(v_code_1039_) == 0)
{
lean_object* v_decl_1070_; lean_object* v_k_1071_; size_t v___x_1072_; size_t v___x_1073_; uint8_t v___x_1074_; 
v_decl_1070_ = lean_ctor_get(v_code_1039_, 0);
v_k_1071_ = lean_ctor_get(v_code_1039_, 1);
v___x_1072_ = lean_ptr_addr(v_k_1071_);
v___x_1073_ = lean_ptr_addr(v_k_1042_);
v___x_1074_ = lean_usize_dec_eq(v___x_1072_, v___x_1073_);
if (v___x_1074_ == 0)
{
lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1082_; 
v_isSharedCheck_1082_ = !lean_is_exclusive(v_code_1039_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; lean_object* v_unused_1084_; 
v_unused_1083_ = lean_ctor_get(v_code_1039_, 1);
lean_dec(v_unused_1083_);
v_unused_1084_ = lean_ctor_get(v_code_1039_, 0);
lean_dec(v_unused_1084_);
v___x_1076_ = v_code_1039_;
v_isShared_1077_ = v_isSharedCheck_1082_;
goto v_resetjp_1075_;
}
else
{
lean_dec(v_code_1039_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1082_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1079_; 
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 1, v_k_1042_);
lean_ctor_set(v___x_1076_, 0, v_decl_1040_);
v___x_1079_ = v___x_1076_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v_decl_1040_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_k_1042_);
v___x_1079_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
uint8_t v_tag_1080_; 
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___x_1079_, v_tag_1080_};
return _res;
}
}
}
else
{
size_t v___x_1085_; size_t v___x_1086_; uint8_t v___x_1087_; 
v___x_1085_ = lean_ptr_addr(v_decl_1070_);
v___x_1086_ = lean_ptr_addr(v_decl_1040_);
v___x_1087_ = lean_usize_dec_eq(v___x_1085_, v___x_1086_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1095_; 
v_isSharedCheck_1095_ = !lean_is_exclusive(v_code_1039_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; lean_object* v_unused_1097_; 
v_unused_1096_ = lean_ctor_get(v_code_1039_, 1);
lean_dec(v_unused_1096_);
v_unused_1097_ = lean_ctor_get(v_code_1039_, 0);
lean_dec(v_unused_1097_);
v___x_1089_ = v_code_1039_;
v_isShared_1090_ = v_isSharedCheck_1095_;
goto v_resetjp_1088_;
}
else
{
lean_dec(v_code_1039_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1095_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1092_; 
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 1, v_k_1042_);
lean_ctor_set(v___x_1089_, 0, v_decl_1040_);
v___x_1092_ = v___x_1089_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_decl_1040_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_k_1042_);
v___x_1092_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
uint8_t v_tag_1093_; 
v_tag_1093_ = 0;
struct lean_results_1 _res = {v___x_1092_, v_tag_1093_};
return _res;
}
}
}
else
{
uint8_t v_tag_1098_; 
lean_dec_ref(v_k_1042_);
lean_dec_ref(v_decl_1040_);
v_tag_1098_ = 0;
struct lean_results_1 _res = {v_code_1039_, v_tag_1098_};
return _res;
}
}
}
else
{
lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v_tag_1101_; 
lean_dec_ref(v_k_1042_);
lean_dec_ref(v_decl_1040_);
lean_dec_ref(v_code_1039_);
v___x_1099_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1100_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1099_);
v_tag_1101_ = 0;
struct lean_results_1 _res = {v___x_1100_, v_tag_1101_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded___boxed(lean_object* v_code_1102_, lean_object* v_decl_1103_, lean_object* v_expType_1104_, lean_object* v_k_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_){
_start:
{
lean_object* v_res_1113_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(v_code_1102_, v_decl_1103_, v_expType_1104_, v_k_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_, v_a_1110_, v_a_1111_);
v_res_1113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1113_, 0, _res.v0);
}
lean_dec(v_a_1111_);
lean_dec_ref(v_a_1110_);
lean_dec(v_a_1109_);
lean_dec_ref(v_a_1108_);
lean_dec(v_a_1107_);
lean_dec_ref(v_a_1106_);
lean_dec_ref(v_expType_1104_);
return v_res_1113_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1114_; 
v___x_1114_ = l_instMonadEIO___redArg();
return v___x_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(lean_object* v_msg_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v_toApplicative_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1192_; 
v___x_1127_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0);
v___x_1128_ = l_StateRefT_x27_instMonad___redArg(v___x_1127_);
v_toApplicative_1129_ = lean_ctor_get(v___x_1128_, 0);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1192_ == 0)
{
lean_object* v_unused_1193_; 
v_unused_1193_ = lean_ctor_get(v___x_1128_, 1);
lean_dec(v_unused_1193_);
v___x_1131_ = v___x_1128_;
v_isShared_1132_ = v_isSharedCheck_1192_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_toApplicative_1129_);
lean_dec(v___x_1128_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1192_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v_toFunctor_1133_; lean_object* v_toSeq_1134_; lean_object* v_toSeqLeft_1135_; lean_object* v_toSeqRight_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1190_; 
v_toFunctor_1133_ = lean_ctor_get(v_toApplicative_1129_, 0);
v_toSeq_1134_ = lean_ctor_get(v_toApplicative_1129_, 2);
v_toSeqLeft_1135_ = lean_ctor_get(v_toApplicative_1129_, 3);
v_toSeqRight_1136_ = lean_ctor_get(v_toApplicative_1129_, 4);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_toApplicative_1129_);
if (v_isSharedCheck_1190_ == 0)
{
lean_object* v_unused_1191_; 
v_unused_1191_ = lean_ctor_get(v_toApplicative_1129_, 1);
lean_dec(v_unused_1191_);
v___x_1138_ = v_toApplicative_1129_;
v_isShared_1139_ = v_isSharedCheck_1190_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_toSeqRight_1136_);
lean_inc(v_toSeqLeft_1135_);
lean_inc(v_toSeq_1134_);
lean_inc(v_toFunctor_1133_);
lean_dec(v_toApplicative_1129_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1190_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___f_1140_; lean_object* v___f_1141_; lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___x_1144_; lean_object* v___f_1145_; lean_object* v___f_1146_; lean_object* v___f_1147_; lean_object* v___x_1149_; 
v___f_1140_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1));
v___f_1141_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1133_);
v___f_1142_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1142_, 0, v_toFunctor_1133_);
v___f_1143_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1143_, 0, v_toFunctor_1133_);
v___x_1144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___f_1142_);
lean_ctor_set(v___x_1144_, 1, v___f_1143_);
v___f_1145_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1145_, 0, v_toSeqRight_1136_);
v___f_1146_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1146_, 0, v_toSeqLeft_1135_);
v___f_1147_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1147_, 0, v_toSeq_1134_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 4, v___f_1145_);
lean_ctor_set(v___x_1138_, 3, v___f_1146_);
lean_ctor_set(v___x_1138_, 2, v___f_1147_);
lean_ctor_set(v___x_1138_, 1, v___f_1140_);
lean_ctor_set(v___x_1138_, 0, v___x_1144_);
v___x_1149_ = v___x_1138_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v___x_1144_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v___f_1140_);
lean_ctor_set(v_reuseFailAlloc_1189_, 2, v___f_1147_);
lean_ctor_set(v_reuseFailAlloc_1189_, 3, v___f_1146_);
lean_ctor_set(v_reuseFailAlloc_1189_, 4, v___f_1145_);
v___x_1149_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
lean_object* v___x_1151_; 
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 1, v___f_1141_);
lean_ctor_set(v___x_1131_, 0, v___x_1149_);
v___x_1151_ = v___x_1131_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1149_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v___f_1141_);
v___x_1151_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
lean_object* v___x_1152_; lean_object* v_toApplicative_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1186_; 
v___x_1152_ = l_StateRefT_x27_instMonad___redArg(v___x_1151_);
v_toApplicative_1153_ = lean_ctor_get(v___x_1152_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; 
v_unused_1187_ = lean_ctor_get(v___x_1152_, 1);
lean_dec(v_unused_1187_);
v___x_1155_ = v___x_1152_;
v_isShared_1156_ = v_isSharedCheck_1186_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_toApplicative_1153_);
lean_dec(v___x_1152_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1186_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v_toFunctor_1157_; lean_object* v_toSeq_1158_; lean_object* v_toSeqLeft_1159_; lean_object* v_toSeqRight_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1184_; 
v_toFunctor_1157_ = lean_ctor_get(v_toApplicative_1153_, 0);
v_toSeq_1158_ = lean_ctor_get(v_toApplicative_1153_, 2);
v_toSeqLeft_1159_ = lean_ctor_get(v_toApplicative_1153_, 3);
v_toSeqRight_1160_ = lean_ctor_get(v_toApplicative_1153_, 4);
v_isSharedCheck_1184_ = !lean_is_exclusive(v_toApplicative_1153_);
if (v_isSharedCheck_1184_ == 0)
{
lean_object* v_unused_1185_; 
v_unused_1185_ = lean_ctor_get(v_toApplicative_1153_, 1);
lean_dec(v_unused_1185_);
v___x_1162_ = v_toApplicative_1153_;
v_isShared_1163_ = v_isSharedCheck_1184_;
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
v_isShared_1163_ = v_isSharedCheck_1184_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___f_1164_; lean_object* v___f_1165_; lean_object* v___f_1166_; lean_object* v___f_1167_; lean_object* v___x_1168_; lean_object* v___f_1169_; lean_object* v___f_1170_; lean_object* v___f_1171_; lean_object* v___x_1173_; 
v___f_1164_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3));
v___f_1165_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4));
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
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1168_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v___f_1164_);
lean_ctor_set(v_reuseFailAlloc_1183_, 2, v___f_1171_);
lean_ctor_set(v_reuseFailAlloc_1183_, 3, v___f_1170_);
lean_ctor_set(v_reuseFailAlloc_1183_, 4, v___f_1169_);
v___x_1173_ = v_reuseFailAlloc_1183_;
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
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v___x_1173_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v___f_1165_);
v___x_1175_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___f_1179_; lean_object* v___x_1667__overap_1180_; lean_object* v___x_1181_; 
v___x_1176_ = l_StateRefT_x27_instMonad___redArg(v___x_1175_);
v___x_1177_ = l_Lean_instInhabitedExpr;
v___x_1178_ = l_instInhabitedOfMonad___redArg(v___x_1176_, v___x_1177_);
v___f_1179_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1179_, 0, v___x_1178_);
v___x_1667__overap_1180_ = lean_panic_fn_borrowed(v___f_1179_, v_msg_1119_);
lean_dec_ref(v___f_1179_);
lean_inc(v___y_1125_);
lean_inc_ref(v___y_1124_);
lean_inc(v___y_1123_);
lean_inc_ref(v___y_1122_);
lean_inc(v___y_1121_);
lean_inc_ref(v___y_1120_);
v___x_1181_ = lean_apply_7(v___x_1667__overap_1180_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1181_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1181_);
lean_dec_ref(v___x_1181_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___boxed(lean_object* v_msg_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_res_1202_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v_msg_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
return v_res_1202_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2(void){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1205_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1206_ = lean_unsigned_to_nat(44u);
v___x_1207_ = lean_unsigned_to_nat(327u);
v___x_1208_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1));
v___x_1209_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1210_ = l_mkPanicMessageWithDecl(v___x_1209_, v___x_1208_, v___x_1207_, v___x_1206_, v___x_1205_);
return v___x_1210_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5(void){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1214_ = lean_box(0);
v___x_1215_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__4));
v___x_1216_ = l_Lean_Expr_const___override(v___x_1215_, v___x_1214_);
return v___x_1216_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8(void){
_start:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1220_ = lean_box(0);
v___x_1221_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__7));
v___x_1222_ = l_Lean_Expr_const___override(v___x_1221_, v___x_1220_);
return v___x_1222_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11(void){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1226_ = lean_box(0);
v___x_1227_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__10));
v___x_1228_ = l_Lean_Expr_const___override(v___x_1227_, v___x_1226_);
return v___x_1228_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1229_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1230_ = lean_unsigned_to_nat(45u);
v___x_1231_ = lean_unsigned_to_nat(312u);
v___x_1232_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1));
v___x_1233_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1234_ = l_mkPanicMessageWithDecl(v___x_1233_, v___x_1232_, v___x_1231_, v___x_1230_, v___x_1229_);
return v___x_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(lean_object* v_currentType_1235_, lean_object* v_value_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_){
_start:
{
lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; 
switch(lean_obj_tag(v_value_1236_))
{
case 0:
{
lean_object* v_value_1254_; 
v_value_1254_ = lean_ctor_get(v_value_1236_, 0);
lean_inc_ref(v_value_1254_);
lean_dec_ref_known(v_value_1236_, 1);
switch(lean_ptr_tag(v_value_1254_))
{
case 0:
{
lean_object* v_val_1255_; uint8_t v___x_1256_; 
v_val_1255_ = lean_ctor_get(v_value_1254_, 0);
lean_inc(v_val_1255_);
lean_dec_ref_known(v_value_1254_, 1);
v___x_1256_ = l_Lean_Compiler_LCNF_Nat_isPossibleRef(v_val_1255_);
lean_dec(v_val_1255_);
if (v___x_1256_ == 0)
{
lean_object* v___x_1257_; uint8_t v_tag_1258_; 
lean_dec_ref(v_currentType_1235_);
v___x_1257_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5);
v_tag_1258_ = 0;
struct lean_results_1 _res = {v___x_1257_, v_tag_1258_};
return _res;
}
else
{
uint8_t v_tag_1259_; 
v_tag_1259_ = 0;
struct lean_results_1 _res = {v_currentType_1235_, v_tag_1259_};
return _res;
}
}
case 1:
{
lean_object* v___x_1260_; uint8_t v_tag_1261_; 
lean_dec_ref_known(v_value_1254_, 1);
lean_dec_ref(v_currentType_1235_);
v___x_1260_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8);
v_tag_1261_ = 0;
struct lean_results_1 _res = {v___x_1260_, v_tag_1261_};
return _res;
}
case 7:
{
lean_object* v___x_1262_; uint8_t v_tag_1263_; 
lean_dec_ref_known(v_value_1254_, 1);
lean_dec_ref(v_currentType_1235_);
v___x_1262_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___x_1262_, v_tag_1263_};
return _res;
}
default: 
{
uint8_t v_tag_1264_; 
lean_dec_ref(v_value_1254_);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v_currentType_1235_, v_tag_1264_};
return _res;
}
}
}
case 1:
{
lean_object* v___x_1265_; uint8_t v_tag_1266_; 
lean_dec_ref(v_currentType_1235_);
v___x_1265_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5);
v_tag_1266_ = 0;
struct lean_results_1 _res = {v___x_1265_, v_tag_1266_};
return _res;
}
case 5:
{
lean_object* v_i_1267_; lean_object* v___x_1268_; uint8_t v_tag_1269_; 
lean_dec_ref(v_currentType_1235_);
v_i_1267_ = lean_ctor_get(v_value_1236_, 0);
lean_inc_ref(v_i_1267_);
lean_dec_ref_known(v_value_1236_, 2);
v___x_1268_ = l_Lean_Compiler_LCNF_CtorInfo_type(v_i_1267_);
lean_dec_ref(v_i_1267_);
v_tag_1269_ = 0;
struct lean_results_1 _res = {v___x_1268_, v_tag_1269_};
return _res;
}
case 7:
{
lean_object* v___x_1270_; uint8_t v_tag_1271_; 
lean_dec_ref_known(v_value_1236_, 2);
lean_dec_ref(v_currentType_1235_);
v___x_1270_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11);
v_tag_1271_ = 0;
struct lean_results_1 _res = {v___x_1270_, v_tag_1271_};
return _res;
}
case 9:
{
lean_object* v_fn_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
lean_dec_ref(v_currentType_1235_);
v_fn_1272_ = lean_ctor_get(v_value_1236_, 0);
lean_inc(v_fn_1272_);
lean_dec_ref_known(v_value_1236_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1272_, v_a_1242_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
if (lean_obj_tag(v___y_1273_) == 1)
{
lean_object* v_val_1275_; lean_object* v_type_1276_; uint8_t v_tag_1277_; 
v_val_1275_ = lean_ctor_get(v___y_1273_, 0);
lean_inc(v_val_1275_);
lean_dec_ref_known(v___y_1273_, 1);
v_type_1276_ = lean_ctor_get(v_val_1275_, 2);
lean_inc_ref(v_type_1276_);
lean_dec(v_val_1275_);
v_tag_1277_ = 0;
struct lean_results_1 _res = {v_type_1276_, v_tag_1277_};
return _res;
}
else
{
lean_object* v___x_1278_; 
lean_dec(v___y_1273_);
v___x_1278_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v___x_1278_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
}
}
else
{
uint8_t v_tag_1281_; 
v_tag_1281_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1281_};
return _res;
}
}
case 10:
{
lean_object* v___x_1282_; uint8_t v_tag_1283_; 
lean_dec_ref_known(v_value_1236_, 2);
lean_dec_ref(v_currentType_1235_);
v___x_1282_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8);
v_tag_1283_ = 0;
struct lean_results_1 _res = {v___x_1282_, v_tag_1283_};
return _res;
}
case 13:
{
lean_object* v___x_1284_; 
lean_dec_ref_known(v_value_1236_, 2);
lean_dec_ref(v_currentType_1235_);
v___x_1284_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v___x_1284_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
}
case 14:
{
lean_dec_ref_known(v_value_1236_, 1);
lean_dec_ref(v_currentType_1235_);
v___y_1245_ = v_a_1237_;
v___y_1246_ = v_a_1238_;
v___y_1247_ = v_a_1239_;
v___y_1248_ = v_a_1240_;
v___y_1249_ = v_a_1241_;
v___y_1250_ = v_a_1242_;
goto v___jp_1244_;
}
case 15:
{
lean_dec_ref_known(v_value_1236_, 1);
lean_dec_ref(v_currentType_1235_);
v___y_1245_ = v_a_1237_;
v___y_1246_ = v_a_1238_;
v___y_1247_ = v_a_1239_;
v___y_1248_ = v_a_1240_;
v___y_1249_ = v_a_1241_;
v___y_1250_ = v_a_1242_;
goto v___jp_1244_;
}
default: 
{
uint8_t v_tag_1287_; 
lean_dec(v_value_1236_);
v_tag_1287_ = 0;
struct lean_results_1 _res = {v_currentType_1235_, v_tag_1287_};
return _res;
}
}
v___jp_1244_:
{
lean_object* v___x_1251_; 
v___x_1251_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v___x_1251_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___boxed(lean_object* v_currentType_1288_, lean_object* v_value_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v_res_1297_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(v_currentType_1288_, v_value_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v_a_1295_);
lean_dec_ref(v_a_1294_);
lean_dec(v_a_1293_);
lean_dec_ref(v_a_1292_);
lean_dec(v_a_1291_);
lean_dec_ref(v_a_1290_);
return v_res_1297_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(lean_object* v_msg_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v_toApplicative_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1371_; 
v___x_1306_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0);
v___x_1307_ = l_StateRefT_x27_instMonad___redArg(v___x_1306_);
v_toApplicative_1308_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1371_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1371_ == 0)
{
lean_object* v_unused_1372_; 
v_unused_1372_ = lean_ctor_get(v___x_1307_, 1);
lean_dec(v_unused_1372_);
v___x_1310_ = v___x_1307_;
v_isShared_1311_ = v_isSharedCheck_1371_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_toApplicative_1308_);
lean_dec(v___x_1307_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1371_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_toFunctor_1312_; lean_object* v_toSeq_1313_; lean_object* v_toSeqLeft_1314_; lean_object* v_toSeqRight_1315_; lean_object* v___x_1317_; uint8_t v_isShared_1318_; uint8_t v_isSharedCheck_1369_; 
v_toFunctor_1312_ = lean_ctor_get(v_toApplicative_1308_, 0);
v_toSeq_1313_ = lean_ctor_get(v_toApplicative_1308_, 2);
v_toSeqLeft_1314_ = lean_ctor_get(v_toApplicative_1308_, 3);
v_toSeqRight_1315_ = lean_ctor_get(v_toApplicative_1308_, 4);
v_isSharedCheck_1369_ = !lean_is_exclusive(v_toApplicative_1308_);
if (v_isSharedCheck_1369_ == 0)
{
lean_object* v_unused_1370_; 
v_unused_1370_ = lean_ctor_get(v_toApplicative_1308_, 1);
lean_dec(v_unused_1370_);
v___x_1317_ = v_toApplicative_1308_;
v_isShared_1318_ = v_isSharedCheck_1369_;
goto v_resetjp_1316_;
}
else
{
lean_inc(v_toSeqRight_1315_);
lean_inc(v_toSeqLeft_1314_);
lean_inc(v_toSeq_1313_);
lean_inc(v_toFunctor_1312_);
lean_dec(v_toApplicative_1308_);
v___x_1317_ = lean_box(0);
v_isShared_1318_ = v_isSharedCheck_1369_;
goto v_resetjp_1316_;
}
v_resetjp_1316_:
{
lean_object* v___f_1319_; lean_object* v___f_1320_; lean_object* v___f_1321_; lean_object* v___f_1322_; lean_object* v___x_1323_; lean_object* v___f_1324_; lean_object* v___f_1325_; lean_object* v___f_1326_; lean_object* v___x_1328_; 
v___f_1319_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1));
v___f_1320_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1312_);
v___f_1321_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1321_, 0, v_toFunctor_1312_);
v___f_1322_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1322_, 0, v_toFunctor_1312_);
v___x_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___f_1321_);
lean_ctor_set(v___x_1323_, 1, v___f_1322_);
v___f_1324_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1324_, 0, v_toSeqRight_1315_);
v___f_1325_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1325_, 0, v_toSeqLeft_1314_);
v___f_1326_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1326_, 0, v_toSeq_1313_);
if (v_isShared_1318_ == 0)
{
lean_ctor_set(v___x_1317_, 4, v___f_1324_);
lean_ctor_set(v___x_1317_, 3, v___f_1325_);
lean_ctor_set(v___x_1317_, 2, v___f_1326_);
lean_ctor_set(v___x_1317_, 1, v___f_1319_);
lean_ctor_set(v___x_1317_, 0, v___x_1323_);
v___x_1328_ = v___x_1317_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1323_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v___f_1319_);
lean_ctor_set(v_reuseFailAlloc_1368_, 2, v___f_1326_);
lean_ctor_set(v_reuseFailAlloc_1368_, 3, v___f_1325_);
lean_ctor_set(v_reuseFailAlloc_1368_, 4, v___f_1324_);
v___x_1328_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
lean_object* v___x_1330_; 
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 1, v___f_1320_);
lean_ctor_set(v___x_1310_, 0, v___x_1328_);
v___x_1330_ = v___x_1310_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v___x_1328_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v___f_1320_);
v___x_1330_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v___x_1331_; lean_object* v_toApplicative_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1365_; 
v___x_1331_ = l_StateRefT_x27_instMonad___redArg(v___x_1330_);
v_toApplicative_1332_ = lean_ctor_get(v___x_1331_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v___x_1331_);
if (v_isSharedCheck_1365_ == 0)
{
lean_object* v_unused_1366_; 
v_unused_1366_ = lean_ctor_get(v___x_1331_, 1);
lean_dec(v_unused_1366_);
v___x_1334_ = v___x_1331_;
v_isShared_1335_ = v_isSharedCheck_1365_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_toApplicative_1332_);
lean_dec(v___x_1331_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1365_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v_toFunctor_1336_; lean_object* v_toSeq_1337_; lean_object* v_toSeqLeft_1338_; lean_object* v_toSeqRight_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1363_; 
v_toFunctor_1336_ = lean_ctor_get(v_toApplicative_1332_, 0);
v_toSeq_1337_ = lean_ctor_get(v_toApplicative_1332_, 2);
v_toSeqLeft_1338_ = lean_ctor_get(v_toApplicative_1332_, 3);
v_toSeqRight_1339_ = lean_ctor_get(v_toApplicative_1332_, 4);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_toApplicative_1332_);
if (v_isSharedCheck_1363_ == 0)
{
lean_object* v_unused_1364_; 
v_unused_1364_ = lean_ctor_get(v_toApplicative_1332_, 1);
lean_dec(v_unused_1364_);
v___x_1341_ = v_toApplicative_1332_;
v_isShared_1342_ = v_isSharedCheck_1363_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_toSeqRight_1339_);
lean_inc(v_toSeqLeft_1338_);
lean_inc(v_toSeq_1337_);
lean_inc(v_toFunctor_1336_);
lean_dec(v_toApplicative_1332_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1363_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
lean_object* v___f_1343_; lean_object* v___f_1344_; lean_object* v___f_1345_; lean_object* v___f_1346_; lean_object* v___x_1347_; lean_object* v___f_1348_; lean_object* v___f_1349_; lean_object* v___f_1350_; lean_object* v___x_1352_; 
v___f_1343_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3));
v___f_1344_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1336_);
v___f_1345_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1345_, 0, v_toFunctor_1336_);
v___f_1346_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1346_, 0, v_toFunctor_1336_);
v___x_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___f_1345_);
lean_ctor_set(v___x_1347_, 1, v___f_1346_);
v___f_1348_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1348_, 0, v_toSeqRight_1339_);
v___f_1349_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1349_, 0, v_toSeqLeft_1338_);
v___f_1350_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1350_, 0, v_toSeq_1337_);
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 4, v___f_1348_);
lean_ctor_set(v___x_1341_, 3, v___f_1349_);
lean_ctor_set(v___x_1341_, 2, v___f_1350_);
lean_ctor_set(v___x_1341_, 1, v___f_1343_);
lean_ctor_set(v___x_1341_, 0, v___x_1347_);
v___x_1352_ = v___x_1341_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v___x_1347_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v___f_1343_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v___f_1350_);
lean_ctor_set(v_reuseFailAlloc_1362_, 3, v___f_1349_);
lean_ctor_set(v_reuseFailAlloc_1362_, 4, v___f_1348_);
v___x_1352_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
lean_object* v___x_1354_; 
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 1, v___f_1344_);
lean_ctor_set(v___x_1334_, 0, v___x_1352_);
v___x_1354_ = v___x_1334_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v___x_1352_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v___f_1344_);
v___x_1354_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___f_1358_; lean_object* v___x_22753__overap_1359_; lean_object* v___x_1360_; 
v___x_1355_ = l_StateRefT_x27_instMonad___redArg(v___x_1354_);
v___x_1356_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0);
v___x_1357_ = l_instInhabitedOfMonad___redArg(v___x_1355_, v___x_1356_);
v___f_1358_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1358_, 0, v___x_1357_);
v___x_22753__overap_1359_ = lean_panic_fn_borrowed(v___f_1358_, v_msg_1298_);
lean_dec_ref(v___f_1358_);
lean_inc(v___y_1304_);
lean_inc_ref(v___y_1303_);
lean_inc(v___y_1302_);
lean_inc_ref(v___y_1301_);
lean_inc(v___y_1300_);
lean_inc_ref(v___y_1299_);
v___x_1360_ = lean_apply_7(v___x_22753__overap_1359_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1360_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1360_);
lean_dec_ref(v___x_1360_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0___boxed(lean_object* v_msg_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
lean_object* v_res_1381_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v_msg_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_);
v_res_1381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1381_, 0, _res.v0);
}
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0(lean_object* v_x_1382_){
_start:
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0___boxed(lean_object* v_x_1384_){
_start:
{
lean_object* v_res_1385_; 
v_res_1385_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0(v_x_1384_);
lean_dec(v_x_1384_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4(lean_object* v_params_1386_, lean_object* v_i_1387_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v_type_1390_; 
v___x_1388_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0);
v___x_1389_ = lean_array_get_borrowed(v___x_1388_, v_params_1386_, v_i_1387_);
v_type_1390_ = lean_ctor_get(v___x_1389_, 2);
lean_inc_ref(v_type_1390_);
return v_type_1390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed(lean_object* v_params_1391_, lean_object* v_i_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4(v_params_1391_, v_i_1392_);
lean_dec(v_i_1392_);
lean_dec_ref(v_params_1391_);
return v_res_1393_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(lean_object* v_fvarId_1394_, lean_object* v_code_1395_, lean_object* v_fvarId_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_){
_start:
{
uint8_t v___x_1404_; 
v___x_1404_ = l_Lean_instBEqFVarId_beq(v_fvarId_1394_, v_fvarId_1396_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; uint8_t v_tag_1406_; 
lean_dec_ref(v_code_1395_);
v___x_1405_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1405_, 0, v_fvarId_1396_);
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___x_1405_, v_tag_1406_};
return _res;
}
else
{
uint8_t v_tag_1407_; 
lean_dec(v_fvarId_1396_);
v_tag_1407_ = 0;
struct lean_results_1 _res = {v_code_1395_, v_tag_1407_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2___boxed(lean_object* v_fvarId_1408_, lean_object* v_code_1409_, lean_object* v_fvarId_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(v_fvarId_1408_, v_code_1409_, v_fvarId_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec(v_fvarId_1408_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(lean_object* v_typeName_1419_, lean_object* v_a_1420_, lean_object* v_alts_1421_, lean_object* v_resultType_1422_, lean_object* v_discr_1423_, lean_object* v_code_1424_, lean_object* v_discr_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
lean_object* v_currDeclResultType_1433_; size_t v___x_1438_; size_t v___x_1439_; uint8_t v___x_1440_; 
v_currDeclResultType_1433_ = lean_ctor_get(v___y_1426_, 1);
v___x_1438_ = lean_ptr_addr(v_alts_1421_);
v___x_1439_ = lean_ptr_addr(v_a_1420_);
v___x_1440_ = lean_usize_dec_eq(v___x_1438_, v___x_1439_);
if (v___x_1440_ == 0)
{
lean_dec_ref(v_code_1424_);
goto v___jp_1434_;
}
else
{
size_t v___x_1441_; size_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1441_ = lean_ptr_addr(v_resultType_1422_);
v___x_1442_ = lean_ptr_addr(v_currDeclResultType_1433_);
v___x_1443_ = lean_usize_dec_eq(v___x_1441_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_dec_ref(v_code_1424_);
goto v___jp_1434_;
}
else
{
uint8_t v___x_1444_; 
v___x_1444_ = l_Lean_instBEqFVarId_beq(v_discr_1423_, v_discr_1425_);
if (v___x_1444_ == 0)
{
lean_dec_ref(v_code_1424_);
goto v___jp_1434_;
}
else
{
uint8_t v_tag_1445_; 
lean_dec(v_discr_1425_);
lean_dec_ref(v_a_1420_);
lean_dec(v_typeName_1419_);
v_tag_1445_ = 0;
struct lean_results_1 _res = {v_code_1424_, v_tag_1445_};
return _res;
}
}
}
v___jp_1434_:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; uint8_t v_tag_1437_; 
lean_inc_ref(v_currDeclResultType_1433_);
v___x_1435_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1435_, 0, v_typeName_1419_);
lean_ctor_set(v___x_1435_, 1, v_currDeclResultType_1433_);
lean_ctor_set(v___x_1435_, 2, v_discr_1425_);
lean_ctor_set(v___x_1435_, 3, v_a_1420_);
v___x_1436_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
v_tag_1437_ = 0;
struct lean_results_1 _res = {v___x_1436_, v_tag_1437_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1___boxed(lean_object* v_typeName_1446_, lean_object* v_a_1447_, lean_object* v_alts_1448_, lean_object* v_resultType_1449_, lean_object* v_discr_1450_, lean_object* v_code_1451_, lean_object* v_discr_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_){
_start:
{
lean_object* v_res_1460_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(v_typeName_1446_, v_a_1447_, v_alts_1448_, v_resultType_1449_, v_discr_1450_, v_code_1451_, v_discr_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
v_res_1460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1460_, 0, _res.v0);
}
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
lean_dec(v___y_1454_);
lean_dec_ref(v___y_1453_);
lean_dec(v_discr_1450_);
lean_dec_ref(v_resultType_1449_);
lean_dec_ref(v_alts_1448_);
return v_res_1460_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(lean_object* v_alt_1461_, lean_object* v_f_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v___y_1471_; 
switch(lean_ptr_tag(v_alt_1461_))
{
case 0:
{
lean_object* v_code_1478_; 
v_code_1478_ = lean_ctor_get(v_alt_1461_, 2);
lean_inc_ref(v_code_1478_);
v___y_1471_ = v_code_1478_;
goto v___jp_1470_;
}
case 1:
{
lean_object* v_code_1479_; 
v_code_1479_ = lean_ctor_get(v_alt_1461_, 1);
lean_inc_ref(v_code_1479_);
v___y_1471_ = v_code_1479_;
goto v___jp_1470_;
}
case 2:
{
lean_object* v_code_1480_; 
v_code_1480_ = lean_ctor_get(v_alt_1461_, 0);
lean_inc_ref(v_code_1480_);
v___y_1471_ = v_code_1480_;
goto v___jp_1470_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1470_:
{
lean_object* v___x_1472_; 
lean_inc(v___y_1468_);
lean_inc_ref(v___y_1467_);
lean_inc(v___y_1466_);
lean_inc_ref(v___y_1465_);
lean_inc(v___y_1464_);
lean_inc_ref(v___y_1463_);
v___x_1472_ = lean_apply_8(v_f_1462_, v___y_1471_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, lean_box(0));
if (lean_ptr_tag(v___x_1472_) == 0)
{
lean_object* v_a_1473_; lean_object* v___x_1474_; uint8_t v_tag_1475_; 
v_a_1473_ = lean_ctor_get(v___x_1472_, 0);
lean_inc(v_a_1473_);
lean_dec_ref_known(v___x_1472_, 1);
v___x_1474_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1461_, v_a_1473_);
v_tag_1475_ = 0;
struct lean_results_1 _res = {v___x_1474_, v_tag_1475_};
return _res;
}
else
{
lean_object* v_a_1476_; uint8_t v_tag_1477_; 
lean_dec_ref(v_alt_1461_);
v_a_1476_ = lean_ctor_get(v___x_1472_, 0);
lean_inc(v_a_1476_);
lean_dec_ref_known(v___x_1472_, 1);
v_tag_1477_ = 1;
struct lean_results_1 _res = {v_a_1476_, v_tag_1477_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg___boxed(lean_object* v_alt_1481_, lean_object* v_f_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v_res_1490_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(v_alt_1481_, v_f_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_);
v_res_1490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1490_, 0, _res.v0);
}
lean_dec(v___y_1488_);
lean_dec_ref(v___y_1487_);
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
return v_res_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(lean_object* v_fvarId_1491_, lean_object* v_i_1492_, lean_object* v_offset_1493_, lean_object* v_ty_1494_, lean_object* v_a_1495_, lean_object* v_y_1496_, lean_object* v_k_1497_, lean_object* v_code_1498_, lean_object* v_y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
size_t v___x_1507_; size_t v___x_1508_; uint8_t v___x_1509_; 
v___x_1507_ = lean_ptr_addr(v_fvarId_1491_);
v___x_1508_ = lean_ptr_addr(v_fvarId_1491_);
v___x_1509_ = lean_usize_dec_eq(v___x_1507_, v___x_1508_);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; uint8_t v_tag_1511_; 
lean_dec_ref(v_code_1498_);
v___x_1510_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1510_, 0, v_fvarId_1491_);
lean_ctor_set(v___x_1510_, 1, v_i_1492_);
lean_ctor_set(v___x_1510_, 2, v_offset_1493_);
lean_ctor_set(v___x_1510_, 3, v_y_1499_);
lean_ctor_set(v___x_1510_, 4, v_ty_1494_);
lean_ctor_set(v___x_1510_, 5, v_a_1495_);
v_tag_1511_ = 0;
struct lean_results_1 _res = {v___x_1510_, v_tag_1511_};
return _res;
}
else
{
uint8_t v___x_1512_; 
v___x_1512_ = lean_nat_dec_eq(v_i_1492_, v_i_1492_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; uint8_t v_tag_1514_; 
lean_dec_ref(v_code_1498_);
v___x_1513_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1513_, 0, v_fvarId_1491_);
lean_ctor_set(v___x_1513_, 1, v_i_1492_);
lean_ctor_set(v___x_1513_, 2, v_offset_1493_);
lean_ctor_set(v___x_1513_, 3, v_y_1499_);
lean_ctor_set(v___x_1513_, 4, v_ty_1494_);
lean_ctor_set(v___x_1513_, 5, v_a_1495_);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1514_};
return _res;
}
else
{
uint8_t v___x_1515_; 
v___x_1515_ = lean_nat_dec_eq(v_offset_1493_, v_offset_1493_);
if (v___x_1515_ == 0)
{
lean_object* v___x_1516_; uint8_t v_tag_1517_; 
lean_dec_ref(v_code_1498_);
v___x_1516_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1516_, 0, v_fvarId_1491_);
lean_ctor_set(v___x_1516_, 1, v_i_1492_);
lean_ctor_set(v___x_1516_, 2, v_offset_1493_);
lean_ctor_set(v___x_1516_, 3, v_y_1499_);
lean_ctor_set(v___x_1516_, 4, v_ty_1494_);
lean_ctor_set(v___x_1516_, 5, v_a_1495_);
v_tag_1517_ = 0;
struct lean_results_1 _res = {v___x_1516_, v_tag_1517_};
return _res;
}
else
{
size_t v___x_1518_; size_t v___x_1519_; uint8_t v___x_1520_; 
v___x_1518_ = lean_ptr_addr(v_y_1496_);
v___x_1519_ = lean_ptr_addr(v_y_1499_);
v___x_1520_ = lean_usize_dec_eq(v___x_1518_, v___x_1519_);
if (v___x_1520_ == 0)
{
lean_object* v___x_1521_; uint8_t v_tag_1522_; 
lean_dec_ref(v_code_1498_);
v___x_1521_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1521_, 0, v_fvarId_1491_);
lean_ctor_set(v___x_1521_, 1, v_i_1492_);
lean_ctor_set(v___x_1521_, 2, v_offset_1493_);
lean_ctor_set(v___x_1521_, 3, v_y_1499_);
lean_ctor_set(v___x_1521_, 4, v_ty_1494_);
lean_ctor_set(v___x_1521_, 5, v_a_1495_);
v_tag_1522_ = 0;
struct lean_results_1 _res = {v___x_1521_, v_tag_1522_};
return _res;
}
else
{
size_t v___x_1523_; size_t v___x_1524_; uint8_t v___x_1525_; 
v___x_1523_ = lean_ptr_addr(v_ty_1494_);
v___x_1524_ = lean_ptr_addr(v_ty_1494_);
v___x_1525_ = lean_usize_dec_eq(v___x_1523_, v___x_1524_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1526_; uint8_t v_tag_1527_; 
lean_dec_ref(v_code_1498_);
v___x_1526_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1526_, 0, v_fvarId_1491_);
lean_ctor_set(v___x_1526_, 1, v_i_1492_);
lean_ctor_set(v___x_1526_, 2, v_offset_1493_);
lean_ctor_set(v___x_1526_, 3, v_y_1499_);
lean_ctor_set(v___x_1526_, 4, v_ty_1494_);
lean_ctor_set(v___x_1526_, 5, v_a_1495_);
v_tag_1527_ = 0;
struct lean_results_1 _res = {v___x_1526_, v_tag_1527_};
return _res;
}
else
{
size_t v___x_1528_; size_t v___x_1529_; uint8_t v___x_1530_; 
v___x_1528_ = lean_ptr_addr(v_k_1497_);
v___x_1529_ = lean_ptr_addr(v_a_1495_);
v___x_1530_ = lean_usize_dec_eq(v___x_1528_, v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; uint8_t v_tag_1532_; 
lean_dec_ref(v_code_1498_);
v___x_1531_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1531_, 0, v_fvarId_1491_);
lean_ctor_set(v___x_1531_, 1, v_i_1492_);
lean_ctor_set(v___x_1531_, 2, v_offset_1493_);
lean_ctor_set(v___x_1531_, 3, v_y_1499_);
lean_ctor_set(v___x_1531_, 4, v_ty_1494_);
lean_ctor_set(v___x_1531_, 5, v_a_1495_);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___x_1531_, v_tag_1532_};
return _res;
}
else
{
uint8_t v_tag_1533_; 
lean_dec(v_y_1499_);
lean_dec_ref(v_a_1495_);
lean_dec_ref(v_ty_1494_);
lean_dec(v_offset_1493_);
lean_dec(v_i_1492_);
lean_dec(v_fvarId_1491_);
v_tag_1533_ = 0;
struct lean_results_1 _res = {v_code_1498_, v_tag_1533_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4___boxed(lean_object* v_fvarId_1534_, lean_object* v_i_1535_, lean_object* v_offset_1536_, lean_object* v_ty_1537_, lean_object* v_a_1538_, lean_object* v_y_1539_, lean_object* v_k_1540_, lean_object* v_code_1541_, lean_object* v_y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v_res_1550_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(v_fvarId_1534_, v_i_1535_, v_offset_1536_, v_ty_1537_, v_a_1538_, v_y_1539_, v_k_1540_, v_code_1541_, v_y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_);
v_res_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1550_, 0, _res.v0);
}
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
lean_dec_ref(v_k_1540_);
lean_dec(v_y_1539_);
return v_res_1550_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(lean_object* v_fvarId_1551_, lean_object* v_i_1552_, lean_object* v_a_1553_, lean_object* v_y_1554_, lean_object* v_k_1555_, lean_object* v_code_1556_, lean_object* v_y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
size_t v___x_1565_; size_t v___x_1566_; uint8_t v___x_1567_; 
v___x_1565_ = lean_ptr_addr(v_fvarId_1551_);
v___x_1566_ = lean_ptr_addr(v_fvarId_1551_);
v___x_1567_ = lean_usize_dec_eq(v___x_1565_, v___x_1566_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; uint8_t v_tag_1569_; 
lean_dec_ref(v_code_1556_);
v___x_1568_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1568_, 0, v_fvarId_1551_);
lean_ctor_set(v___x_1568_, 1, v_i_1552_);
lean_ctor_set(v___x_1568_, 2, v_y_1557_);
lean_ctor_set(v___x_1568_, 3, v_a_1553_);
v_tag_1569_ = 0;
struct lean_results_1 _res = {v___x_1568_, v_tag_1569_};
return _res;
}
else
{
uint8_t v___x_1570_; 
v___x_1570_ = lean_nat_dec_eq(v_i_1552_, v_i_1552_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1571_; uint8_t v_tag_1572_; 
lean_dec_ref(v_code_1556_);
v___x_1571_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1571_, 0, v_fvarId_1551_);
lean_ctor_set(v___x_1571_, 1, v_i_1552_);
lean_ctor_set(v___x_1571_, 2, v_y_1557_);
lean_ctor_set(v___x_1571_, 3, v_a_1553_);
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___x_1571_, v_tag_1572_};
return _res;
}
else
{
size_t v___x_1573_; size_t v___x_1574_; uint8_t v___x_1575_; 
v___x_1573_ = lean_ptr_addr(v_y_1554_);
v___x_1574_ = lean_ptr_addr(v_y_1557_);
v___x_1575_ = lean_usize_dec_eq(v___x_1573_, v___x_1574_);
if (v___x_1575_ == 0)
{
lean_object* v___x_1576_; uint8_t v_tag_1577_; 
lean_dec_ref(v_code_1556_);
v___x_1576_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1576_, 0, v_fvarId_1551_);
lean_ctor_set(v___x_1576_, 1, v_i_1552_);
lean_ctor_set(v___x_1576_, 2, v_y_1557_);
lean_ctor_set(v___x_1576_, 3, v_a_1553_);
v_tag_1577_ = 0;
struct lean_results_1 _res = {v___x_1576_, v_tag_1577_};
return _res;
}
else
{
size_t v___x_1578_; size_t v___x_1579_; uint8_t v___x_1580_; 
v___x_1578_ = lean_ptr_addr(v_k_1555_);
v___x_1579_ = lean_ptr_addr(v_a_1553_);
v___x_1580_ = lean_usize_dec_eq(v___x_1578_, v___x_1579_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; uint8_t v_tag_1582_; 
lean_dec_ref(v_code_1556_);
v___x_1581_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1581_, 0, v_fvarId_1551_);
lean_ctor_set(v___x_1581_, 1, v_i_1552_);
lean_ctor_set(v___x_1581_, 2, v_y_1557_);
lean_ctor_set(v___x_1581_, 3, v_a_1553_);
v_tag_1582_ = 0;
struct lean_results_1 _res = {v___x_1581_, v_tag_1582_};
return _res;
}
else
{
uint8_t v_tag_1583_; 
lean_dec(v_y_1557_);
lean_dec_ref(v_a_1553_);
lean_dec(v_i_1552_);
lean_dec(v_fvarId_1551_);
v_tag_1583_ = 0;
struct lean_results_1 _res = {v_code_1556_, v_tag_1583_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3___boxed(lean_object* v_fvarId_1584_, lean_object* v_i_1585_, lean_object* v_a_1586_, lean_object* v_y_1587_, lean_object* v_k_1588_, lean_object* v_code_1589_, lean_object* v_y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v_res_1598_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(v_fvarId_1584_, v_i_1585_, v_a_1586_, v_y_1587_, v_k_1588_, v_code_1589_, v_y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
v_res_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1598_, 0, _res.v0);
}
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec_ref(v_k_1588_);
lean_dec(v_y_1587_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6(lean_object* v___x_1599_, lean_object* v___x_1600_, lean_object* v_i_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_array_get_borrowed(v___x_1599_, v___x_1600_, v_i_1601_);
lean_inc(v___x_1602_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6___boxed(lean_object* v___x_1603_, lean_object* v___x_1604_, lean_object* v_i_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6(v___x_1603_, v___x_1604_, v_i_1605_);
lean_dec(v_i_1605_);
lean_dec_ref(v___x_1604_);
lean_dec_ref(v___x_1603_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0(lean_object* v_params_1607_, lean_object* v_i_1608_){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v_type_1611_; 
v___x_1609_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0);
v___x_1610_ = lean_array_get_borrowed(v___x_1609_, v_params_1607_, v_i_1608_);
v_type_1611_ = lean_ctor_get(v___x_1610_, 2);
lean_inc_ref(v_type_1611_);
return v_type_1611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0___boxed(lean_object* v_params_1612_, lean_object* v_i_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0(v_params_1612_, v_i_1613_);
lean_dec(v_i_1613_);
lean_dec_ref(v_params_1612_);
return v_res_1614_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1(void){
_start:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1616_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1617_ = lean_unsigned_to_nat(44u);
v___x_1618_ = lean_unsigned_to_nat(364u);
v___x_1619_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0));
v___x_1620_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1621_ = l_mkPanicMessageWithDecl(v___x_1620_, v___x_1619_, v___x_1618_, v___x_1617_, v___x_1616_);
return v___x_1621_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3(void){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1623_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1624_ = lean_unsigned_to_nat(45u);
v___x_1625_ = lean_unsigned_to_nat(347u);
v___x_1626_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0));
v___x_1627_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1628_ = l_mkPanicMessageWithDecl(v___x_1627_, v___x_1626_, v___x_1625_, v___x_1624_, v___x_1623_);
return v___x_1628_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4(void){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1629_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1630_ = lean_unsigned_to_nat(45u);
v___x_1631_ = lean_unsigned_to_nat(352u);
v___x_1632_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0));
v___x_1633_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1634_ = l_mkPanicMessageWithDecl(v___x_1633_, v___x_1632_, v___x_1631_, v___x_1630_, v___x_1629_);
return v___x_1634_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(lean_object* v_code_1635_, lean_object* v_decl_1636_, lean_object* v_k_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_){
_start:
{
lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1651_; lean_object* v___y_1652_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v_type_1665_; lean_object* v_value_1666_; lean_object* v___f_1667_; lean_object* v___y_1668_; uint8_t v___y_1669_; 
v_type_1665_ = lean_ctor_get(v_decl_1636_, 2);
v_value_1666_ = lean_ctor_get(v_decl_1636_, 3);
lean_inc_n(v_value_1666_, 2);
v___f_1667_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__2));
lean_inc_ref(v_type_1665_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(v_type_1665_, v_value_1666_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
uint8_t v___x_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; 
v___x_1670_ = 1;
lean_inc(v___y_1668_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_1670_, v_decl_1636_, v___y_1668_, v_value_1666_, v_a_1641_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
if (v___y_1672_ == 0)
{
lean_object* v___y_1673_; uint8_t v___y_1674_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
if (v___y_1674_ == 0)
{
lean_object* v_value_1675_; lean_object* v___y_1677_; 
v_value_1675_ = lean_ctor_get(v___y_1671_, 3);
switch(lean_obj_tag(v_value_1675_))
{
case 4:
{
lean_object* v_args_1713_; lean_object* v___y_1714_; uint8_t v___y_1715_; 
lean_dec(v___y_1668_);
v_args_1713_ = lean_ctor_get(v_value_1675_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1713_, v___f_1667_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1714_ = _res.v0;
v___y_1715_ = _res.v1;
}
if (v___y_1715_ == 0)
{
lean_object* v_fst_1716_; lean_object* v_snd_1717_; lean_object* v___x_1718_; lean_object* v___y_1719_; uint8_t v___y_1720_; 
v_fst_1716_ = lean_ctor_get(v___y_1714_, 0);
lean_inc(v_fst_1716_);
v_snd_1717_ = lean_ctor_get(v___y_1714_, 1);
lean_inc(v_snd_1717_);
lean_dec(v___y_1714_);
lean_inc_ref(v_value_1675_);
v___x_1718_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1675_, v_fst_1716_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1670_, v___y_1671_, v___x_1718_, v_a_1641_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
if (v___y_1720_ == 0)
{
lean_object* v___y_1721_; uint8_t v___y_1722_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(v_code_1635_, v___y_1719_, v___y_1673_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
if (v___y_1722_ == 0)
{
lean_object* v___x_1723_; uint8_t v_tag_1724_; 
v___x_1723_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1717_, v___y_1721_);
lean_dec(v_snd_1717_);
v_tag_1724_ = 0;
struct lean_results_1 _res = {v___x_1723_, v_tag_1724_};
return _res;
}
else
{
lean_dec(v_snd_1717_);
struct lean_results_1 _res = {v___y_1721_, v___y_1722_};
return _res;
}
}
else
{
uint8_t v_tag_1725_; 
lean_dec(v_snd_1717_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1725_ = 1;
struct lean_results_1 _res = {v___y_1719_, v_tag_1725_};
return _res;
}
}
else
{
uint8_t v_tag_1726_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1726_ = 1;
struct lean_results_1 _res = {v___y_1714_, v_tag_1726_};
return _res;
}
}
case 5:
{
lean_object* v_i_1727_; lean_object* v_args_1728_; uint8_t v___x_1767_; 
v_i_1727_ = lean_ctor_get(v_value_1675_, 0);
v_args_1728_ = lean_ctor_get(v_value_1675_, 1);
v___x_1767_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_i_1727_);
if (v___x_1767_ == 0)
{
lean_dec(v___y_1668_);
goto v___jp_1729_;
}
else
{
uint8_t v___x_1768_; 
v___x_1768_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v___y_1668_);
if (v___x_1768_ == 0)
{
lean_dec(v___y_1668_);
goto v___jp_1729_;
}
else
{
lean_object* v_cidx_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___y_1772_; uint8_t v___y_1773_; 
v_cidx_1769_ = lean_ctor_get(v_i_1727_, 1);
v___x_1770_ = l_Lean_Compiler_LCNF_LitValue_impureTypeScalarNumLit(v___y_1668_, v_cidx_1769_);
lean_dec(v___y_1668_);
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1670_, v___y_1671_, v___x_1771_, v_a_1641_);
v___y_1772_ = _res.v0;
v___y_1773_ = _res.v1;
}
if (v___y_1773_ == 0)
{
if (lean_ptr_tag(v_code_1635_) == 0)
{
lean_object* v_decl_1774_; lean_object* v_k_1775_; size_t v___x_1776_; size_t v___x_1777_; uint8_t v___x_1778_; 
v_decl_1774_ = lean_ctor_get(v_code_1635_, 0);
v_k_1775_ = lean_ctor_get(v_code_1635_, 1);
v___x_1776_ = lean_ptr_addr(v_k_1775_);
v___x_1777_ = lean_ptr_addr(v___y_1673_);
v___x_1778_ = lean_usize_dec_eq(v___x_1776_, v___x_1777_);
if (v___x_1778_ == 0)
{
lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1786_; 
v_isSharedCheck_1786_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1786_ == 0)
{
lean_object* v_unused_1787_; lean_object* v_unused_1788_; 
v_unused_1787_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1787_);
v_unused_1788_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1788_);
v___x_1780_ = v_code_1635_;
v_isShared_1781_ = v_isSharedCheck_1786_;
goto v_resetjp_1779_;
}
else
{
lean_dec(v_code_1635_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1786_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___x_1783_; 
if (v_isShared_1781_ == 0)
{
lean_ctor_set(v___x_1780_, 1, v___y_1673_);
lean_ctor_set(v___x_1780_, 0, v___y_1772_);
v___x_1783_ = v___x_1780_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v___y_1772_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v___y_1673_);
v___x_1783_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
uint8_t v_tag_1784_; 
v_tag_1784_ = 0;
struct lean_results_1 _res = {v___x_1783_, v_tag_1784_};
return _res;
}
}
}
else
{
size_t v___x_1789_; size_t v___x_1790_; uint8_t v___x_1791_; 
v___x_1789_ = lean_ptr_addr(v_decl_1774_);
v___x_1790_ = lean_ptr_addr(v___y_1772_);
v___x_1791_ = lean_usize_dec_eq(v___x_1789_, v___x_1790_);
if (v___x_1791_ == 0)
{
lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1799_; 
v_isSharedCheck_1799_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1799_ == 0)
{
lean_object* v_unused_1800_; lean_object* v_unused_1801_; 
v_unused_1800_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1800_);
v_unused_1801_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1801_);
v___x_1793_ = v_code_1635_;
v_isShared_1794_ = v_isSharedCheck_1799_;
goto v_resetjp_1792_;
}
else
{
lean_dec(v_code_1635_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1799_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v___x_1796_; 
if (v_isShared_1794_ == 0)
{
lean_ctor_set(v___x_1793_, 1, v___y_1673_);
lean_ctor_set(v___x_1793_, 0, v___y_1772_);
v___x_1796_ = v___x_1793_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v___y_1772_);
lean_ctor_set(v_reuseFailAlloc_1798_, 1, v___y_1673_);
v___x_1796_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
uint8_t v_tag_1797_; 
v_tag_1797_ = 0;
struct lean_results_1 _res = {v___x_1796_, v_tag_1797_};
return _res;
}
}
}
else
{
uint8_t v_tag_1802_; 
lean_dec(v___y_1772_);
lean_dec(v___y_1673_);
v_tag_1802_ = 0;
struct lean_results_1 _res = {v_code_1635_, v_tag_1802_};
return _res;
}
}
}
else
{
lean_object* v___x_1803_; lean_object* v___x_1804_; uint8_t v_tag_1805_; 
lean_dec(v___y_1772_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v___x_1803_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1804_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1803_);
v_tag_1805_ = 0;
struct lean_results_1 _res = {v___x_1804_, v_tag_1805_};
return _res;
}
}
else
{
uint8_t v_tag_1806_; 
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1806_ = 1;
struct lean_results_1 _res = {v___y_1772_, v_tag_1806_};
return _res;
}
}
}
v___jp_1729_:
{
lean_object* v___y_1730_; uint8_t v___y_1731_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1728_, v___f_1667_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v_fst_1732_; lean_object* v_snd_1733_; lean_object* v___x_1734_; lean_object* v___y_1735_; uint8_t v___y_1736_; 
v_fst_1732_ = lean_ctor_get(v___y_1730_, 0);
lean_inc(v_fst_1732_);
v_snd_1733_ = lean_ctor_get(v___y_1730_, 1);
lean_inc(v_snd_1733_);
lean_dec(v___y_1730_);
lean_inc_ref(v_value_1675_);
v___x_1734_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1675_, v_fst_1732_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1670_, v___y_1671_, v___x_1734_, v_a_1641_);
v___y_1735_ = _res.v0;
v___y_1736_ = _res.v1;
}
if (v___y_1736_ == 0)
{
if (lean_ptr_tag(v_code_1635_) == 0)
{
lean_object* v_decl_1737_; lean_object* v_k_1738_; size_t v___x_1739_; size_t v___x_1740_; uint8_t v___x_1741_; 
v_decl_1737_ = lean_ctor_get(v_code_1635_, 0);
v_k_1738_ = lean_ctor_get(v_code_1635_, 1);
v___x_1739_ = lean_ptr_addr(v_k_1738_);
v___x_1740_ = lean_ptr_addr(v___y_1673_);
v___x_1741_ = lean_usize_dec_eq(v___x_1739_, v___x_1740_);
if (v___x_1741_ == 0)
{
lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1748_; 
v_isSharedCheck_1748_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1748_ == 0)
{
lean_object* v_unused_1749_; lean_object* v_unused_1750_; 
v_unused_1749_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1749_);
v_unused_1750_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1750_);
v___x_1743_ = v_code_1635_;
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
else
{
lean_dec(v_code_1635_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1746_; 
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 1, v___y_1673_);
lean_ctor_set(v___x_1743_, 0, v___y_1735_);
v___x_1746_ = v___x_1743_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___y_1735_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v___y_1673_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
v___y_1651_ = v_snd_1733_;
v___y_1652_ = v___x_1746_;
goto v___jp_1650_;
}
}
}
else
{
size_t v___x_1751_; size_t v___x_1752_; uint8_t v___x_1753_; 
v___x_1751_ = lean_ptr_addr(v_decl_1737_);
v___x_1752_ = lean_ptr_addr(v___y_1735_);
v___x_1753_ = lean_usize_dec_eq(v___x_1751_, v___x_1752_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1760_; 
v_isSharedCheck_1760_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1760_ == 0)
{
lean_object* v_unused_1761_; lean_object* v_unused_1762_; 
v_unused_1761_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1761_);
v_unused_1762_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1762_);
v___x_1755_ = v_code_1635_;
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
else
{
lean_dec(v_code_1635_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 1, v___y_1673_);
lean_ctor_set(v___x_1755_, 0, v___y_1735_);
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v___y_1735_);
lean_ctor_set(v_reuseFailAlloc_1759_, 1, v___y_1673_);
v___x_1758_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
v___y_1651_ = v_snd_1733_;
v___y_1652_ = v___x_1758_;
goto v___jp_1650_;
}
}
}
else
{
lean_dec(v___y_1735_);
lean_dec(v___y_1673_);
v___y_1651_ = v_snd_1733_;
v___y_1652_ = v_code_1635_;
goto v___jp_1650_;
}
}
}
else
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
lean_dec(v___y_1735_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v___x_1763_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1764_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1763_);
v___y_1651_ = v_snd_1733_;
v___y_1652_ = v___x_1764_;
goto v___jp_1650_;
}
}
else
{
uint8_t v_tag_1765_; 
lean_dec(v_snd_1733_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1765_ = 1;
struct lean_results_1 _res = {v___y_1735_, v_tag_1765_};
return _res;
}
}
else
{
uint8_t v_tag_1766_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1766_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1766_};
return _res;
}
}
}
case 6:
{
lean_inc_ref(v_value_1675_);
v___y_1677_ = v_a_1641_;
goto v___jp_1676_;
}
case 7:
{
lean_inc_ref(v_value_1675_);
v___y_1677_ = v_a_1641_;
goto v___jp_1676_;
}
case 9:
{
lean_object* v_fn_1807_; lean_object* v_args_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
lean_dec(v___y_1668_);
v_fn_1807_ = lean_ctor_get(v_value_1675_, 0);
v_args_1808_ = lean_ctor_get(v_value_1675_, 1);
lean_inc(v_fn_1807_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1807_, v_a_1643_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
if (lean_obj_tag(v___y_1809_) == 1)
{
lean_object* v_val_1811_; lean_object* v_type_1812_; lean_object* v_params_1813_; lean_object* v___f_1814_; lean_object* v___y_1815_; uint8_t v___y_1816_; 
v_val_1811_ = lean_ctor_get(v___y_1809_, 0);
lean_inc(v_val_1811_);
lean_dec_ref_known(v___y_1809_, 1);
v_type_1812_ = lean_ctor_get(v_val_1811_, 2);
lean_inc_ref(v_type_1812_);
v_params_1813_ = lean_ctor_get(v_val_1811_, 3);
lean_inc_ref(v_params_1813_);
lean_dec(v_val_1811_);
v___f_1814_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed), 2, 1);
lean_closure_set(v___f_1814_, 0, v_params_1813_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1808_, v___f_1814_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1815_ = _res.v0;
v___y_1816_ = _res.v1;
}
if (v___y_1816_ == 0)
{
lean_object* v_fst_1817_; lean_object* v_snd_1818_; lean_object* v___x_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
v_fst_1817_ = lean_ctor_get(v___y_1815_, 0);
lean_inc(v_fst_1817_);
v_snd_1818_ = lean_ctor_get(v___y_1815_, 1);
lean_inc(v_snd_1818_);
lean_dec(v___y_1815_);
lean_inc_ref(v_value_1675_);
v___x_1819_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1675_, v_fst_1817_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1670_, v___y_1671_, v___x_1819_, v_a_1641_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
if (v___y_1821_ == 0)
{
lean_object* v___y_1822_; uint8_t v___y_1823_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(v_code_1635_, v___y_1820_, v_type_1812_, v___y_1673_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1822_ = _res.v0;
v___y_1823_ = _res.v1;
}
lean_dec_ref(v_type_1812_);
if (v___y_1823_ == 0)
{
lean_object* v___x_1824_; uint8_t v_tag_1825_; 
v___x_1824_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1818_, v___y_1822_);
lean_dec(v_snd_1818_);
v_tag_1825_ = 0;
struct lean_results_1 _res = {v___x_1824_, v_tag_1825_};
return _res;
}
else
{
lean_dec(v_snd_1818_);
struct lean_results_1 _res = {v___y_1822_, v___y_1823_};
return _res;
}
}
else
{
uint8_t v_tag_1826_; 
lean_dec(v_snd_1818_);
lean_dec_ref(v_type_1812_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1826_ = 1;
struct lean_results_1 _res = {v___y_1820_, v_tag_1826_};
return _res;
}
}
else
{
uint8_t v_tag_1827_; 
lean_dec_ref(v_type_1812_);
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1827_ = 1;
struct lean_results_1 _res = {v___y_1815_, v_tag_1827_};
return _res;
}
}
else
{
lean_object* v___x_1828_; 
lean_dec(v___y_1809_);
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v___x_1828_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_1828_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
}
}
else
{
uint8_t v_tag_1831_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1831_ = 1;
struct lean_results_1 _res = {v___y_1809_, v_tag_1831_};
return _res;
}
}
case 10:
{
lean_object* v_fn_1832_; lean_object* v_args_1833_; lean_object* v___y_1834_; uint8_t v___y_1835_; 
lean_dec(v___y_1668_);
v_fn_1832_ = lean_ctor_get(v_value_1675_, 0);
v_args_1833_ = lean_ctor_get(v_value_1675_, 1);
lean_inc(v_fn_1832_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1832_, v_a_1643_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
if (v___y_1835_ == 0)
{
if (lean_obj_tag(v___y_1834_) == 1)
{
lean_object* v_val_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
v_val_1836_ = lean_ctor_get(v___y_1834_, 0);
lean_inc(v_val_1836_);
lean_dec_ref_known(v___y_1834_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(v_val_1836_, v_a_1643_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
lean_object* v___y_1840_; uint8_t v___x_1878_; 
v___x_1878_ = lean_unbox(v___y_1837_);
lean_dec(v___y_1837_);
if (v___x_1878_ == 0)
{
lean_inc(v_fn_1832_);
v___y_1840_ = v_fn_1832_;
goto v___jp_1839_;
}
else
{
lean_object* v___x_1879_; 
lean_inc(v_fn_1832_);
v___x_1879_ = l_Lean_Compiler_LCNF_mkBoxedName(v_fn_1832_);
v___y_1840_ = v___x_1879_;
goto v___jp_1839_;
}
v___jp_1839_:
{
lean_object* v___y_1841_; uint8_t v___y_1842_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1833_, v___f_1667_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
lean_object* v_fst_1843_; lean_object* v_snd_1844_; lean_object* v___x_1845_; lean_object* v___y_1846_; uint8_t v___y_1847_; 
v_fst_1843_ = lean_ctor_get(v___y_1841_, 0);
lean_inc(v_fst_1843_);
v_snd_1844_ = lean_ctor_get(v___y_1841_, 1);
lean_inc(v_snd_1844_);
lean_dec(v___y_1841_);
lean_inc_ref(v_value_1675_);
v___x_1845_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updatePapImp___redArg(v_value_1675_, v___y_1840_, v_fst_1843_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1670_, v___y_1671_, v___x_1845_, v_a_1641_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
if (lean_ptr_tag(v_code_1635_) == 0)
{
lean_object* v_decl_1848_; lean_object* v_k_1849_; size_t v___x_1850_; size_t v___x_1851_; uint8_t v___x_1852_; 
v_decl_1848_ = lean_ctor_get(v_code_1635_, 0);
v_k_1849_ = lean_ctor_get(v_code_1635_, 1);
v___x_1850_ = lean_ptr_addr(v_k_1849_);
v___x_1851_ = lean_ptr_addr(v___y_1673_);
v___x_1852_ = lean_usize_dec_eq(v___x_1850_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1859_; 
v_isSharedCheck_1859_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1859_ == 0)
{
lean_object* v_unused_1860_; lean_object* v_unused_1861_; 
v_unused_1860_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1860_);
v_unused_1861_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1861_);
v___x_1854_ = v_code_1635_;
v_isShared_1855_ = v_isSharedCheck_1859_;
goto v_resetjp_1853_;
}
else
{
lean_dec(v_code_1635_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1859_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1857_; 
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 1, v___y_1673_);
lean_ctor_set(v___x_1854_, 0, v___y_1846_);
v___x_1857_ = v___x_1854_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___y_1846_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v___y_1673_);
v___x_1857_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
v___y_1646_ = v_snd_1844_;
v___y_1647_ = v___x_1857_;
goto v___jp_1645_;
}
}
}
else
{
size_t v___x_1862_; size_t v___x_1863_; uint8_t v___x_1864_; 
v___x_1862_ = lean_ptr_addr(v_decl_1848_);
v___x_1863_ = lean_ptr_addr(v___y_1846_);
v___x_1864_ = lean_usize_dec_eq(v___x_1862_, v___x_1863_);
if (v___x_1864_ == 0)
{
lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1871_; 
v_isSharedCheck_1871_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1871_ == 0)
{
lean_object* v_unused_1872_; lean_object* v_unused_1873_; 
v_unused_1872_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1872_);
v_unused_1873_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1873_);
v___x_1866_ = v_code_1635_;
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
else
{
lean_dec(v_code_1635_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 1, v___y_1673_);
lean_ctor_set(v___x_1866_, 0, v___y_1846_);
v___x_1869_ = v___x_1866_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___y_1846_);
lean_ctor_set(v_reuseFailAlloc_1870_, 1, v___y_1673_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
v___y_1646_ = v_snd_1844_;
v___y_1647_ = v___x_1869_;
goto v___jp_1645_;
}
}
}
else
{
lean_dec(v___y_1846_);
lean_dec(v___y_1673_);
v___y_1646_ = v_snd_1844_;
v___y_1647_ = v_code_1635_;
goto v___jp_1645_;
}
}
}
else
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
lean_dec(v___y_1846_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v___x_1874_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1875_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1874_);
v___y_1646_ = v_snd_1844_;
v___y_1647_ = v___x_1875_;
goto v___jp_1645_;
}
}
else
{
uint8_t v_tag_1876_; 
lean_dec(v_snd_1844_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1876_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1876_};
return _res;
}
}
else
{
uint8_t v_tag_1877_; 
lean_dec(v___y_1840_);
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1877_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1877_};
return _res;
}
}
}
else
{
uint8_t v_tag_1880_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1880_ = 1;
struct lean_results_1 _res = {v___y_1837_, v_tag_1880_};
return _res;
}
}
else
{
lean_object* v___x_1881_; 
lean_dec(v___y_1834_);
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v___x_1881_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_1881_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
}
}
else
{
uint8_t v_tag_1884_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1884_ = 1;
struct lean_results_1 _res = {v___y_1834_, v_tag_1884_};
return _res;
}
}
case 11:
{
lean_inc_ref(v_value_1675_);
v___y_1677_ = v_a_1641_;
goto v___jp_1676_;
}
case 12:
{
lean_object* v_args_1885_; lean_object* v___y_1886_; uint8_t v___y_1887_; 
lean_dec(v___y_1668_);
v_args_1885_ = lean_ctor_get(v_value_1675_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1885_, v___f_1667_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v_fst_1888_; lean_object* v_snd_1889_; lean_object* v___x_1890_; lean_object* v___y_1891_; uint8_t v___y_1892_; 
v_fst_1888_ = lean_ctor_get(v___y_1886_, 0);
lean_inc(v_fst_1888_);
v_snd_1889_ = lean_ctor_get(v___y_1886_, 1);
lean_inc(v_snd_1889_);
lean_dec(v___y_1886_);
lean_inc_ref(v_value_1675_);
v___x_1890_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1675_, v_fst_1888_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1670_, v___y_1671_, v___x_1890_, v_a_1641_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_object* v___y_1894_; 
if (lean_ptr_tag(v_code_1635_) == 0)
{
lean_object* v_decl_1897_; lean_object* v_k_1898_; size_t v___x_1899_; size_t v___x_1900_; uint8_t v___x_1901_; 
v_decl_1897_ = lean_ctor_get(v_code_1635_, 0);
v_k_1898_ = lean_ctor_get(v_code_1635_, 1);
v___x_1899_ = lean_ptr_addr(v_k_1898_);
v___x_1900_ = lean_ptr_addr(v___y_1673_);
v___x_1901_ = lean_usize_dec_eq(v___x_1899_, v___x_1900_);
if (v___x_1901_ == 0)
{
lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1908_; 
v_isSharedCheck_1908_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1908_ == 0)
{
lean_object* v_unused_1909_; lean_object* v_unused_1910_; 
v_unused_1909_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1910_);
v___x_1903_ = v_code_1635_;
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
else
{
lean_dec(v_code_1635_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1906_; 
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 1, v___y_1673_);
lean_ctor_set(v___x_1903_, 0, v___y_1891_);
v___x_1906_ = v___x_1903_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v___y_1891_);
lean_ctor_set(v_reuseFailAlloc_1907_, 1, v___y_1673_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
v___y_1894_ = v___x_1906_;
goto v___jp_1893_;
}
}
}
else
{
size_t v___x_1911_; size_t v___x_1912_; uint8_t v___x_1913_; 
v___x_1911_ = lean_ptr_addr(v_decl_1897_);
v___x_1912_ = lean_ptr_addr(v___y_1891_);
v___x_1913_ = lean_usize_dec_eq(v___x_1911_, v___x_1912_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1920_; 
v_isSharedCheck_1920_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1920_ == 0)
{
lean_object* v_unused_1921_; lean_object* v_unused_1922_; 
v_unused_1921_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1922_);
v___x_1915_ = v_code_1635_;
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
else
{
lean_dec(v_code_1635_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1918_; 
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 1, v___y_1673_);
lean_ctor_set(v___x_1915_, 0, v___y_1891_);
v___x_1918_ = v___x_1915_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___y_1891_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v___y_1673_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
v___y_1894_ = v___x_1918_;
goto v___jp_1893_;
}
}
}
else
{
lean_dec(v___y_1891_);
lean_dec(v___y_1673_);
v___y_1894_ = v_code_1635_;
goto v___jp_1893_;
}
}
}
else
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
lean_dec(v___y_1891_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v___x_1923_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1924_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1923_);
v___y_1894_ = v___x_1924_;
goto v___jp_1893_;
}
v___jp_1893_:
{
lean_object* v___x_1895_; uint8_t v_tag_1896_; 
v___x_1895_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1889_, v___y_1894_);
lean_dec(v_snd_1889_);
v_tag_1896_ = 0;
struct lean_results_1 _res = {v___x_1895_, v_tag_1896_};
return _res;
}
}
else
{
uint8_t v_tag_1925_; 
lean_dec(v_snd_1889_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1925_ = 1;
struct lean_results_1 _res = {v___y_1891_, v_tag_1925_};
return _res;
}
}
else
{
uint8_t v_tag_1926_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec_ref(v_code_1635_);
v_tag_1926_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1926_};
return _res;
}
}
case 13:
{
lean_object* v___x_1927_; 
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec(v___y_1668_);
lean_dec_ref(v_code_1635_);
v___x_1927_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_1927_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_);
}
case 14:
{
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec(v___y_1668_);
lean_dec_ref(v_code_1635_);
v___y_1656_ = v_a_1638_;
v___y_1657_ = v_a_1639_;
v___y_1658_ = v_a_1640_;
v___y_1659_ = v_a_1641_;
v___y_1660_ = v_a_1642_;
v___y_1661_ = v_a_1643_;
goto v___jp_1655_;
}
case 15:
{
lean_dec(v___y_1673_);
lean_dec(v___y_1671_);
lean_dec(v___y_1668_);
lean_dec_ref(v_code_1635_);
v___y_1656_ = v_a_1638_;
v___y_1657_ = v_a_1639_;
v___y_1658_ = v_a_1640_;
v___y_1659_ = v_a_1641_;
v___y_1660_ = v_a_1642_;
v___y_1661_ = v_a_1643_;
goto v___jp_1655_;
}
default: 
{
lean_object* v___y_1930_; uint8_t v___y_1931_; 
lean_inc(v_value_1675_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_1670_, v___y_1671_, v___y_1668_, v_value_1675_, v_a_1641_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
if (lean_ptr_tag(v_code_1635_) == 0)
{
lean_object* v_decl_1932_; lean_object* v_k_1933_; size_t v___x_1934_; size_t v___x_1935_; uint8_t v___x_1936_; 
v_decl_1932_ = lean_ctor_get(v_code_1635_, 0);
v_k_1933_ = lean_ctor_get(v_code_1635_, 1);
v___x_1934_ = lean_ptr_addr(v_k_1933_);
v___x_1935_ = lean_ptr_addr(v___y_1673_);
v___x_1936_ = lean_usize_dec_eq(v___x_1934_, v___x_1935_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1944_; 
v_isSharedCheck_1944_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1944_ == 0)
{
lean_object* v_unused_1945_; lean_object* v_unused_1946_; 
v_unused_1945_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1945_);
v_unused_1946_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1946_);
v___x_1938_ = v_code_1635_;
v_isShared_1939_ = v_isSharedCheck_1944_;
goto v_resetjp_1937_;
}
else
{
lean_dec(v_code_1635_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1944_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v___x_1941_; 
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 1, v___y_1673_);
lean_ctor_set(v___x_1938_, 0, v___y_1930_);
v___x_1941_ = v___x_1938_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v___y_1930_);
lean_ctor_set(v_reuseFailAlloc_1943_, 1, v___y_1673_);
v___x_1941_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
uint8_t v_tag_1942_; 
v_tag_1942_ = 0;
struct lean_results_1 _res = {v___x_1941_, v_tag_1942_};
return _res;
}
}
}
else
{
size_t v___x_1947_; size_t v___x_1948_; uint8_t v___x_1949_; 
v___x_1947_ = lean_ptr_addr(v_decl_1932_);
v___x_1948_ = lean_ptr_addr(v___y_1930_);
v___x_1949_ = lean_usize_dec_eq(v___x_1947_, v___x_1948_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1957_; 
v_isSharedCheck_1957_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1957_ == 0)
{
lean_object* v_unused_1958_; lean_object* v_unused_1959_; 
v_unused_1958_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1958_);
v_unused_1959_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1959_);
v___x_1951_ = v_code_1635_;
v_isShared_1952_ = v_isSharedCheck_1957_;
goto v_resetjp_1950_;
}
else
{
lean_dec(v_code_1635_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1957_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1954_; 
if (v_isShared_1952_ == 0)
{
lean_ctor_set(v___x_1951_, 1, v___y_1673_);
lean_ctor_set(v___x_1951_, 0, v___y_1930_);
v___x_1954_ = v___x_1951_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___y_1930_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___y_1673_);
v___x_1954_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
uint8_t v_tag_1955_; 
v_tag_1955_ = 0;
struct lean_results_1 _res = {v___x_1954_, v_tag_1955_};
return _res;
}
}
}
else
{
uint8_t v_tag_1960_; 
lean_dec(v___y_1930_);
lean_dec(v___y_1673_);
v_tag_1960_ = 0;
struct lean_results_1 _res = {v_code_1635_, v_tag_1960_};
return _res;
}
}
}
else
{
lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v_tag_1963_; 
lean_dec(v___y_1930_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v___x_1961_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1962_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1961_);
v_tag_1963_ = 0;
struct lean_results_1 _res = {v___x_1962_, v_tag_1963_};
return _res;
}
}
else
{
uint8_t v_tag_1964_; 
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1964_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_1964_};
return _res;
}
}
}
v___jp_1676_:
{
lean_object* v___y_1678_; uint8_t v___y_1679_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_1670_, v___y_1671_, v___y_1668_, v_value_1675_, v___y_1677_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
if (lean_ptr_tag(v_code_1635_) == 0)
{
lean_object* v_decl_1680_; lean_object* v_k_1681_; size_t v___x_1682_; size_t v___x_1683_; uint8_t v___x_1684_; 
v_decl_1680_ = lean_ctor_get(v_code_1635_, 0);
v_k_1681_ = lean_ctor_get(v_code_1635_, 1);
v___x_1682_ = lean_ptr_addr(v_k_1681_);
v___x_1683_ = lean_ptr_addr(v___y_1673_);
v___x_1684_ = lean_usize_dec_eq(v___x_1682_, v___x_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1692_; 
v_isSharedCheck_1692_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1692_ == 0)
{
lean_object* v_unused_1693_; lean_object* v_unused_1694_; 
v_unused_1693_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1693_);
v_unused_1694_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1694_);
v___x_1686_ = v_code_1635_;
v_isShared_1687_ = v_isSharedCheck_1692_;
goto v_resetjp_1685_;
}
else
{
lean_dec(v_code_1635_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1692_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v___x_1689_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 1, v___y_1673_);
lean_ctor_set(v___x_1686_, 0, v___y_1678_);
v___x_1689_ = v___x_1686_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v___y_1678_);
lean_ctor_set(v_reuseFailAlloc_1691_, 1, v___y_1673_);
v___x_1689_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
uint8_t v_tag_1690_; 
v_tag_1690_ = 0;
struct lean_results_1 _res = {v___x_1689_, v_tag_1690_};
return _res;
}
}
}
else
{
size_t v___x_1695_; size_t v___x_1696_; uint8_t v___x_1697_; 
v___x_1695_ = lean_ptr_addr(v_decl_1680_);
v___x_1696_ = lean_ptr_addr(v___y_1678_);
v___x_1697_ = lean_usize_dec_eq(v___x_1695_, v___x_1696_);
if (v___x_1697_ == 0)
{
lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1705_; 
v_isSharedCheck_1705_ = !lean_is_exclusive(v_code_1635_);
if (v_isSharedCheck_1705_ == 0)
{
lean_object* v_unused_1706_; lean_object* v_unused_1707_; 
v_unused_1706_ = lean_ctor_get(v_code_1635_, 1);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_code_1635_, 0);
lean_dec(v_unused_1707_);
v___x_1699_ = v_code_1635_;
v_isShared_1700_ = v_isSharedCheck_1705_;
goto v_resetjp_1698_;
}
else
{
lean_dec(v_code_1635_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1705_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1702_; 
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 1, v___y_1673_);
lean_ctor_set(v___x_1699_, 0, v___y_1678_);
v___x_1702_ = v___x_1699_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v___y_1678_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v___y_1673_);
v___x_1702_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
uint8_t v_tag_1703_; 
v_tag_1703_ = 0;
struct lean_results_1 _res = {v___x_1702_, v_tag_1703_};
return _res;
}
}
}
else
{
uint8_t v_tag_1708_; 
lean_dec(v___y_1678_);
lean_dec(v___y_1673_);
v_tag_1708_ = 0;
struct lean_results_1 _res = {v_code_1635_, v_tag_1708_};
return _res;
}
}
}
else
{
lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v_tag_1711_; 
lean_dec(v___y_1678_);
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v___x_1709_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1710_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1709_);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v___x_1710_, v_tag_1711_};
return _res;
}
}
else
{
uint8_t v_tag_1712_; 
lean_dec(v___y_1673_);
lean_dec_ref(v_code_1635_);
v_tag_1712_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1712_};
return _res;
}
}
}
else
{
lean_dec(v___y_1671_);
lean_dec(v___y_1668_);
lean_dec_ref(v_code_1635_);
struct lean_results_1 _res = {v___y_1673_, v___y_1674_};
return _res;
}
}
else
{
uint8_t v_tag_1965_; 
lean_dec(v___y_1668_);
lean_dec_ref(v_k_1637_);
lean_dec_ref(v_code_1635_);
v_tag_1965_ = 1;
struct lean_results_1 _res = {v___y_1671_, v_tag_1965_};
return _res;
}
}
else
{
uint8_t v_tag_1966_; 
lean_dec(v_value_1666_);
lean_dec_ref(v_k_1637_);
lean_dec_ref(v_decl_1636_);
lean_dec_ref(v_code_1635_);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1668_, v_tag_1966_};
return _res;
}
v___jp_1645_:
{
lean_object* v___x_1648_; uint8_t v_tag_1649_; 
v___x_1648_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1646_, v___y_1647_);
lean_dec_ref(v___y_1646_);
v_tag_1649_ = 0;
struct lean_results_1 _res = {v___x_1648_, v_tag_1649_};
return _res;
}
v___jp_1650_:
{
lean_object* v___x_1653_; uint8_t v_tag_1654_; 
v___x_1653_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1651_, v___y_1652_);
lean_dec_ref(v___y_1651_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1653_, v_tag_1654_};
return _res;
}
v___jp_1655_:
{
lean_object* v___x_1662_; 
v___x_1662_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_1662_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_);
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1(void){
_start:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1968_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1969_ = lean_unsigned_to_nat(44u);
v___x_1970_ = lean_unsigned_to_nat(295u);
v___x_1971_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_1972_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1973_ = l_mkPanicMessageWithDecl(v___x_1972_, v___x_1971_, v___x_1970_, v___x_1969_, v___x_1968_);
return v___x_1973_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3(void){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; 
v___x_1974_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1975_ = lean_unsigned_to_nat(43u);
v___x_1976_ = lean_unsigned_to_nat(267u);
v___x_1977_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_1978_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1979_ = l_mkPanicMessageWithDecl(v___x_1978_, v___x_1977_, v___x_1976_, v___x_1975_, v___x_1974_);
return v___x_1979_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4(void){
_start:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1980_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1981_ = lean_unsigned_to_nat(59u);
v___x_1982_ = lean_unsigned_to_nat(271u);
v___x_1983_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_1984_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1985_ = l_mkPanicMessageWithDecl(v___x_1984_, v___x_1983_, v___x_1982_, v___x_1981_, v___x_1980_);
return v___x_1985_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1986_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1987_ = lean_unsigned_to_nat(59u);
v___x_1988_ = lean_unsigned_to_nat(298u);
v___x_1989_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_1990_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1991_ = l_mkPanicMessageWithDecl(v___x_1990_, v___x_1989_, v___x_1988_, v___x_1987_, v___x_1986_);
return v___x_1991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(lean_object* v_code_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_){
_start:
{
switch(lean_ptr_tag(v_code_1992_))
{
case 0:
{
lean_object* v_decl_2000_; lean_object* v_k_2001_; 
v_decl_2000_ = lean_ctor_get(v_code_1992_, 0);
lean_inc_ref(v_decl_2000_);
v_k_2001_ = lean_ctor_get(v_code_1992_, 1);
lean_inc_ref(v_k_2001_);
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(v_code_1992_, v_decl_2000_, v_k_2001_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
}
case 2:
{
lean_object* v_decl_2004_; lean_object* v_k_2005_; lean_object* v_params_2006_; lean_object* v_value_2007_; uint8_t v___x_2008_; lean_object* v___y_2009_; uint8_t v___y_2010_; 
v_decl_2004_ = lean_ctor_get(v_code_1992_, 0);
v_k_2005_ = lean_ctor_get(v_code_1992_, 1);
v_params_2006_ = lean_ctor_get(v_decl_2004_, 2);
v_value_2007_ = lean_ctor_get(v_decl_2004_, 4);
v___x_2008_ = 1;
lean_inc_ref(v_value_2007_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_value_2007_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2009_ = _res.v0;
v___y_2010_ = _res.v1;
}
if (v___y_2010_ == 0)
{
lean_object* v_currDeclResultType_2011_; lean_object* v___y_2012_; uint8_t v___y_2013_; 
v_currDeclResultType_2011_ = lean_ctor_get(v_a_1993_, 1);
lean_inc_ref(v_params_2006_);
lean_inc_ref(v_currDeclResultType_2011_);
lean_inc_ref(v_decl_2004_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2008_, v_decl_2004_, v_currDeclResultType_2011_, v_params_2006_, v___y_2009_, v_a_1996_);
v___y_2012_ = _res.v0;
v___y_2013_ = _res.v1;
}
if (v___y_2013_ == 0)
{
lean_object* v___y_2014_; uint8_t v___y_2015_; 
lean_inc_ref(v_k_2005_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2005_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2014_ = _res.v0;
v___y_2015_ = _res.v1;
}
if (v___y_2015_ == 0)
{
size_t v___x_2016_; size_t v___x_2017_; uint8_t v___x_2018_; 
v___x_2016_ = lean_ptr_addr(v_k_2005_);
v___x_2017_ = lean_ptr_addr(v___y_2014_);
v___x_2018_ = lean_usize_dec_eq(v___x_2016_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2026_; 
v_isSharedCheck_2026_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2026_ == 0)
{
lean_object* v_unused_2027_; lean_object* v_unused_2028_; 
v_unused_2027_ = lean_ctor_get(v_code_1992_, 1);
lean_dec(v_unused_2027_);
v_unused_2028_ = lean_ctor_get(v_code_1992_, 0);
lean_dec(v_unused_2028_);
v___x_2020_ = v_code_1992_;
v_isShared_2021_ = v_isSharedCheck_2026_;
goto v_resetjp_2019_;
}
else
{
lean_dec(v_code_1992_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2026_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2023_; 
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 1, v___y_2014_);
lean_ctor_set(v___x_2020_, 0, v___y_2012_);
v___x_2023_ = v___x_2020_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v___y_2012_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v___y_2014_);
v___x_2023_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
uint8_t v_tag_2024_; 
v_tag_2024_ = 0;
struct lean_results_1 _res = {v___x_2023_, v_tag_2024_};
return _res;
}
}
}
else
{
size_t v___x_2029_; size_t v___x_2030_; uint8_t v___x_2031_; 
v___x_2029_ = lean_ptr_addr(v_decl_2004_);
v___x_2030_ = lean_ptr_addr(v___y_2012_);
v___x_2031_ = lean_usize_dec_eq(v___x_2029_, v___x_2030_);
if (v___x_2031_ == 0)
{
lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2039_; 
v_isSharedCheck_2039_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2039_ == 0)
{
lean_object* v_unused_2040_; lean_object* v_unused_2041_; 
v_unused_2040_ = lean_ctor_get(v_code_1992_, 1);
lean_dec(v_unused_2040_);
v_unused_2041_ = lean_ctor_get(v_code_1992_, 0);
lean_dec(v_unused_2041_);
v___x_2033_ = v_code_1992_;
v_isShared_2034_ = v_isSharedCheck_2039_;
goto v_resetjp_2032_;
}
else
{
lean_dec(v_code_1992_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2039_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2036_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 1, v___y_2014_);
lean_ctor_set(v___x_2033_, 0, v___y_2012_);
v___x_2036_ = v___x_2033_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v___y_2012_);
lean_ctor_set(v_reuseFailAlloc_2038_, 1, v___y_2014_);
v___x_2036_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
uint8_t v_tag_2037_; 
v_tag_2037_ = 0;
struct lean_results_1 _res = {v___x_2036_, v_tag_2037_};
return _res;
}
}
}
else
{
uint8_t v_tag_2042_; 
lean_dec(v___y_2014_);
lean_dec(v___y_2012_);
v_tag_2042_ = 0;
struct lean_results_1 _res = {v_code_1992_, v_tag_2042_};
return _res;
}
}
}
else
{
lean_dec(v___y_2012_);
lean_dec_ref_known(v_code_1992_, 2);
struct lean_results_1 _res = {v___y_2014_, v___y_2015_};
return _res;
}
}
else
{
uint8_t v_tag_2043_; 
lean_dec_ref_known(v_code_1992_, 2);
v_tag_2043_ = 1;
struct lean_results_1 _res = {v___y_2012_, v_tag_2043_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1992_, 2);
struct lean_results_1 _res = {v___y_2009_, v___y_2010_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_2044_; lean_object* v_args_2045_; uint8_t v___x_2046_; lean_object* v___y_2047_; uint8_t v___y_2048_; 
v_fvarId_2044_ = lean_ctor_get(v_code_1992_, 0);
v_args_2045_ = lean_ctor_get(v_code_1992_, 1);
v___x_2046_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_2046_, v_fvarId_2044_, v_a_1996_);
v___y_2047_ = _res.v0;
v___y_2048_ = _res.v1;
}
if (v___y_2048_ == 0)
{
if (lean_obj_tag(v___y_2047_) == 1)
{
lean_object* v_val_2049_; lean_object* v_params_2050_; lean_object* v___f_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; 
v_val_2049_ = lean_ctor_get(v___y_2047_, 0);
lean_inc(v_val_2049_);
lean_dec_ref_known(v___y_2047_, 1);
v_params_2050_ = lean_ctor_get(v_val_2049_, 2);
lean_inc_ref(v_params_2050_);
lean_dec(v_val_2049_);
v___f_2051_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2051_, 0, v_params_2050_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2045_, v___f_2051_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_object* v_fst_2054_; lean_object* v_snd_2055_; lean_object* v___y_2057_; uint8_t v___x_2060_; 
v_fst_2054_ = lean_ctor_get(v___y_2052_, 0);
lean_inc(v_fst_2054_);
v_snd_2055_ = lean_ctor_get(v___y_2052_, 1);
lean_inc(v_snd_2055_);
lean_dec(v___y_2052_);
v___x_2060_ = l_Lean_instBEqFVarId_beq(v_fvarId_2044_, v_fvarId_2044_);
if (v___x_2060_ == 0)
{
lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2067_; 
lean_inc(v_fvarId_2044_);
v_isSharedCheck_2067_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2067_ == 0)
{
lean_object* v_unused_2068_; lean_object* v_unused_2069_; 
v_unused_2068_ = lean_ctor_get(v_code_1992_, 1);
lean_dec(v_unused_2068_);
v_unused_2069_ = lean_ctor_get(v_code_1992_, 0);
lean_dec(v_unused_2069_);
v___x_2062_ = v_code_1992_;
v_isShared_2063_ = v_isSharedCheck_2067_;
goto v_resetjp_2061_;
}
else
{
lean_dec(v_code_1992_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2067_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v___x_2065_; 
if (v_isShared_2063_ == 0)
{
lean_ctor_set(v___x_2062_, 1, v_fst_2054_);
v___x_2065_ = v___x_2062_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v_fvarId_2044_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v_fst_2054_);
v___x_2065_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
v___y_2057_ = v___x_2065_;
goto v___jp_2056_;
}
}
}
else
{
size_t v___x_2070_; size_t v___x_2071_; uint8_t v___x_2072_; 
v___x_2070_ = lean_ptr_addr(v_args_2045_);
v___x_2071_ = lean_ptr_addr(v_fst_2054_);
v___x_2072_ = lean_usize_dec_eq(v___x_2070_, v___x_2071_);
if (v___x_2072_ == 0)
{
lean_object* v___x_2074_; uint8_t v_isShared_2075_; uint8_t v_isSharedCheck_2079_; 
lean_inc(v_fvarId_2044_);
v_isSharedCheck_2079_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2079_ == 0)
{
lean_object* v_unused_2080_; lean_object* v_unused_2081_; 
v_unused_2080_ = lean_ctor_get(v_code_1992_, 1);
lean_dec(v_unused_2080_);
v_unused_2081_ = lean_ctor_get(v_code_1992_, 0);
lean_dec(v_unused_2081_);
v___x_2074_ = v_code_1992_;
v_isShared_2075_ = v_isSharedCheck_2079_;
goto v_resetjp_2073_;
}
else
{
lean_dec(v_code_1992_);
v___x_2074_ = lean_box(0);
v_isShared_2075_ = v_isSharedCheck_2079_;
goto v_resetjp_2073_;
}
v_resetjp_2073_:
{
lean_object* v___x_2077_; 
if (v_isShared_2075_ == 0)
{
lean_ctor_set(v___x_2074_, 1, v_fst_2054_);
v___x_2077_ = v___x_2074_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_fvarId_2044_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_fst_2054_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
v___y_2057_ = v___x_2077_;
goto v___jp_2056_;
}
}
}
else
{
lean_dec(v_fst_2054_);
v___y_2057_ = v_code_1992_;
goto v___jp_2056_;
}
}
v___jp_2056_:
{
lean_object* v___x_2058_; uint8_t v_tag_2059_; 
v___x_2058_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2055_, v___y_2057_);
lean_dec(v_snd_2055_);
v_tag_2059_ = 0;
struct lean_results_1 _res = {v___x_2058_, v_tag_2059_};
return _res;
}
}
else
{
uint8_t v_tag_2082_; 
lean_dec_ref_known(v_code_1992_, 2);
v_tag_2082_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2082_};
return _res;
}
}
else
{
lean_object* v___x_2083_; 
lean_dec(v___y_2047_);
lean_dec_ref_known(v_code_1992_, 2);
v___x_2083_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2083_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
}
}
else
{
uint8_t v_tag_2086_; 
lean_dec_ref_known(v_code_1992_, 2);
v_tag_2086_ = 1;
struct lean_results_1 _res = {v___y_2047_, v_tag_2086_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2087_; lean_object* v_typeName_2088_; lean_object* v_resultType_2089_; lean_object* v_discr_2090_; lean_object* v_alts_2091_; uint8_t v___x_2092_; lean_object* v___x_2093_; lean_object* v___y_2094_; uint8_t v___y_2095_; 
v_cases_2087_ = lean_ctor_get(v_code_1992_, 0);
v_typeName_2088_ = lean_ctor_get(v_cases_2087_, 0);
lean_inc(v_typeName_2088_);
v_resultType_2089_ = lean_ctor_get(v_cases_2087_, 1);
lean_inc_ref(v_resultType_2089_);
v_discr_2090_ = lean_ctor_get(v_cases_2087_, 2);
lean_inc(v_discr_2090_);
v_alts_2091_ = lean_ctor_get(v_cases_2087_, 3);
lean_inc_ref_n(v_alts_2091_, 2);
v___x_2092_ = 1;
v___x_2093_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(v___x_2093_, v_alts_2091_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2094_ = _res.v0;
v___y_2095_ = _res.v1;
}
if (v___y_2095_ == 0)
{
lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___y_2098_; uint8_t v___y_2099_; 
v___x_2096_ = lean_box(0);
lean_inc(v_typeName_2088_);
v___x_2097_ = l_Lean_mkConst(v_typeName_2088_, v___x_2096_);
lean_inc(v_discr_2090_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_discr_2090_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2098_ = _res.v0;
v___y_2099_ = _res.v1;
}
if (v___y_2099_ == 0)
{
uint8_t v___x_2100_; 
v___x_2100_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2098_, v___x_2097_);
if (v___x_2100_ == 0)
{
lean_object* v___y_2101_; uint8_t v___y_2102_; 
lean_inc_ref(v___x_2097_);
lean_inc(v_discr_2090_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_discr_2090_, v___y_2098_, v___x_2097_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2101_ = _res.v0;
v___y_2102_ = _res.v1;
}
if (v___y_2102_ == 0)
{
lean_object* v___x_2103_; lean_object* v___y_2104_; uint8_t v___y_2105_; 
v___x_2103_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2092_, v___x_2103_, v___x_2097_, v___y_2101_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2104_ = _res.v0;
v___y_2105_ = _res.v1;
}
if (v___y_2105_ == 0)
{
lean_object* v_fvarId_2106_; lean_object* v___y_2107_; uint8_t v___y_2108_; 
v_fvarId_2106_ = lean_ctor_get(v___y_2104_, 0);
lean_inc(v_fvarId_2106_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(v_typeName_2088_, v___y_2094_, v_alts_2091_, v_resultType_2089_, v_discr_2090_, v_code_1992_, v_fvarId_2106_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2107_ = _res.v0;
v___y_2108_ = _res.v1;
}
lean_dec(v_discr_2090_);
lean_dec_ref(v_resultType_2089_);
lean_dec_ref(v_alts_2091_);
if (v___y_2108_ == 0)
{
lean_object* v___x_2109_; uint8_t v_tag_2110_; 
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___y_2104_);
lean_ctor_set(v___x_2109_, 1, v___y_2107_);
v_tag_2110_ = 0;
struct lean_results_1 _res = {v___x_2109_, v_tag_2110_};
return _res;
}
else
{
lean_dec(v___y_2104_);
struct lean_results_1 _res = {v___y_2107_, v___y_2108_};
return _res;
}
}
else
{
uint8_t v_tag_2111_; 
lean_dec(v___y_2094_);
lean_dec_ref(v_alts_2091_);
lean_dec(v_discr_2090_);
lean_dec_ref(v_resultType_2089_);
lean_dec(v_typeName_2088_);
lean_dec_ref_known(v_code_1992_, 1);
v_tag_2111_ = 1;
struct lean_results_1 _res = {v___y_2104_, v_tag_2111_};
return _res;
}
}
else
{
uint8_t v_tag_2112_; 
lean_dec_ref(v___x_2097_);
lean_dec(v___y_2094_);
lean_dec_ref(v_alts_2091_);
lean_dec(v_discr_2090_);
lean_dec_ref(v_resultType_2089_);
lean_dec(v_typeName_2088_);
lean_dec_ref_known(v_code_1992_, 1);
v_tag_2112_ = 1;
struct lean_results_1 _res = {v___y_2101_, v_tag_2112_};
return _res;
}
}
else
{
lean_object* v___y_2113_; uint8_t v___y_2114_; 
lean_dec(v___y_2098_);
lean_dec_ref(v___x_2097_);
lean_inc(v_discr_2090_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(v_typeName_2088_, v___y_2094_, v_alts_2091_, v_resultType_2089_, v_discr_2090_, v_code_1992_, v_discr_2090_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
lean_dec(v_discr_2090_);
lean_dec_ref(v_resultType_2089_);
lean_dec_ref(v_alts_2091_);
struct lean_results_1 _res = {v___y_2113_, v___y_2114_};
return _res;
}
}
else
{
uint8_t v_tag_2115_; 
lean_dec_ref(v___x_2097_);
lean_dec(v___y_2094_);
lean_dec_ref(v_alts_2091_);
lean_dec(v_discr_2090_);
lean_dec_ref(v_resultType_2089_);
lean_dec(v_typeName_2088_);
lean_dec_ref_known(v_code_1992_, 1);
v_tag_2115_ = 1;
struct lean_results_1 _res = {v___y_2098_, v_tag_2115_};
return _res;
}
}
else
{
uint8_t v_tag_2116_; 
lean_dec_ref(v_alts_2091_);
lean_dec(v_discr_2090_);
lean_dec_ref(v_resultType_2089_);
lean_dec(v_typeName_2088_);
lean_dec_ref_known(v_code_1992_, 1);
v_tag_2116_ = 1;
struct lean_results_1 _res = {v___y_2094_, v_tag_2116_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_2117_; lean_object* v_currDeclResultType_2118_; lean_object* v___y_2119_; uint8_t v___y_2120_; 
v_fvarId_2117_ = lean_ctor_get(v_code_1992_, 0);
lean_inc_n(v_fvarId_2117_, 2);
v_currDeclResultType_2118_ = lean_ctor_get(v_a_1993_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_2117_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2119_ = _res.v0;
v___y_2120_ = _res.v1;
}
if (v___y_2120_ == 0)
{
uint8_t v___x_2121_; 
v___x_2121_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2119_, v_currDeclResultType_2118_);
if (v___x_2121_ == 0)
{
lean_object* v___y_2122_; uint8_t v___y_2123_; 
lean_inc_ref(v_currDeclResultType_2118_);
lean_inc(v_fvarId_2117_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_2117_, v___y_2119_, v_currDeclResultType_2118_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2122_ = _res.v0;
v___y_2123_ = _res.v1;
}
if (v___y_2123_ == 0)
{
uint8_t v___x_2124_; lean_object* v___x_2125_; lean_object* v___y_2126_; uint8_t v___y_2127_; 
v___x_2124_ = 1;
v___x_2125_ = lean_box(0);
lean_inc_ref(v_currDeclResultType_2118_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2124_, v___x_2125_, v_currDeclResultType_2118_, v___y_2122_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
lean_object* v_fvarId_2128_; lean_object* v___y_2129_; uint8_t v___y_2130_; 
v_fvarId_2128_ = lean_ctor_get(v___y_2126_, 0);
lean_inc(v_fvarId_2128_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(v_fvarId_2117_, v_code_1992_, v_fvarId_2128_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2129_ = _res.v0;
v___y_2130_ = _res.v1;
}
lean_dec(v_fvarId_2117_);
if (v___y_2130_ == 0)
{
lean_object* v___x_2131_; uint8_t v_tag_2132_; 
v___x_2131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___y_2126_);
lean_ctor_set(v___x_2131_, 1, v___y_2129_);
v_tag_2132_ = 0;
struct lean_results_1 _res = {v___x_2131_, v_tag_2132_};
return _res;
}
else
{
lean_dec(v___y_2126_);
struct lean_results_1 _res = {v___y_2129_, v___y_2130_};
return _res;
}
}
else
{
uint8_t v_tag_2133_; 
lean_dec_ref_known(v_code_1992_, 1);
lean_dec(v_fvarId_2117_);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v___y_2126_, v_tag_2133_};
return _res;
}
}
else
{
uint8_t v_tag_2134_; 
lean_dec_ref_known(v_code_1992_, 1);
lean_dec(v_fvarId_2117_);
v_tag_2134_ = 1;
struct lean_results_1 _res = {v___y_2122_, v_tag_2134_};
return _res;
}
}
else
{
lean_object* v___y_2135_; uint8_t v___y_2136_; 
lean_dec(v___y_2119_);
lean_inc(v_fvarId_2117_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(v_fvarId_2117_, v_code_1992_, v_fvarId_2117_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2135_ = _res.v0;
v___y_2136_ = _res.v1;
}
lean_dec(v_fvarId_2117_);
struct lean_results_1 _res = {v___y_2135_, v___y_2136_};
return _res;
}
}
else
{
uint8_t v_tag_2137_; 
lean_dec_ref_known(v_code_1992_, 1);
lean_dec(v_fvarId_2117_);
v_tag_2137_ = 1;
struct lean_results_1 _res = {v___y_2119_, v_tag_2137_};
return _res;
}
}
case 6:
{
lean_object* v_type_2138_; lean_object* v_currDeclResultType_2139_; size_t v___x_2140_; size_t v___x_2141_; uint8_t v___x_2142_; 
v_type_2138_ = lean_ctor_get(v_code_1992_, 0);
v_currDeclResultType_2139_ = lean_ctor_get(v_a_1993_, 1);
v___x_2140_ = lean_ptr_addr(v_type_2138_);
v___x_2141_ = lean_ptr_addr(v_currDeclResultType_2139_);
v___x_2142_ = lean_usize_dec_eq(v___x_2140_, v___x_2141_);
if (v___x_2142_ == 0)
{
lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2150_; 
v_isSharedCheck_2150_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2150_ == 0)
{
lean_object* v_unused_2151_; 
v_unused_2151_ = lean_ctor_get(v_code_1992_, 0);
lean_dec(v_unused_2151_);
v___x_2144_ = v_code_1992_;
v_isShared_2145_ = v_isSharedCheck_2150_;
goto v_resetjp_2143_;
}
else
{
lean_dec(v_code_1992_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2150_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2147_; 
lean_inc_ref(v_currDeclResultType_2139_);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 0, v_currDeclResultType_2139_);
v___x_2147_ = v___x_2144_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_currDeclResultType_2139_);
v___x_2147_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
uint8_t v_tag_2148_; 
v_tag_2148_ = 0;
struct lean_results_1 _res = {v___x_2147_, v_tag_2148_};
return _res;
}
}
}
else
{
uint8_t v_tag_2152_; 
v_tag_2152_ = 0;
struct lean_results_1 _res = {v_code_1992_, v_tag_2152_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_2153_; lean_object* v_i_2154_; lean_object* v_y_2155_; lean_object* v_k_2156_; lean_object* v___y_2157_; uint8_t v___y_2158_; 
v_fvarId_2153_ = lean_ctor_get(v_code_1992_, 0);
lean_inc(v_fvarId_2153_);
v_i_2154_ = lean_ctor_get(v_code_1992_, 1);
lean_inc(v_i_2154_);
v_y_2155_ = lean_ctor_get(v_code_1992_, 2);
lean_inc(v_y_2155_);
v_k_2156_ = lean_ctor_get(v_code_1992_, 3);
lean_inc_ref_n(v_k_2156_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2156_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2157_ = _res.v0;
v___y_2158_ = _res.v1;
}
if (v___y_2158_ == 0)
{
lean_object* v___x_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; 
v___x_2159_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11);
lean_inc(v_y_2155_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_y_2155_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
if (v___y_2161_ == 0)
{
uint8_t v___x_2162_; 
v___x_2162_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2160_, v___x_2159_);
if (v___x_2162_ == 0)
{
lean_object* v___y_2163_; uint8_t v___y_2164_; 
lean_inc(v_y_2155_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_y_2155_, v___y_2160_, v___x_2159_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2163_ = _res.v0;
v___y_2164_ = _res.v1;
}
if (v___y_2164_ == 0)
{
uint8_t v___x_2165_; lean_object* v___x_2166_; lean_object* v___y_2167_; uint8_t v___y_2168_; 
v___x_2165_ = 1;
v___x_2166_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2165_, v___x_2166_, v___x_2159_, v___y_2163_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2167_ = _res.v0;
v___y_2168_ = _res.v1;
}
if (v___y_2168_ == 0)
{
lean_object* v_fvarId_2169_; lean_object* v___y_2170_; uint8_t v___y_2171_; 
v_fvarId_2169_ = lean_ctor_get(v___y_2167_, 0);
lean_inc(v_fvarId_2169_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(v_fvarId_2153_, v_i_2154_, v___y_2157_, v_y_2155_, v_k_2156_, v_code_1992_, v_fvarId_2169_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
lean_dec_ref(v_k_2156_);
lean_dec(v_y_2155_);
if (v___y_2171_ == 0)
{
lean_object* v___x_2172_; uint8_t v_tag_2173_; 
v___x_2172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___y_2167_);
lean_ctor_set(v___x_2172_, 1, v___y_2170_);
v_tag_2173_ = 0;
struct lean_results_1 _res = {v___x_2172_, v_tag_2173_};
return _res;
}
else
{
lean_dec(v___y_2167_);
struct lean_results_1 _res = {v___y_2170_, v___y_2171_};
return _res;
}
}
else
{
uint8_t v_tag_2174_; 
lean_dec(v___y_2157_);
lean_dec_ref(v_k_2156_);
lean_dec(v_y_2155_);
lean_dec(v_i_2154_);
lean_dec(v_fvarId_2153_);
lean_dec_ref_known(v_code_1992_, 4);
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___y_2167_, v_tag_2174_};
return _res;
}
}
else
{
uint8_t v_tag_2175_; 
lean_dec(v___y_2157_);
lean_dec_ref(v_k_2156_);
lean_dec(v_y_2155_);
lean_dec(v_i_2154_);
lean_dec(v_fvarId_2153_);
lean_dec_ref_known(v_code_1992_, 4);
v_tag_2175_ = 1;
struct lean_results_1 _res = {v___y_2163_, v_tag_2175_};
return _res;
}
}
else
{
lean_object* v___y_2176_; uint8_t v___y_2177_; 
lean_dec(v___y_2160_);
lean_inc(v_y_2155_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(v_fvarId_2153_, v_i_2154_, v___y_2157_, v_y_2155_, v_k_2156_, v_code_1992_, v_y_2155_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2176_ = _res.v0;
v___y_2177_ = _res.v1;
}
lean_dec_ref(v_k_2156_);
lean_dec(v_y_2155_);
struct lean_results_1 _res = {v___y_2176_, v___y_2177_};
return _res;
}
}
else
{
uint8_t v_tag_2178_; 
lean_dec(v___y_2157_);
lean_dec_ref(v_k_2156_);
lean_dec(v_y_2155_);
lean_dec(v_i_2154_);
lean_dec(v_fvarId_2153_);
lean_dec_ref_known(v_code_1992_, 4);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v___y_2160_, v_tag_2178_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2156_);
lean_dec(v_y_2155_);
lean_dec(v_i_2154_);
lean_dec(v_fvarId_2153_);
lean_dec_ref_known(v_code_1992_, 4);
struct lean_results_1 _res = {v___y_2157_, v___y_2158_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_2179_; lean_object* v_i_2180_; lean_object* v_offset_2181_; lean_object* v_y_2182_; lean_object* v_ty_2183_; lean_object* v_k_2184_; lean_object* v___y_2185_; uint8_t v___y_2186_; 
v_fvarId_2179_ = lean_ctor_get(v_code_1992_, 0);
lean_inc(v_fvarId_2179_);
v_i_2180_ = lean_ctor_get(v_code_1992_, 1);
lean_inc(v_i_2180_);
v_offset_2181_ = lean_ctor_get(v_code_1992_, 2);
lean_inc(v_offset_2181_);
v_y_2182_ = lean_ctor_get(v_code_1992_, 3);
lean_inc(v_y_2182_);
v_ty_2183_ = lean_ctor_get(v_code_1992_, 4);
lean_inc_ref(v_ty_2183_);
v_k_2184_ = lean_ctor_get(v_code_1992_, 5);
lean_inc_ref_n(v_k_2184_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2184_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2185_ = _res.v0;
v___y_2186_ = _res.v1;
}
if (v___y_2186_ == 0)
{
lean_object* v___y_2187_; uint8_t v___y_2188_; 
lean_inc(v_y_2182_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_y_2182_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2187_ = _res.v0;
v___y_2188_ = _res.v1;
}
if (v___y_2188_ == 0)
{
uint8_t v___x_2189_; 
v___x_2189_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2187_, v_ty_2183_);
if (v___x_2189_ == 0)
{
lean_object* v___y_2190_; uint8_t v___y_2191_; 
lean_inc_ref(v_ty_2183_);
lean_inc(v_y_2182_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_y_2182_, v___y_2187_, v_ty_2183_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2190_ = _res.v0;
v___y_2191_ = _res.v1;
}
if (v___y_2191_ == 0)
{
uint8_t v___x_2192_; lean_object* v___x_2193_; lean_object* v___y_2194_; uint8_t v___y_2195_; 
v___x_2192_ = 1;
v___x_2193_ = lean_box(0);
lean_inc_ref(v_ty_2183_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2192_, v___x_2193_, v_ty_2183_, v___y_2190_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2194_ = _res.v0;
v___y_2195_ = _res.v1;
}
if (v___y_2195_ == 0)
{
lean_object* v_fvarId_2196_; lean_object* v___y_2197_; uint8_t v___y_2198_; 
v_fvarId_2196_ = lean_ctor_get(v___y_2194_, 0);
lean_inc(v_fvarId_2196_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(v_fvarId_2179_, v_i_2180_, v_offset_2181_, v_ty_2183_, v___y_2185_, v_y_2182_, v_k_2184_, v_code_1992_, v_fvarId_2196_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2197_ = _res.v0;
v___y_2198_ = _res.v1;
}
lean_dec_ref(v_k_2184_);
lean_dec(v_y_2182_);
if (v___y_2198_ == 0)
{
lean_object* v___x_2199_; uint8_t v_tag_2200_; 
v___x_2199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2199_, 0, v___y_2194_);
lean_ctor_set(v___x_2199_, 1, v___y_2197_);
v_tag_2200_ = 0;
struct lean_results_1 _res = {v___x_2199_, v_tag_2200_};
return _res;
}
else
{
lean_dec(v___y_2194_);
struct lean_results_1 _res = {v___y_2197_, v___y_2198_};
return _res;
}
}
else
{
uint8_t v_tag_2201_; 
lean_dec(v___y_2185_);
lean_dec_ref(v_k_2184_);
lean_dec_ref(v_ty_2183_);
lean_dec(v_y_2182_);
lean_dec(v_offset_2181_);
lean_dec(v_i_2180_);
lean_dec_ref_known(v_code_1992_, 6);
lean_dec(v_fvarId_2179_);
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2194_, v_tag_2201_};
return _res;
}
}
else
{
uint8_t v_tag_2202_; 
lean_dec(v___y_2185_);
lean_dec_ref(v_k_2184_);
lean_dec_ref(v_ty_2183_);
lean_dec(v_y_2182_);
lean_dec(v_offset_2181_);
lean_dec(v_i_2180_);
lean_dec_ref_known(v_code_1992_, 6);
lean_dec(v_fvarId_2179_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2190_, v_tag_2202_};
return _res;
}
}
else
{
lean_object* v___y_2203_; uint8_t v___y_2204_; 
lean_dec(v___y_2187_);
lean_inc(v_y_2182_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(v_fvarId_2179_, v_i_2180_, v_offset_2181_, v_ty_2183_, v___y_2185_, v_y_2182_, v_k_2184_, v_code_1992_, v_y_2182_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2203_ = _res.v0;
v___y_2204_ = _res.v1;
}
lean_dec_ref(v_k_2184_);
lean_dec(v_y_2182_);
struct lean_results_1 _res = {v___y_2203_, v___y_2204_};
return _res;
}
}
else
{
uint8_t v_tag_2205_; 
lean_dec(v___y_2185_);
lean_dec_ref(v_k_2184_);
lean_dec_ref(v_ty_2183_);
lean_dec(v_y_2182_);
lean_dec(v_offset_2181_);
lean_dec(v_i_2180_);
lean_dec_ref_known(v_code_1992_, 6);
lean_dec(v_fvarId_2179_);
v_tag_2205_ = 1;
struct lean_results_1 _res = {v___y_2187_, v_tag_2205_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2184_);
lean_dec_ref(v_ty_2183_);
lean_dec(v_y_2182_);
lean_dec(v_offset_2181_);
lean_dec(v_i_2180_);
lean_dec_ref_known(v_code_1992_, 6);
lean_dec(v_fvarId_2179_);
struct lean_results_1 _res = {v___y_2185_, v___y_2186_};
return _res;
}
}
case 14:
{
lean_object* v_results_2206_; lean_object* v_fn_2207_; lean_object* v_args_2208_; lean_object* v_k_2209_; lean_object* v___x_2211_; uint8_t v_isShared_2212_; uint8_t v_isSharedCheck_2234_; 
v_results_2206_ = lean_ctor_get(v_code_1992_, 0);
v_fn_2207_ = lean_ctor_get(v_code_1992_, 1);
v_args_2208_ = lean_ctor_get(v_code_1992_, 2);
v_k_2209_ = lean_ctor_get(v_code_1992_, 3);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2234_ == 0)
{
v___x_2211_ = v_code_1992_;
v_isShared_2212_ = v_isSharedCheck_2234_;
goto v_resetjp_2210_;
}
else
{
lean_inc(v_k_2209_);
lean_inc(v_args_2208_);
lean_inc(v_fn_2207_);
lean_inc(v_results_2206_);
lean_dec(v_code_1992_);
v___x_2211_ = lean_box(0);
v_isShared_2212_ = v_isSharedCheck_2234_;
goto v_resetjp_2210_;
}
v_resetjp_2210_:
{
lean_object* v___y_2213_; uint8_t v___y_2214_; 
lean_inc(v_fn_2207_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_2207_, v_a_1998_);
v___y_2213_ = _res.v0;
v___y_2214_ = _res.v1;
}
if (v___y_2214_ == 0)
{
if (lean_obj_tag(v___y_2213_) == 1)
{
lean_object* v_val_2215_; lean_object* v___y_2216_; uint8_t v___y_2217_; 
v_val_2215_ = lean_ctor_get(v___y_2213_, 0);
lean_inc(v_val_2215_);
lean_dec_ref_known(v___y_2213_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2209_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2216_ = _res.v0;
v___y_2217_ = _res.v1;
}
if (v___y_2217_ == 0)
{
lean_object* v_params_2218_; lean_object* v___f_2219_; lean_object* v___y_2220_; uint8_t v___y_2221_; 
v_params_2218_ = lean_ctor_get(v_val_2215_, 3);
lean_inc_ref(v_params_2218_);
lean_dec(v_val_2215_);
v___f_2219_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed), 2, 1);
lean_closure_set(v___f_2219_, 0, v_params_2218_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2208_, v___f_2219_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
lean_dec_ref(v_args_2208_);
if (v___y_2221_ == 0)
{
lean_object* v_fst_2222_; lean_object* v_snd_2223_; lean_object* v___x_2225_; 
v_fst_2222_ = lean_ctor_get(v___y_2220_, 0);
lean_inc(v_fst_2222_);
v_snd_2223_ = lean_ctor_get(v___y_2220_, 1);
lean_inc(v_snd_2223_);
lean_dec(v___y_2220_);
if (v_isShared_2212_ == 0)
{
lean_ctor_set(v___x_2211_, 3, v___y_2216_);
lean_ctor_set(v___x_2211_, 2, v_fst_2222_);
v___x_2225_ = v___x_2211_;
goto v_reusejp_2224_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v_results_2206_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v_fn_2207_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_fst_2222_);
lean_ctor_set(v_reuseFailAlloc_2228_, 3, v___y_2216_);
v___x_2225_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2224_;
}
v_reusejp_2224_:
{
lean_object* v___x_2226_; uint8_t v_tag_2227_; 
v___x_2226_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2223_, v___x_2225_);
lean_dec(v_snd_2223_);
v_tag_2227_ = 0;
struct lean_results_1 _res = {v___x_2226_, v_tag_2227_};
return _res;
}
}
else
{
uint8_t v_tag_2229_; 
lean_dec(v___y_2216_);
lean_del_object(v___x_2211_);
lean_dec(v_fn_2207_);
lean_dec_ref(v_results_2206_);
v_tag_2229_ = 1;
struct lean_results_1 _res = {v___y_2220_, v_tag_2229_};
return _res;
}
}
else
{
lean_dec(v_val_2215_);
lean_del_object(v___x_2211_);
lean_dec_ref(v_args_2208_);
lean_dec(v_fn_2207_);
lean_dec_ref(v_results_2206_);
struct lean_results_1 _res = {v___y_2216_, v___y_2217_};
return _res;
}
}
else
{
lean_object* v___x_2230_; 
lean_dec(v___y_2213_);
lean_del_object(v___x_2211_);
lean_dec_ref(v_k_2209_);
lean_dec_ref(v_args_2208_);
lean_dec(v_fn_2207_);
lean_dec_ref(v_results_2206_);
v___x_2230_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2230_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
}
}
else
{
uint8_t v_tag_2233_; 
lean_del_object(v___x_2211_);
lean_dec_ref(v_k_2209_);
lean_dec_ref(v_args_2208_);
lean_dec(v_fn_2207_);
lean_dec_ref(v_results_2206_);
v_tag_2233_ = 1;
struct lean_results_1 _res = {v___y_2213_, v_tag_2233_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_2235_; lean_object* v___x_2237_; uint8_t v_isShared_2238_; uint8_t v_isSharedCheck_2260_; 
v_args_2235_ = lean_ctor_get(v_code_1992_, 0);
v_isSharedCheck_2260_ = !lean_is_exclusive(v_code_1992_);
if (v_isSharedCheck_2260_ == 0)
{
v___x_2237_ = v_code_1992_;
v_isShared_2238_ = v_isSharedCheck_2260_;
goto v_resetjp_2236_;
}
else
{
lean_inc(v_args_2235_);
lean_dec(v_code_1992_);
v___x_2237_ = lean_box(0);
v_isShared_2238_ = v_isSharedCheck_2260_;
goto v_resetjp_2236_;
}
v_resetjp_2236_:
{
lean_object* v_currDecl_2239_; lean_object* v___x_2240_; lean_object* v___y_2241_; uint8_t v___y_2242_; 
v_currDecl_2239_ = lean_ctor_get(v_a_1993_, 0);
v___x_2240_ = l_Lean_instInhabitedExpr;
lean_inc(v_currDecl_2239_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_currDecl_2239_, v_a_1998_);
v___y_2241_ = _res.v0;
v___y_2242_ = _res.v1;
}
if (v___y_2242_ == 0)
{
if (lean_obj_tag(v___y_2241_) == 1)
{
lean_object* v_val_2243_; lean_object* v___x_2244_; lean_object* v___f_2245_; lean_object* v___y_2246_; uint8_t v___y_2247_; 
v_val_2243_ = lean_ctor_get(v___y_2241_, 0);
lean_inc(v_val_2243_);
lean_dec_ref_known(v___y_2241_, 1);
v___x_2244_ = l_Lean_Compiler_LCNF_ResultLayout_types(v_val_2243_);
v___f_2245_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6___boxed), 3, 2);
lean_closure_set(v___f_2245_, 0, v___x_2240_);
lean_closure_set(v___f_2245_, 1, v___x_2244_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2235_, v___f_2245_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v___y_2246_ = _res.v0;
v___y_2247_ = _res.v1;
}
lean_dec_ref(v_args_2235_);
if (v___y_2247_ == 0)
{
lean_object* v_fst_2248_; lean_object* v_snd_2249_; lean_object* v___x_2251_; 
v_fst_2248_ = lean_ctor_get(v___y_2246_, 0);
lean_inc(v_fst_2248_);
v_snd_2249_ = lean_ctor_get(v___y_2246_, 1);
lean_inc(v_snd_2249_);
lean_dec(v___y_2246_);
if (v_isShared_2238_ == 0)
{
lean_ctor_set(v___x_2237_, 0, v_fst_2248_);
v___x_2251_ = v___x_2237_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v_fst_2248_);
v___x_2251_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
lean_object* v___x_2252_; uint8_t v_tag_2253_; 
v___x_2252_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2249_, v___x_2251_);
lean_dec(v_snd_2249_);
v_tag_2253_ = 0;
struct lean_results_1 _res = {v___x_2252_, v_tag_2253_};
return _res;
}
}
else
{
uint8_t v_tag_2255_; 
lean_del_object(v___x_2237_);
v_tag_2255_ = 1;
struct lean_results_1 _res = {v___y_2246_, v_tag_2255_};
return _res;
}
}
else
{
lean_object* v___x_2256_; 
lean_dec(v___y_2241_);
lean_del_object(v___x_2237_);
lean_dec_ref(v_args_2235_);
v___x_2256_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2256_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
}
}
else
{
uint8_t v_tag_2259_; 
lean_del_object(v___x_2237_);
lean_dec_ref(v_args_2235_);
v_tag_2259_ = 1;
struct lean_results_1 _res = {v___y_2241_, v_tag_2259_};
return _res;
}
}
}
default: 
{
lean_object* v___x_2261_; 
lean_dec_ref(v_code_1992_);
v___x_2261_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2261_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___boxed(lean_object* v_code_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_){
_start:
{
lean_object* v_res_2272_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_code_2264_, v_a_2265_, v_a_2266_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_);
v_res_2272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2272_, 0, _res.v0);
}
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
lean_dec(v_a_2268_);
lean_dec_ref(v_a_2267_);
lean_dec(v_a_2266_);
lean_dec_ref(v_a_2265_);
return v_res_2272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(lean_object* v_i_2273_, lean_object* v_as_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___x_2282_ = lean_array_get_size(v_as_2274_);
v___x_2283_ = lean_nat_dec_lt(v_i_2273_, v___x_2282_);
if (v___x_2283_ == 0)
{
uint8_t v_tag_2284_; 
lean_dec(v_i_2273_);
v_tag_2284_ = 0;
struct lean_results_1 _res = {v_as_2274_, v_tag_2284_};
return _res;
}
else
{
lean_object* v___f_2285_; lean_object* v_a_2286_; lean_object* v___y_2287_; uint8_t v___y_2288_; 
v___f_2285_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___boxed), 8, 0);
v_a_2286_ = lean_array_fget_borrowed(v_as_2274_, v_i_2273_);
lean_inc(v_a_2286_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(v_a_2286_, v___f_2285_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_);
v___y_2287_ = _res.v0;
v___y_2288_ = _res.v1;
}
if (v___y_2288_ == 0)
{
size_t v___x_2289_; size_t v___x_2290_; uint8_t v___x_2291_; 
v___x_2289_ = lean_ptr_addr(v_a_2286_);
v___x_2290_ = lean_ptr_addr(v___y_2287_);
v___x_2291_ = lean_usize_dec_eq(v___x_2289_, v___x_2290_);
if (v___x_2291_ == 0)
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
v___x_2292_ = lean_unsigned_to_nat(1u);
v___x_2293_ = lean_nat_add(v_i_2273_, v___x_2292_);
v___x_2294_ = lean_array_fset(v_as_2274_, v_i_2273_, v___y_2287_);
lean_dec(v_i_2273_);
v_i_2273_ = v___x_2293_;
v_as_2274_ = v___x_2294_;
goto _start;
}
else
{
lean_object* v___x_2297_; lean_object* v___x_2298_; 
lean_dec(v___y_2287_);
v___x_2297_ = lean_unsigned_to_nat(1u);
v___x_2298_ = lean_nat_add(v_i_2273_, v___x_2297_);
lean_dec(v_i_2273_);
v_i_2273_ = v___x_2298_;
goto _start;
}
}
else
{
uint8_t v_tag_2301_; 
lean_dec_ref(v_as_2274_);
lean_dec(v_i_2273_);
v_tag_2301_ = 1;
struct lean_results_1 _res = {v___y_2287_, v_tag_2301_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3___boxed(lean_object* v_i_2302_, lean_object* v_as_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v_res_2311_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(v_i_2302_, v_as_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v_res_2311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2311_, 0, _res.v0);
}
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
lean_dec_ref(v___y_2306_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
return v_res_2311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___boxed(lean_object* v_code_2312_, lean_object* v_decl_2313_, lean_object* v_k_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_){
_start:
{
lean_object* v_res_2322_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(v_code_2312_, v_decl_2313_, v_k_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
v_res_2322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2322_, 0, _res.v0);
}
lean_dec(v_a_2320_);
lean_dec_ref(v_a_2319_);
lean_dec(v_a_2318_);
lean_dec_ref(v_a_2317_);
lean_dec(v_a_2316_);
lean_dec_ref(v_a_2315_);
return v_res_2322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2(uint8_t v_pu_2323_, lean_object* v_alt_2324_, lean_object* v_f_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(v_alt_2324_, v_f_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___boxed(lean_object* v_pu_2335_, lean_object* v_alt_2336_, lean_object* v_f_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
uint8_t v_pu_boxed_2345_; lean_object* v_res_2346_; 
v_pu_boxed_2345_ = lean_unbox(v_pu_2335_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2(v_pu_boxed_2345_, v_alt_2336_, v_f_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_);
v_res_2346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2346_, 0, _res.v0);
}
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
lean_dec(v___y_2341_);
lean_dec_ref(v___y_2340_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
return v_res_2346_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(lean_object* v_as_2350_, size_t v_i_2351_, size_t v_stop_2352_, lean_object* v_b_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_){
_start:
{
lean_object* v_a_2360_; uint8_t v___x_2365_; 
v___x_2365_ = lean_usize_dec_eq(v_i_2351_, v_stop_2352_);
if (v___x_2365_ == 0)
{
lean_object* v___x_2366_; lean_object* v_value_2367_; 
v___x_2366_ = lean_array_uget(v_as_2350_, v_i_2351_);
v_value_2367_ = lean_ctor_get(v___x_2366_, 1);
lean_inc_ref(v_value_2367_);
if (lean_ptr_tag(v_value_2367_) == 0)
{
lean_object* v_toSignature_2368_; uint8_t v_recursive_2369_; lean_object* v_inlineAttr_x3f_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2401_; 
v_toSignature_2368_ = lean_ctor_get(v___x_2366_, 0);
v_recursive_2369_ = lean_ctor_get_uint8(v___x_2366_, sizeof(void*)*3);
v_inlineAttr_x3f_2370_ = lean_ctor_get(v___x_2366_, 2);
v_isSharedCheck_2401_ = !lean_is_exclusive(v___x_2366_);
if (v_isSharedCheck_2401_ == 0)
{
lean_object* v_unused_2402_; 
v_unused_2402_ = lean_ctor_get(v___x_2366_, 1);
lean_dec(v_unused_2402_);
v___x_2372_ = v___x_2366_;
v_isShared_2373_ = v_isSharedCheck_2401_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_inlineAttr_x3f_2370_);
lean_inc(v_toSignature_2368_);
lean_dec(v___x_2366_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2401_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v_code_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2400_; 
v_code_2374_ = lean_ctor_get(v_value_2367_, 0);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_value_2367_);
if (v_isSharedCheck_2400_ == 0)
{
v___x_2376_ = v_value_2367_;
v_isShared_2377_ = v_isSharedCheck_2400_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_code_2374_);
lean_dec(v_value_2367_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2400_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v_name_2378_; lean_object* v_type_2379_; lean_object* v_s_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___y_2383_; uint8_t v___y_2384_; 
v_name_2378_ = lean_ctor_get(v_toSignature_2368_, 0);
v_type_2379_ = lean_ctor_get(v_toSignature_2368_, 2);
lean_inc_ref(v_type_2379_);
lean_inc(v_name_2378_);
v_s_2380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_2380_, 0, v_name_2378_);
lean_ctor_set(v_s_2380_, 1, v_type_2379_);
v___x_2381_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___closed__0));
v___x_2382_ = lean_st_mk_ref(v___x_2381_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_code_2374_, v_s_2380_, v___x_2382_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
lean_dec_ref_known(v_s_2380_, 2);
if (v___y_2384_ == 0)
{
lean_object* v___x_2385_; lean_object* v_auxDecls_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; lean_object* v___x_2390_; 
v___x_2385_ = lean_st_ref_get(v___x_2382_);
lean_dec(v___x_2382_);
v_auxDecls_2386_ = lean_ctor_get(v___x_2385_, 0);
lean_inc_ref(v_auxDecls_2386_);
lean_dec(v___x_2385_);
v___x_2387_ = l_Array_append___redArg(v_b_2353_, v_auxDecls_2386_);
lean_dec_ref(v_auxDecls_2386_);
v___x_2388_ = 1;
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 0, v___y_2383_);
v___x_2390_ = v___x_2376_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___y_2383_);
v___x_2390_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
lean_object* v___x_2392_; 
if (v_isShared_2373_ == 0)
{
lean_ctor_set(v___x_2372_, 1, v___x_2390_);
v___x_2392_ = v___x_2372_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_toSignature_2368_);
lean_ctor_set(v_reuseFailAlloc_2397_, 1, v___x_2390_);
lean_ctor_set(v_reuseFailAlloc_2397_, 2, v_inlineAttr_x3f_2370_);
lean_ctor_set_uint8(v_reuseFailAlloc_2397_, sizeof(void*)*3, v_recursive_2369_);
v___x_2392_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
lean_object* v___y_2393_; uint8_t v___y_2394_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadVars(v___x_2388_, v___x_2392_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v___y_2393_ = _res.v0;
v___y_2394_ = _res.v1;
}
if (v___y_2394_ == 0)
{
lean_object* v___x_2395_; 
v___x_2395_ = lean_array_push(v___x_2387_, v___y_2393_);
v_a_2360_ = v___x_2395_;
goto v___jp_2359_;
}
else
{
uint8_t v_tag_2396_; 
lean_dec_ref(v___x_2387_);
v_tag_2396_ = 1;
struct lean_results_1 _res = {v___y_2393_, v_tag_2396_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2399_; 
lean_dec(v___x_2382_);
lean_del_object(v___x_2376_);
lean_del_object(v___x_2372_);
lean_dec(v_inlineAttr_x3f_2370_);
lean_dec_ref(v_toSignature_2368_);
lean_dec_ref(v_b_2353_);
v_tag_2399_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2399_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2403_; 
lean_dec_ref_known(v_value_2367_, 1);
v___x_2403_ = lean_array_push(v_b_2353_, v___x_2366_);
v_a_2360_ = v___x_2403_;
goto v___jp_2359_;
}
}
else
{
uint8_t v_tag_2404_; 
v_tag_2404_ = 0;
struct lean_results_1 _res = {v_b_2353_, v_tag_2404_};
return _res;
}
v___jp_2359_:
{
size_t v___x_2361_; size_t v___x_2362_; 
v___x_2361_ = ((size_t)1ULL);
v___x_2362_ = lean_usize_add(v_i_2351_, v___x_2361_);
v_i_2351_ = v___x_2362_;
v_b_2353_ = v_a_2360_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___boxed(lean_object* v_as_2405_, lean_object* v_i_2406_, lean_object* v_stop_2407_, lean_object* v_b_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_){
_start:
{
size_t v_i_boxed_2414_; size_t v_stop_boxed_2415_; lean_object* v_res_2416_; 
v_i_boxed_2414_ = lean_unbox_usize(v_i_2406_);
lean_dec(v_i_2406_);
v_stop_boxed_2415_ = lean_unbox_usize(v_stop_2407_);
lean_dec(v_stop_2407_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(v_as_2405_, v_i_boxed_2414_, v_stop_boxed_2415_, v_b_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
v_res_2416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2416_, 0, _res.v0);
}
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
lean_dec(v___y_2410_);
lean_dec_ref(v___y_2409_);
lean_dec_ref(v_as_2405_);
return v_res_2416_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run(lean_object* v_decls_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; uint8_t v___x_2426_; 
v___x_2423_ = lean_unsigned_to_nat(0u);
v___x_2424_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0));
v___x_2425_ = lean_array_get_size(v_decls_2417_);
v___x_2426_ = lean_nat_dec_lt(v___x_2423_, v___x_2425_);
if (v___x_2426_ == 0)
{
return l_Lean_Compiler_LCNF_addBoxedVersions(v___x_2424_, v_a_2418_, v_a_2419_, v_a_2420_, v_a_2421_);
}
else
{
size_t v___x_2429_; size_t v___x_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; 
v___x_2429_ = ((size_t)0ULL);
v___x_2430_ = lean_usize_of_nat(v___x_2425_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(v_decls_2417_, v___x_2429_, v___x_2430_, v___x_2424_, v_a_2418_, v_a_2419_, v_a_2420_, v_a_2421_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
if (v___y_2432_ == 0)
{
return l_Lean_Compiler_LCNF_addBoxedVersions(v___y_2431_, v_a_2418_, v_a_2419_, v_a_2420_, v_a_2421_);
}
else
{
struct lean_results_1 _res = {v___y_2431_, v___y_2432_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run___boxed(lean_object* v_decls_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v_res_2441_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run(v_decls_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_);
v_res_2441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2441_, 0, _res.v0);
}
lean_dec(v_a_2439_);
lean_dec_ref(v_a_2438_);
lean_dec(v_a_2437_);
lean_dec_ref(v_a_2436_);
lean_dec_ref(v_decls_2435_);
return v_res_2441_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2523_; uint8_t v___x_2524_; lean_object* v___x_2525_; 
v___x_2523_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_));
v___x_2524_ = 1;
v___x_2525_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2523_, v___x_2524_, v___x_2525_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2____boxed(lean_object* v_a_2528_){
_start:
{
lean_object* v_res_2529_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_();
v_res_2529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2529_, 0, _res.v0);
}
return v_res_2529_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_AuxDeclCache(uint8_t builtin);
lean_object* runtime_initialize_Lean_Runtime(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ExplicitBoxing(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_AuxDeclCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ExplicitBoxing(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_AuxDeclCache(uint8_t builtin);
lean_object* initialize_Lean_Runtime(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ExplicitBoxing(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_AuxDeclCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ExplicitBoxing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ExplicitBoxing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ExplicitBoxing(builtin);
}
#ifdef __cplusplus
}
#endif
