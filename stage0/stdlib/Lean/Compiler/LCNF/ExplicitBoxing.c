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
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
uint8_t l_Lean_Expr_isErased(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg(lean_object* v_fvarId_211_, lean_object* v___x_212_, lean_object* v_sig_213_, lean_object* v_a_214_, lean_object* v_as_215_, size_t v_sz_216_, size_t v_i_217_, lean_object* v_b_218_, lean_object* v___y_219_){
_start:
{
uint8_t v___x_221_; 
v___x_221_ = lean_usize_dec_lt(v_i_217_, v_sz_216_);
if (v___x_221_ == 0)
{
uint8_t v_tag_222_; 
lean_dec_ref(v_a_214_);
lean_dec_ref(v_sig_213_);
v_tag_222_ = 0;
struct lean_results_1 _res = {v_b_218_, v_tag_222_};
return _res;
}
else
{
lean_object* v_snd_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_295_; 
v_snd_223_ = lean_ctor_get(v_b_218_, 1);
v_isSharedCheck_295_ = !lean_is_exclusive(v_b_218_);
if (v_isSharedCheck_295_ == 0)
{
lean_object* v_unused_296_; 
v_unused_296_ = lean_ctor_get(v_b_218_, 0);
lean_dec(v_unused_296_);
v___x_225_ = v_b_218_;
v_isShared_226_ = v_isSharedCheck_295_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_snd_223_);
lean_dec(v_b_218_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_295_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v_array_227_; lean_object* v_start_228_; lean_object* v_stop_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v_array_227_ = lean_ctor_get(v_snd_223_, 0);
v_start_228_ = lean_ctor_get(v_snd_223_, 1);
v_stop_229_ = lean_ctor_get(v_snd_223_, 2);
v___x_230_ = lean_box(0);
v___x_231_ = lean_nat_dec_lt(v_start_228_, v_stop_229_);
if (v___x_231_ == 0)
{
lean_object* v___x_233_; 
lean_dec_ref(v_a_214_);
lean_dec_ref(v_sig_213_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 0, v___x_230_);
v___x_233_ = v___x_225_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_230_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_snd_223_);
v___x_233_ = v_reuseFailAlloc_235_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
uint8_t v_tag_234_; 
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
else
{
lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_291_; 
lean_inc(v_stop_229_);
lean_inc(v_start_228_);
lean_inc_ref(v_array_227_);
v_isSharedCheck_291_ = !lean_is_exclusive(v_snd_223_);
if (v_isSharedCheck_291_ == 0)
{
lean_object* v_unused_292_; lean_object* v_unused_293_; lean_object* v_unused_294_; 
v_unused_292_ = lean_ctor_get(v_snd_223_, 2);
lean_dec(v_unused_292_);
v_unused_293_ = lean_ctor_get(v_snd_223_, 1);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_snd_223_, 0);
lean_dec(v_unused_294_);
v___x_237_ = v_snd_223_;
v_isShared_238_ = v_isSharedCheck_291_;
goto v_resetjp_236_;
}
else
{
lean_dec(v_snd_223_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_291_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v_a_239_; lean_object* v_fvarId_240_; lean_object* v_type_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_246_; 
v_a_239_ = lean_array_uget_borrowed(v_as_215_, v_i_217_);
v_fvarId_240_ = lean_ctor_get(v_a_239_, 0);
v_type_241_ = lean_ctor_get(v_a_239_, 2);
v___x_242_ = lean_array_fget(v_array_227_, v_start_228_);
v___x_243_ = lean_unsigned_to_nat(1u);
v___x_244_ = lean_nat_add(v_start_228_, v___x_243_);
lean_dec(v_start_228_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 1, v___x_244_);
v___x_246_ = v___x_237_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_array_227_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_290_, 2, v_stop_229_);
v___x_246_ = v_reuseFailAlloc_290_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
uint8_t v___x_255_; 
v___x_255_ = l_Lean_instBEqFVarId_beq(v_fvarId_240_, v_fvarId_211_);
if (v___x_255_ == 0)
{
lean_dec(v___x_242_);
goto v___jp_247_;
}
else
{
uint8_t v___x_256_; 
v___x_256_ = lean_expr_eqv(v_type_241_, v___x_212_);
if (v___x_256_ == 0)
{
lean_dec(v___x_242_);
goto v___jp_247_;
}
else
{
lean_object* v_fvarId_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_287_; 
lean_del_object(v___x_225_);
v_fvarId_257_ = lean_ctor_get(v___x_242_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_242_);
if (v_isSharedCheck_287_ == 0)
{
lean_object* v_unused_288_; lean_object* v_unused_289_; 
v_unused_288_ = lean_ctor_get(v___x_242_, 2);
lean_dec(v_unused_288_);
v_unused_289_ = lean_ctor_get(v___x_242_, 1);
lean_dec(v_unused_289_);
v___x_259_ = v___x_242_;
v_isShared_260_ = v_isSharedCheck_287_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_fvarId_257_);
lean_dec(v___x_242_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_287_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v_name_261_; lean_object* v_type_262_; lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_284_; 
v_name_261_ = lean_ctor_get(v_sig_213_, 0);
v_type_262_ = lean_ctor_get(v_sig_213_, 2);
v_isSharedCheck_284_ = !lean_is_exclusive(v_sig_213_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; lean_object* v_unused_286_; 
v_unused_285_ = lean_ctor_get(v_sig_213_, 3);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_sig_213_, 1);
lean_dec(v_unused_286_);
v___x_264_ = v_sig_213_;
v_isShared_265_ = v_isSharedCheck_284_;
goto v_resetjp_263_;
}
else
{
lean_inc(v_type_262_);
lean_inc(v_name_261_);
lean_dec(v_sig_213_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_284_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_271_; 
v___x_266_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_266_, 0, v_fvarId_257_);
v___x_267_ = l_Lean_Compiler_LCNF_mkBoxedName(v_name_261_);
v___x_268_ = lean_box(0);
v___x_269_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_262_);
lean_dec_ref(v_type_262_);
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 3, v_a_214_);
lean_ctor_set(v___x_264_, 2, v___x_269_);
lean_ctor_set(v___x_264_, 1, v___x_268_);
lean_ctor_set(v___x_264_, 0, v___x_267_);
v___x_271_ = v___x_264_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v___x_269_);
lean_ctor_set(v_reuseFailAlloc_283_, 3, v_a_214_);
v___x_271_ = v_reuseFailAlloc_283_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
lean_object* v___x_272_; uint8_t v___x_273_; lean_object* v___x_275_; 
lean_ctor_set_uint8(v___x_271_, sizeof(void*)*4, v___x_256_);
v___x_272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_272_, 0, v___x_266_);
v___x_273_ = 0;
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 2, v___x_230_);
lean_ctor_set(v___x_259_, 1, v___x_272_);
lean_ctor_set(v___x_259_, 0, v___x_271_);
v___x_275_ = v___x_259_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v___x_272_);
lean_ctor_set(v_reuseFailAlloc_282_, 2, v___x_230_);
v___x_275_ = v_reuseFailAlloc_282_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
lean_object* v___y_276_; uint8_t v___y_277_; 
lean_ctor_set_uint8(v___x_275_, sizeof(void*)*3, v___x_273_);
lean_inc_ref(v___x_275_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___x_275_, v___y_219_);
v___y_276_ = _res.v0;
v___y_277_ = _res.v1;
}
if (v___y_277_ == 0)
{
lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v_tag_280_; 
lean_dec(v___y_276_);
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_275_);
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_278_);
lean_ctor_set(v___x_279_, 1, v___x_246_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
else
{
uint8_t v_tag_281_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_246_);
v_tag_281_ = 1;
struct lean_results_1 _res = {v___y_276_, v_tag_281_};
return _res;
}
}
}
}
}
}
}
v___jp_247_:
{
lean_object* v___x_249_; 
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 1, v___x_246_);
lean_ctor_set(v___x_225_, 0, v___x_230_);
v___x_249_ = v___x_225_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_230_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_246_);
v___x_249_ = v_reuseFailAlloc_254_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
size_t v___x_250_; size_t v___x_251_; 
v___x_250_ = ((size_t)1ULL);
v___x_251_ = lean_usize_add(v_i_217_, v___x_250_);
v_i_217_ = v___x_251_;
v_b_218_ = v___x_249_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg___boxed(lean_object* v_fvarId_297_, lean_object* v___x_298_, lean_object* v_sig_299_, lean_object* v_a_300_, lean_object* v_as_301_, lean_object* v_sz_302_, lean_object* v_i_303_, lean_object* v_b_304_, lean_object* v___y_305_, lean_object* v___y_306_){
_start:
{
size_t v_sz_boxed_307_; size_t v_i_boxed_308_; lean_object* v_res_309_; 
v_sz_boxed_307_ = lean_unbox_usize(v_sz_302_);
lean_dec(v_sz_302_);
v_i_boxed_308_ = lean_unbox_usize(v_i_303_);
lean_dec(v_i_303_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg(v_fvarId_297_, v___x_298_, v_sig_299_, v_a_300_, v_as_301_, v_sz_boxed_307_, v_i_boxed_308_, v_b_304_, v___y_305_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v___y_305_);
lean_dec_ref(v_as_301_);
lean_dec_ref(v___x_298_);
lean_dec(v_fvarId_297_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2(lean_object* v_fvarId_310_, lean_object* v___x_311_, lean_object* v_sig_312_, lean_object* v_a_313_, lean_object* v_as_314_, size_t v_sz_315_, size_t v_i_316_, lean_object* v_b_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
uint8_t v___x_323_; 
v___x_323_ = lean_usize_dec_lt(v_i_316_, v_sz_315_);
if (v___x_323_ == 0)
{
uint8_t v_tag_324_; 
lean_dec_ref(v_a_313_);
lean_dec_ref(v_sig_312_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v_b_317_, v_tag_324_};
return _res;
}
else
{
lean_object* v_snd_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_397_; 
v_snd_325_ = lean_ctor_get(v_b_317_, 1);
v_isSharedCheck_397_ = !lean_is_exclusive(v_b_317_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; 
v_unused_398_ = lean_ctor_get(v_b_317_, 0);
lean_dec(v_unused_398_);
v___x_327_ = v_b_317_;
v_isShared_328_ = v_isSharedCheck_397_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_snd_325_);
lean_dec(v_b_317_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_397_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v_array_329_; lean_object* v_start_330_; lean_object* v_stop_331_; lean_object* v___x_332_; uint8_t v___x_333_; 
v_array_329_ = lean_ctor_get(v_snd_325_, 0);
v_start_330_ = lean_ctor_get(v_snd_325_, 1);
v_stop_331_ = lean_ctor_get(v_snd_325_, 2);
v___x_332_ = lean_box(0);
v___x_333_ = lean_nat_dec_lt(v_start_330_, v_stop_331_);
if (v___x_333_ == 0)
{
lean_object* v___x_335_; 
lean_dec_ref(v_a_313_);
lean_dec_ref(v_sig_312_);
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___x_332_);
v___x_335_ = v___x_327_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_snd_325_);
v___x_335_ = v_reuseFailAlloc_337_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
uint8_t v_tag_336_; 
v_tag_336_ = 0;
struct lean_results_1 _res = {v___x_335_, v_tag_336_};
return _res;
}
}
else
{
lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_393_; 
lean_inc(v_stop_331_);
lean_inc(v_start_330_);
lean_inc_ref(v_array_329_);
v_isSharedCheck_393_ = !lean_is_exclusive(v_snd_325_);
if (v_isSharedCheck_393_ == 0)
{
lean_object* v_unused_394_; lean_object* v_unused_395_; lean_object* v_unused_396_; 
v_unused_394_ = lean_ctor_get(v_snd_325_, 2);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_snd_325_, 1);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_snd_325_, 0);
lean_dec(v_unused_396_);
v___x_339_ = v_snd_325_;
v_isShared_340_ = v_isSharedCheck_393_;
goto v_resetjp_338_;
}
else
{
lean_dec(v_snd_325_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_393_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v_a_341_; lean_object* v_fvarId_342_; lean_object* v_type_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_348_; 
v_a_341_ = lean_array_uget_borrowed(v_as_314_, v_i_316_);
v_fvarId_342_ = lean_ctor_get(v_a_341_, 0);
v_type_343_ = lean_ctor_get(v_a_341_, 2);
v___x_344_ = lean_array_fget(v_array_329_, v_start_330_);
v___x_345_ = lean_unsigned_to_nat(1u);
v___x_346_ = lean_nat_add(v_start_330_, v___x_345_);
lean_dec(v_start_330_);
if (v_isShared_340_ == 0)
{
lean_ctor_set(v___x_339_, 1, v___x_346_);
v___x_348_ = v___x_339_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v_array_329_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v___x_346_);
lean_ctor_set(v_reuseFailAlloc_392_, 2, v_stop_331_);
v___x_348_ = v_reuseFailAlloc_392_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
uint8_t v___x_357_; 
v___x_357_ = l_Lean_instBEqFVarId_beq(v_fvarId_342_, v_fvarId_310_);
if (v___x_357_ == 0)
{
lean_dec(v___x_344_);
goto v___jp_349_;
}
else
{
uint8_t v___x_358_; 
v___x_358_ = lean_expr_eqv(v_type_343_, v___x_311_);
if (v___x_358_ == 0)
{
lean_dec(v___x_344_);
goto v___jp_349_;
}
else
{
lean_object* v_fvarId_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_389_; 
lean_del_object(v___x_327_);
v_fvarId_359_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_389_ == 0)
{
lean_object* v_unused_390_; lean_object* v_unused_391_; 
v_unused_390_ = lean_ctor_get(v___x_344_, 2);
lean_dec(v_unused_390_);
v_unused_391_ = lean_ctor_get(v___x_344_, 1);
lean_dec(v_unused_391_);
v___x_361_ = v___x_344_;
v_isShared_362_ = v_isSharedCheck_389_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_fvarId_359_);
lean_dec(v___x_344_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_389_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v_name_363_; lean_object* v_type_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_386_; 
v_name_363_ = lean_ctor_get(v_sig_312_, 0);
v_type_364_ = lean_ctor_get(v_sig_312_, 2);
v_isSharedCheck_386_ = !lean_is_exclusive(v_sig_312_);
if (v_isSharedCheck_386_ == 0)
{
lean_object* v_unused_387_; lean_object* v_unused_388_; 
v_unused_387_ = lean_ctor_get(v_sig_312_, 3);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_sig_312_, 1);
lean_dec(v_unused_388_);
v___x_366_ = v_sig_312_;
v_isShared_367_ = v_isSharedCheck_386_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_type_364_);
lean_inc(v_name_363_);
lean_dec(v_sig_312_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_386_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_373_; 
v___x_368_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_368_, 0, v_fvarId_359_);
v___x_369_ = l_Lean_Compiler_LCNF_mkBoxedName(v_name_363_);
v___x_370_ = lean_box(0);
v___x_371_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_364_);
lean_dec_ref(v_type_364_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 3, v_a_313_);
lean_ctor_set(v___x_366_, 2, v___x_371_);
lean_ctor_set(v___x_366_, 1, v___x_370_);
lean_ctor_set(v___x_366_, 0, v___x_369_);
v___x_373_ = v___x_366_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_369_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v___x_370_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v___x_371_);
lean_ctor_set(v_reuseFailAlloc_385_, 3, v_a_313_);
v___x_373_ = v_reuseFailAlloc_385_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___x_377_; 
lean_ctor_set_uint8(v___x_373_, sizeof(void*)*4, v___x_358_);
v___x_374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_374_, 0, v___x_368_);
v___x_375_ = 0;
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 2, v___x_332_);
lean_ctor_set(v___x_361_, 1, v___x_374_);
lean_ctor_set(v___x_361_, 0, v___x_373_);
v___x_377_ = v___x_361_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_373_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v___x_374_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v___x_332_);
v___x_377_ = v_reuseFailAlloc_384_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
lean_object* v___y_378_; uint8_t v___y_379_; 
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*3, v___x_375_);
lean_inc_ref(v___x_377_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___x_377_, v___y_321_);
v___y_378_ = _res.v0;
v___y_379_ = _res.v1;
}
if (v___y_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v_tag_382_; 
lean_dec(v___y_378_);
v___x_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_377_);
v___x_381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v___x_348_);
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
else
{
uint8_t v_tag_383_; 
lean_dec_ref(v___x_377_);
lean_dec_ref(v___x_348_);
v_tag_383_ = 1;
struct lean_results_1 _res = {v___y_378_, v_tag_383_};
return _res;
}
}
}
}
}
}
}
v___jp_349_:
{
lean_object* v___x_351_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 1, v___x_348_);
lean_ctor_set(v___x_327_, 0, v___x_332_);
v___x_351_ = v___x_327_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v___x_348_);
v___x_351_ = v_reuseFailAlloc_356_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
size_t v___x_352_; size_t v___x_353_; 
v___x_352_ = ((size_t)1ULL);
v___x_353_ = lean_usize_add(v_i_316_, v___x_352_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg(v_fvarId_310_, v___x_311_, v_sig_312_, v_a_313_, v_as_314_, v_sz_315_, v___x_353_, v___x_351_, v___y_321_);
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2___boxed(lean_object* v_fvarId_399_, lean_object* v___x_400_, lean_object* v_sig_401_, lean_object* v_a_402_, lean_object* v_as_403_, lean_object* v_sz_404_, lean_object* v_i_405_, lean_object* v_b_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
size_t v_sz_boxed_412_; size_t v_i_boxed_413_; lean_object* v_res_414_; 
v_sz_boxed_412_ = lean_unbox_usize(v_sz_404_);
lean_dec(v_sz_404_);
v_i_boxed_413_ = lean_unbox_usize(v_i_405_);
lean_dec(v_i_405_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2(v_fvarId_399_, v___x_400_, v_sig_401_, v_a_402_, v_as_403_, v_sz_boxed_412_, v_i_boxed_413_, v_b_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec_ref(v_as_403_);
lean_dec_ref(v___x_400_);
lean_dec(v_fvarId_399_);
return v_res_414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(lean_object* v_original_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v_toSignature_429_; lean_object* v_value_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_535_; 
v_toSignature_429_ = lean_ctor_get(v_original_423_, 0);
v_value_430_ = lean_ctor_get(v_original_423_, 1);
v_isSharedCheck_535_ = !lean_is_exclusive(v_original_423_);
if (v_isSharedCheck_535_ == 0)
{
lean_object* v_unused_536_; 
v_unused_536_ = lean_ctor_get(v_original_423_, 2);
lean_dec(v_unused_536_);
v___x_432_ = v_original_423_;
v_isShared_433_ = v_isSharedCheck_535_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_value_430_);
lean_inc(v_toSignature_429_);
lean_dec(v_original_423_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_535_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v_name_434_; lean_object* v_type_435_; lean_object* v_params_436_; size_t v_sz_437_; size_t v___x_438_; lean_object* v___y_439_; uint8_t v___y_440_; 
v_name_434_ = lean_ctor_get(v_toSignature_429_, 0);
lean_inc(v_name_434_);
v_type_435_ = lean_ctor_get(v_toSignature_429_, 2);
lean_inc_ref(v_type_435_);
v_params_436_ = lean_ctor_get(v_toSignature_429_, 3);
lean_inc_ref_n(v_params_436_, 2);
v_sz_437_ = lean_array_size(v_params_436_);
v___x_438_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__0(v_sz_437_, v___x_438_, v_params_436_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
if (v___y_440_ == 0)
{
lean_object* v_code_442_; lean_object* v___y_443_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; 
if (lean_ptr_tag(v_value_430_) == 0)
{
lean_object* v_code_515_; 
v_code_515_ = lean_ctor_get(v_value_430_, 0);
lean_inc_ref(v_code_515_);
lean_dec_ref_known(v_value_430_, 1);
if (lean_ptr_tag(v_code_515_) == 5)
{
lean_object* v_fvarId_516_; uint32_t v_idx_517_; lean_object* v_env_518_; uint8_t v___x_519_; 
v_fvarId_516_ = lean_ctor_get(v_code_515_, 0);
lean_inc(v_fvarId_516_);
lean_dec_ref_known(v_code_515_, 1);
v_idx_517_ = 0;
v_env_518_ = lean_st_ref_get_field(v_a_427_, v_idx_517_);
v___x_519_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_435_);
if (v___x_519_ == 0)
{
uint8_t v___x_520_; 
v___x_520_ = l_Lean_Expr_isVoid(v_type_435_);
if (v___x_520_ == 0)
{
uint8_t v___x_521_; 
v___x_521_ = l_Lean_Expr_isErased(v_type_435_);
if (v___x_521_ == 0)
{
uint8_t v___x_522_; 
lean_inc(v_name_434_);
v___x_522_ = l_Lean_isExtern(v_env_518_, v_name_434_);
lean_dec_ref(v_env_518_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___y_528_; uint8_t v___y_529_; 
v___x_523_ = lean_unsigned_to_nat(0u);
v___x_524_ = lean_array_get_size(v___y_439_);
lean_inc_n(v___y_439_, 2);
v___x_525_ = l_Array_toSubarray___redArg(v___y_439_, v___x_523_, v___x_524_);
v___x_526_ = lean_box(0);
v___x_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v___x_525_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2(v_fvarId_516_, v_type_435_, v_toSignature_429_, v___y_439_, v_params_436_, v_sz_437_, v___x_438_, v___x_527_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
lean_dec(v_fvarId_516_);
if (v___y_529_ == 0)
{
lean_object* v_fst_530_; 
v_fst_530_ = lean_ctor_get(v___y_528_, 0);
lean_inc(v_fst_530_);
lean_dec(v___y_528_);
if (!lean_is_scalar(v_fst_530_))
{
lean_object* v_val_531_; uint8_t v_tag_532_; 
lean_dec(v___y_439_);
lean_dec_ref(v_params_436_);
lean_dec_ref(v_type_435_);
lean_dec(v_name_434_);
lean_del_object(v___x_432_);
v_val_531_ = lean_ctor_get(v_fst_530_, 0);
lean_inc(v_val_531_);
lean_dec_ref_known(v_fst_530_, 1);
v_tag_532_ = 0;
struct lean_results_1 _res = {v_val_531_, v_tag_532_};
return _res;
}
else
{
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
}
else
{
uint8_t v_tag_533_; 
lean_dec(v___y_439_);
lean_dec_ref(v_params_436_);
lean_dec_ref(v_type_435_);
lean_dec(v_name_434_);
lean_del_object(v___x_432_);
v_tag_533_ = 1;
struct lean_results_1 _res = {v___y_528_, v_tag_533_};
return _res;
}
}
else
{
lean_dec(v_fvarId_516_);
lean_dec_ref(v_toSignature_429_);
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
}
else
{
lean_dec_ref(v_env_518_);
lean_dec(v_fvarId_516_);
lean_dec_ref(v_toSignature_429_);
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
}
else
{
lean_dec_ref(v_env_518_);
lean_dec(v_fvarId_516_);
lean_dec_ref(v_toSignature_429_);
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
}
else
{
lean_dec_ref(v_env_518_);
lean_dec(v_fvarId_516_);
lean_dec_ref(v_toSignature_429_);
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
}
else
{
lean_dec_ref(v_code_515_);
lean_dec_ref(v_toSignature_429_);
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
}
else
{
lean_dec_ref(v_value_430_);
lean_dec_ref(v_toSignature_429_);
v___y_460_ = v_a_424_;
v___y_461_ = v_a_425_;
v___y_462_ = v_a_426_;
v___y_463_ = v_a_427_;
goto v___jp_459_;
}
v___jp_441_:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_453_; 
v___x_444_ = l_Lean_Compiler_LCNF_mkBoxedName(v_name_434_);
v___x_445_ = lean_box(0);
v___x_446_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_435_);
lean_dec_ref(v_type_435_);
v___x_447_ = 1;
v___x_448_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_448_, 0, v___x_444_);
lean_ctor_set(v___x_448_, 1, v___x_445_);
lean_ctor_set(v___x_448_, 2, v___x_446_);
lean_ctor_set(v___x_448_, 3, v___y_439_);
lean_ctor_set_uint8(v___x_448_, sizeof(void*)*4, v___x_447_);
v___x_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_449_, 0, v_code_442_);
v___x_450_ = 0;
v___x_451_ = lean_box(0);
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 2, v___x_451_);
lean_ctor_set(v___x_432_, 1, v___x_449_);
lean_ctor_set(v___x_432_, 0, v___x_448_);
v___x_453_ = v___x_432_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_448_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v___x_449_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v___x_451_);
v___x_453_ = v_reuseFailAlloc_458_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
lean_object* v___y_454_; uint8_t v___y_455_; 
lean_ctor_set_uint8(v___x_453_, sizeof(void*)*3, v___x_450_);
lean_inc_ref(v___x_453_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___x_453_, v___y_443_);
v___y_454_ = _res.v0;
v___y_455_ = _res.v1;
}
if (v___y_455_ == 0)
{
uint8_t v_tag_456_; 
lean_dec(v___y_454_);
v_tag_456_ = 0;
struct lean_results_1 _res = {v___x_453_, v_tag_456_};
return _res;
}
else
{
uint8_t v_tag_457_; 
lean_dec_ref(v___x_453_);
v_tag_457_ = 1;
struct lean_results_1 _res = {v___y_454_, v_tag_457_};
return _res;
}
}
}
v___jp_459_:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___y_472_; uint8_t v___y_473_; 
v___x_464_ = lean_unsigned_to_nat(0u);
v___x_465_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0));
v___x_466_ = lean_array_get_size(v_params_436_);
v___x_467_ = lean_mk_empty_array_with_capacity(v___x_466_);
v___x_468_ = lean_array_get_size(v___y_439_);
lean_inc(v___y_439_);
v___x_469_ = l_Array_toSubarray___redArg(v___y_439_, v___x_464_, v___x_468_);
v___x_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_467_);
lean_ctor_set(v___x_470_, 1, v___x_469_);
v___x_471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_465_);
lean_ctor_set(v___x_471_, 1, v___x_470_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__1(v_params_436_, v_sz_437_, v___x_438_, v___x_471_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
lean_dec_ref(v_params_436_);
if (v___y_473_ == 0)
{
lean_object* v_snd_474_; lean_object* v_fst_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_513_; 
v_snd_474_ = lean_ctor_get(v___y_472_, 1);
v_fst_475_ = lean_ctor_get(v___y_472_, 0);
v_isSharedCheck_513_ = !lean_is_exclusive(v___y_472_);
if (v_isSharedCheck_513_ == 0)
{
v___x_477_ = v___y_472_;
v_isShared_478_ = v_isSharedCheck_513_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_snd_474_);
lean_inc(v_fst_475_);
lean_dec(v___y_472_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_513_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_fst_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_511_; 
v_fst_479_ = lean_ctor_get(v_snd_474_, 0);
v_isSharedCheck_511_ = !lean_is_exclusive(v_snd_474_);
if (v_isSharedCheck_511_ == 0)
{
lean_object* v_unused_512_; 
v_unused_512_ = lean_ctor_get(v_snd_474_, 1);
lean_dec(v_unused_512_);
v___x_481_ = v_snd_474_;
v_isShared_482_ = v_isSharedCheck_511_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_fst_479_);
lean_dec(v_snd_474_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_511_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
uint8_t v___x_483_; lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_483_ = 1;
v___x_484_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__2));
lean_inc(v_name_434_);
if (v_isShared_482_ == 0)
{
lean_ctor_set_tag(v___x_481_, 9);
lean_ctor_set(v___x_481_, 1, v_fst_479_);
lean_ctor_set(v___x_481_, 0, v_name_434_);
v___x_486_ = v___x_481_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_name_434_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_fst_479_);
v___x_486_ = v_reuseFailAlloc_510_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
lean_object* v___y_487_; uint8_t v___y_488_; 
lean_inc_ref(v_type_435_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_483_, v___x_484_, v_type_435_, v___x_486_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
if (v___y_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
lean_inc(v___y_487_);
v___x_489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_489_, 0, v___y_487_);
v___x_490_ = lean_array_push(v_fst_475_, v___x_489_);
v___x_491_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_435_);
if (v___x_491_ == 0)
{
lean_object* v_fvarId_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
lean_del_object(v___x_477_);
v_fvarId_492_ = lean_ctor_get(v___y_487_, 0);
lean_inc(v_fvarId_492_);
lean_dec(v___y_487_);
v___x_493_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_493_, 0, v_fvarId_492_);
v___x_494_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___x_490_, v___x_493_);
lean_dec_ref(v___x_490_);
v_code_442_ = v___x_494_;
v___y_443_ = v___y_463_;
goto v___jp_441_;
}
else
{
lean_object* v_fvarId_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_499_; 
v_fvarId_495_ = lean_ctor_get(v___y_487_, 0);
lean_inc(v_fvarId_495_);
lean_dec(v___y_487_);
v___x_496_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__4));
v___x_497_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_435_);
lean_inc_ref(v_type_435_);
if (v_isShared_478_ == 0)
{
lean_ctor_set_tag(v___x_477_, 13);
lean_ctor_set(v___x_477_, 1, v_fvarId_495_);
lean_ctor_set(v___x_477_, 0, v_type_435_);
v___x_499_ = v___x_477_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_type_435_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_fvarId_495_);
v___x_499_ = v_reuseFailAlloc_508_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_object* v___y_500_; uint8_t v___y_501_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_483_, v___x_496_, v___x_497_, v___x_499_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v_fvarId_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v_fvarId_502_ = lean_ctor_get(v___y_500_, 0);
lean_inc(v_fvarId_502_);
v___x_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_503_, 0, v___y_500_);
v___x_504_ = lean_array_push(v___x_490_, v___x_503_);
v___x_505_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_505_, 0, v_fvarId_502_);
v___x_506_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___x_504_, v___x_505_);
lean_dec_ref(v___x_504_);
v_code_442_ = v___x_506_;
v___y_443_ = v___y_463_;
goto v___jp_441_;
}
else
{
uint8_t v_tag_507_; 
lean_dec_ref(v___x_490_);
lean_dec(v___y_439_);
lean_dec_ref(v_type_435_);
lean_dec(v_name_434_);
lean_del_object(v___x_432_);
v_tag_507_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_507_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_509_; 
lean_del_object(v___x_477_);
lean_dec(v_fst_475_);
lean_dec(v___y_439_);
lean_dec_ref(v_type_435_);
lean_dec(v_name_434_);
lean_del_object(v___x_432_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_487_, v_tag_509_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_514_; 
lean_dec(v___y_439_);
lean_dec_ref(v_type_435_);
lean_dec(v_name_434_);
lean_del_object(v___x_432_);
v_tag_514_ = 1;
struct lean_results_1 _res = {v___y_472_, v_tag_514_};
return _res;
}
}
}
else
{
uint8_t v_tag_534_; 
lean_dec_ref(v_params_436_);
lean_dec_ref(v_type_435_);
lean_dec(v_name_434_);
lean_del_object(v___x_432_);
lean_dec_ref(v_value_430_);
lean_dec_ref(v_toSignature_429_);
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_439_, v_tag_534_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___boxed(lean_object* v_original_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(v_original_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v_a_541_);
lean_dec_ref(v_a_540_);
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2(lean_object* v_fvarId_544_, lean_object* v___x_545_, lean_object* v_sig_546_, lean_object* v_a_547_, lean_object* v_as_548_, size_t v_sz_549_, size_t v_i_550_, lean_object* v_b_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___redArg(v_fvarId_544_, v___x_545_, v_sig_546_, v_a_547_, v_as_548_, v_sz_549_, v_i_550_, v_b_551_, v___y_555_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2___boxed(lean_object* v_fvarId_559_, lean_object* v___x_560_, lean_object* v_sig_561_, lean_object* v_a_562_, lean_object* v_as_563_, lean_object* v_sz_564_, lean_object* v_i_565_, lean_object* v_b_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
size_t v_sz_boxed_572_; size_t v_i_boxed_573_; lean_object* v_res_574_; 
v_sz_boxed_572_ = lean_unbox_usize(v_sz_564_);
lean_dec(v_sz_564_);
v_i_boxed_573_ = lean_unbox_usize(v_i_565_);
lean_dec(v_i_565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion_spec__2_spec__2(v_fvarId_559_, v___x_560_, v_sig_561_, v_a_562_, v_as_563_, v_sz_boxed_572_, v_i_boxed_573_, v_b_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec_ref(v_as_563_);
lean_dec_ref(v___x_560_);
lean_dec(v_fvarId_559_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(lean_object* v_as_575_, size_t v_i_576_, size_t v_stop_577_, lean_object* v_b_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v_a_585_; uint8_t v___x_590_; 
v___x_590_ = lean_usize_dec_eq(v_i_576_, v_stop_577_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v_toSignature_592_; lean_object* v___y_593_; uint8_t v___y_594_; 
v___x_591_ = lean_array_uget_borrowed(v_as_575_, v_i_576_);
v_toSignature_592_ = lean_ctor_get(v___x_591_, 0);
lean_inc_ref(v_toSignature_592_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(v_toSignature_592_, v___y_582_);
v___y_593_ = _res.v0;
v___y_594_ = _res.v1;
}
if (v___y_594_ == 0)
{
uint8_t v___x_595_; 
v___x_595_ = lean_unbox(v___y_593_);
lean_dec(v___y_593_);
if (v___x_595_ == 0)
{
v_a_585_ = v_b_578_;
goto v___jp_584_;
}
else
{
lean_object* v___y_596_; uint8_t v___y_597_; 
lean_inc(v___x_591_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion(v___x_591_, v___y_579_, v___y_580_, v___y_581_, v___y_582_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
lean_object* v___x_598_; 
v___x_598_ = lean_array_push(v_b_578_, v___y_596_);
v_a_585_ = v___x_598_;
goto v___jp_584_;
}
else
{
uint8_t v_tag_599_; 
lean_dec_ref(v_b_578_);
v_tag_599_ = 1;
struct lean_results_1 _res = {v___y_596_, v_tag_599_};
return _res;
}
}
}
else
{
uint8_t v_tag_600_; 
lean_dec_ref(v_b_578_);
v_tag_600_ = 1;
struct lean_results_1 _res = {v___y_593_, v_tag_600_};
return _res;
}
}
else
{
uint8_t v_tag_601_; 
v_tag_601_ = 0;
struct lean_results_1 _res = {v_b_578_, v_tag_601_};
return _res;
}
v___jp_584_:
{
size_t v___x_586_; size_t v___x_587_; 
v___x_586_ = ((size_t)1ULL);
v___x_587_ = lean_usize_add(v_i_576_, v___x_586_);
v_i_576_ = v___x_587_;
v_b_578_ = v_a_585_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0___boxed(lean_object* v_as_602_, lean_object* v_i_603_, lean_object* v_stop_604_, lean_object* v_b_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
size_t v_i_boxed_611_; size_t v_stop_boxed_612_; lean_object* v_res_613_; 
v_i_boxed_611_ = lean_unbox_usize(v_i_603_);
lean_dec(v_i_603_);
v_stop_boxed_612_ = lean_unbox_usize(v_stop_604_);
lean_dec(v_stop_604_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(v_as_602_, v_i_boxed_611_, v_stop_boxed_612_, v_b_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec_ref(v_as_602_);
return v_res_613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(lean_object* v_as_616_, lean_object* v_start_617_, lean_object* v_stop_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
lean_object* v___x_624_; uint8_t v___x_625_; 
v___x_624_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0));
v___x_625_ = lean_nat_dec_lt(v_start_617_, v_stop_618_);
if (v___x_625_ == 0)
{
uint8_t v_tag_626_; 
v_tag_626_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_626_};
return _res;
}
else
{
lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_627_ = lean_array_get_size(v_as_616_);
v___x_628_ = lean_nat_dec_le(v_stop_618_, v___x_627_);
if (v___x_628_ == 0)
{
uint8_t v___x_629_; 
v___x_629_ = lean_nat_dec_lt(v_start_617_, v___x_627_);
if (v___x_629_ == 0)
{
uint8_t v_tag_630_; 
v_tag_630_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_630_};
return _res;
}
else
{
size_t v___x_631_; size_t v___x_632_; 
v___x_631_ = lean_usize_of_nat(v_start_617_);
v___x_632_ = lean_usize_of_nat(v___x_627_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(v_as_616_, v___x_631_, v___x_632_, v___x_624_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
}
}
else
{
size_t v___x_635_; size_t v___x_636_; 
v___x_635_ = lean_usize_of_nat(v_start_617_);
v___x_636_ = lean_usize_of_nat(v_stop_618_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0_spec__0(v_as_616_, v___x_635_, v___x_636_, v___x_624_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___boxed(lean_object* v_as_639_, lean_object* v_start_640_, lean_object* v_stop_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_){
_start:
{
lean_object* v_res_647_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(v_as_639_, v_start_640_, v_stop_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
v_res_647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_647_, 0, _res.v0);
}
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v_stop_641_);
lean_dec(v_start_640_);
lean_dec_ref(v_as_639_);
return v_res_647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_addBoxedVersions(lean_object* v_decls_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___y_656_; uint8_t v___y_657_; 
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_655_ = lean_array_get_size(v_decls_648_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0(v_decls_648_, v___x_654_, v___x_655_, v_a_649_, v_a_650_, v_a_651_, v_a_652_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
lean_object* v___x_658_; uint8_t v_tag_659_; 
v___x_658_ = l_Array_append___redArg(v_decls_648_, v___y_656_);
lean_dec(v___y_656_);
v_tag_659_ = 0;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
else
{
lean_dec_ref(v_decls_648_);
struct lean_results_1 _res = {v___y_656_, v___y_657_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addBoxedVersions___boxed(lean_object* v_decls_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_res_666_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_addBoxedVersions(v_decls_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
v_res_666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_666_, 0, _res.v0);
}
lean_dec(v_a_664_);
lean_dec_ref(v_a_663_);
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
return v_res_666_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg(lean_object* v_a_667_){
_start:
{
lean_object* v_currDeclResultType_669_; uint8_t v_tag_670_; 
v_currDeclResultType_669_ = lean_ctor_get(v_a_667_, 1);
v_tag_670_ = 0;
lean_inc_ref(v_currDeclResultType_669_);
struct lean_results_1 _res = {v_currDeclResultType_669_, v_tag_670_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg___boxed(lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___redArg(v_a_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec_ref(v_a_671_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType(lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
lean_object* v_currDeclResultType_681_; uint8_t v_tag_682_; 
v_currDeclResultType_681_ = lean_ctor_get(v_a_674_, 1);
v_tag_682_ = 0;
lean_inc_ref(v_currDeclResultType_681_);
struct lean_results_1 _res = {v_currDeclResultType_681_, v_tag_682_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType___boxed(lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v_res_690_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_getResultType(v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
return v_res_690_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(lean_object* v_t_u2081_691_, lean_object* v_t_u2082_692_){
_start:
{
uint8_t v___y_694_; uint8_t v___x_697_; uint8_t v___x_698_; 
v___x_697_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_t_u2081_691_);
v___x_698_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_t_u2082_692_);
if (v___x_698_ == 0)
{
if (v___x_697_ == 0)
{
uint8_t v___x_699_; 
v___x_699_ = 1;
v___y_694_ = v___x_699_;
goto v___jp_693_;
}
else
{
return v___x_698_;
}
}
else
{
if (v___x_697_ == 0)
{
return v___x_697_;
}
else
{
v___y_694_ = v___x_697_;
goto v___jp_693_;
}
}
v___jp_693_:
{
uint8_t v___x_695_; 
v___x_695_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_t_u2081_691_);
if (v___x_695_ == 0)
{
return v___y_694_;
}
else
{
uint8_t v___x_696_; 
v___x_696_ = lean_expr_eqv(v_t_u2081_691_, v_t_u2082_692_);
return v___x_696_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing___boxed(lean_object* v_t_u2081_700_, lean_object* v_t_u2082_701_){
_start:
{
uint8_t v_res_702_; lean_object* v_r_703_; 
v_res_702_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v_t_u2081_700_, v_t_u2082_701_);
lean_dec_ref(v_t_u2082_701_);
lean_dec_ref(v_t_u2081_700_);
v_r_703_ = lean_box(v_res_702_);
return v_r_703_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(lean_object* v_x_706_, lean_object* v_xType_707_, lean_object* v_a_708_){
_start:
{
lean_object* v___y_711_; 
if (lean_ptr_tag(v_xType_707_) == 4)
{
lean_object* v_declName_729_; 
v_declName_729_ = lean_ctor_get(v_xType_707_, 0);
if (lean_obj_tag(v_declName_729_) == 1)
{
lean_object* v_pre_730_; 
v_pre_730_ = lean_ctor_get(v_declName_729_, 0);
if (lean_obj_tag(v_pre_730_) == 0)
{
lean_object* v_us_731_; lean_object* v_str_732_; lean_object* v___x_733_; uint8_t v___x_734_; 
v_us_731_ = lean_ctor_get(v_xType_707_, 1);
v_str_732_ = lean_ctor_get(v_declName_729_, 1);
v___x_733_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__0));
v___x_734_ = lean_string_dec_eq(v_str_732_, v___x_733_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___closed__1));
v___x_736_ = lean_string_dec_eq(v_str_732_, v___x_735_);
if (v___x_736_ == 0)
{
v___y_711_ = v_a_708_;
goto v___jp_710_;
}
else
{
if (lean_obj_tag(v_us_731_) == 0)
{
goto v___jp_726_;
}
else
{
v___y_711_ = v_a_708_;
goto v___jp_710_;
}
}
}
else
{
if (lean_obj_tag(v_us_731_) == 0)
{
goto v___jp_726_;
}
else
{
v___y_711_ = v_a_708_;
goto v___jp_710_;
}
}
}
else
{
v___y_711_ = v_a_708_;
goto v___jp_710_;
}
}
else
{
v___y_711_ = v_a_708_;
goto v___jp_710_;
}
}
else
{
v___y_711_ = v_a_708_;
goto v___jp_710_;
}
v___jp_710_:
{
uint8_t v___x_712_; lean_object* v___y_713_; uint8_t v___y_714_; 
v___x_712_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_712_, v_x_706_, v___y_711_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
if (v___y_714_ == 0)
{
if (lean_obj_tag(v___y_713_) == 1)
{
lean_object* v_val_715_; 
v_val_715_ = lean_ctor_get(v___y_713_, 0);
switch(lean_obj_tag(v_val_715_))
{
case 0:
{
struct lean_results_1 _res = {v___y_713_, v___y_714_};
return _res;
}
case 9:
{
lean_object* v_args_716_; lean_object* v___x_717_; lean_object* v___x_718_; uint8_t v___x_719_; 
v_args_716_ = lean_ctor_get(v_val_715_, 1);
v___x_717_ = lean_array_get_size(v_args_716_);
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = lean_nat_dec_eq(v___x_717_, v___x_718_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; uint8_t v_tag_721_; 
lean_dec_ref_known(v___y_713_, 1);
v___x_720_ = lean_box(0);
v_tag_721_ = 0;
struct lean_results_1 _res = {v___x_720_, v_tag_721_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_713_, v___y_714_};
return _res;
}
}
default: 
{
lean_object* v___x_722_; uint8_t v_tag_723_; 
lean_dec_ref_known(v___y_713_, 1);
v___x_722_ = lean_box(0);
v_tag_723_ = 0;
struct lean_results_1 _res = {v___x_722_, v_tag_723_};
return _res;
}
}
}
else
{
lean_object* v___x_724_; uint8_t v_tag_725_; 
lean_dec(v___y_713_);
v___x_724_ = lean_box(0);
v_tag_725_ = 0;
struct lean_results_1 _res = {v___x_724_, v_tag_725_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_713_, v___y_714_};
return _res;
}
}
v___jp_726_:
{
lean_object* v___x_727_; uint8_t v_tag_728_; 
v___x_727_ = lean_box(0);
v_tag_728_ = 0;
struct lean_results_1 _res = {v___x_727_, v_tag_728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg___boxed(lean_object* v_x_737_, lean_object* v_xType_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_res_741_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(v_x_737_, v_xType_738_, v_a_739_);
v_res_741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_741_, 0, _res.v0);
}
lean_dec(v_a_739_);
lean_dec_ref(v_xType_738_);
lean_dec(v_x_737_);
return v_res_741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing(lean_object* v_x_742_, lean_object* v_xType_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(v_x_742_, v_xType_743_, v_a_747_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___boxed(lean_object* v_x_753_, lean_object* v_xType_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_){
_start:
{
lean_object* v_res_762_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing(v_x_753_, v_xType_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_);
v_res_762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_762_, 0, _res.v0);
}
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
lean_dec_ref(v_xType_754_);
lean_dec(v_x_753_);
return v_res_762_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(lean_object* v_fvarId_768_, lean_object* v_fvarIdType_769_, lean_object* v_expectedType_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
uint8_t v___x_778_; 
v___x_778_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_expectedType_770_);
if (v___x_778_ == 0)
{
uint8_t v___x_779_; lean_object* v___y_780_; uint8_t v___y_781_; 
v___x_779_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_isExpensiveConstantValueBoxing___redArg(v_fvarId_768_, v_fvarIdType_769_, v_a_774_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
if (!lean_is_scalar(v___y_780_))
{
lean_object* v_val_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_853_; 
lean_dec(v_fvarId_768_);
v_val_784_ = lean_ctor_get(v___y_780_, 0);
v_isSharedCheck_853_ = !lean_is_exclusive(v___y_780_);
if (v_isSharedCheck_853_ == 0)
{
v___x_786_ = v___y_780_;
v_isShared_787_ = v_isSharedCheck_853_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_val_784_);
lean_dec(v___y_780_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_853_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
uint8_t v___x_788_; lean_object* v___x_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v___x_788_ = 1;
v___x_789_ = lean_box(0);
lean_inc_ref(v_fvarIdType_769_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_788_, v___x_789_, v_fvarIdType_769_, v_val_784_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
if (v___y_791_ == 0)
{
lean_object* v_fvarId_792_; lean_object* v___x_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
v_fvarId_792_ = lean_ctor_get(v___y_790_, 0);
lean_inc(v_fvarId_792_);
v___x_793_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_793_, 0, v_fvarIdType_769_);
lean_ctor_set(v___x_793_, 1, v_fvarId_792_);
lean_inc_ref(v_expectedType_770_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_788_, v___x_789_, v_expectedType_770_, v___x_793_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
lean_object* v_fvarId_796_; lean_object* v___x_798_; 
v_fvarId_796_ = lean_ctor_get(v___y_794_, 0);
lean_inc(v_fvarId_796_);
if (v_isShared_787_ == 0)
{
lean_ctor_set_tag(v___x_786_, 5);
lean_ctor_set(v___x_786_, 0, v_fvarId_796_);
v___x_798_ = v___x_786_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_fvarId_796_);
v___x_798_ = v_reuseFailAlloc_850_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v_currDecl_802_; lean_object* v_nextAuxIdx_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_848_; 
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v___y_794_);
lean_ctor_set(v___x_799_, 1, v___x_798_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v___y_790_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
v___x_801_ = lean_st_ref_get(v_a_772_);
v_currDecl_802_ = lean_ctor_get(v_a_771_, 0);
v_nextAuxIdx_803_ = lean_ctor_get(v___x_801_, 1);
v_isSharedCheck_848_ = !lean_is_exclusive(v___x_801_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; 
v_unused_849_ = lean_ctor_get(v___x_801_, 0);
lean_dec(v_unused_849_);
v___x_805_ = v___x_801_;
v_isShared_806_ = v_isSharedCheck_848_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_nextAuxIdx_803_);
lean_dec(v___x_801_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_848_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___y_816_; uint8_t v___y_817_; 
v___x_807_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__1));
v___x_808_ = lean_name_append_index_after(v___x_807_, v_nextAuxIdx_803_);
lean_inc(v_currDecl_802_);
v___x_809_ = l_Lean_Name_append(v_currDecl_802_, v___x_808_);
v___x_810_ = lean_box(0);
v___x_811_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___closed__2));
lean_inc(v___x_809_);
v___x_812_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_812_, 0, v___x_809_);
lean_ctor_set(v___x_812_, 1, v___x_810_);
lean_ctor_set(v___x_812_, 2, v_expectedType_770_);
lean_ctor_set(v___x_812_, 3, v___x_811_);
lean_ctor_set_uint8(v___x_812_, sizeof(void*)*4, v___x_779_);
v___x_813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_813_, 0, v___x_800_);
v___x_814_ = lean_box(0);
v___x_815_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_815_, 0, v___x_812_);
lean_ctor_set(v___x_815_, 1, v___x_813_);
lean_ctor_set(v___x_815_, 2, v___x_814_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*3, v___x_778_);
lean_inc_ref(v___x_815_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_cacheAuxDecl___redArg(v___x_788_, v___x_815_, v_a_775_, v_a_776_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
if (!lean_is_scalar(v___y_816_))
{
lean_object* v_declName_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
lean_dec(v___x_809_);
v_declName_839_ = lean_ctor_get(v___y_816_, 0);
lean_inc(v_declName_839_);
lean_dec_ref_known(v___y_816_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseDecl(v___x_788_, v___x_815_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
lean_object* v___x_843_; 
lean_dec(v___y_840_);
if (v_isShared_806_ == 0)
{
lean_ctor_set_tag(v___x_805_, 9);
lean_ctor_set(v___x_805_, 1, v___x_811_);
lean_ctor_set(v___x_805_, 0, v_declName_839_);
v___x_843_ = v___x_805_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_declName_839_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v___x_811_);
v___x_843_ = v_reuseFailAlloc_845_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
uint8_t v_tag_844_; 
v_tag_844_ = 0;
struct lean_results_1 _res = {v___x_843_, v_tag_844_};
return _res;
}
}
else
{
uint8_t v_tag_846_; 
lean_dec(v_declName_839_);
lean_del_object(v___x_805_);
v_tag_846_ = 1;
struct lean_results_1 _res = {v___y_840_, v_tag_846_};
return _res;
}
}
else
{
lean_object* v___x_818_; lean_object* v_auxDecls_819_; lean_object* v_nextAuxIdx_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_838_; 
v___x_818_ = lean_st_ref_take(v_a_772_);
v_auxDecls_819_ = lean_ctor_get(v___x_818_, 0);
v_nextAuxIdx_820_ = lean_ctor_get(v___x_818_, 1);
v_isSharedCheck_838_ = !lean_is_exclusive(v___x_818_);
if (v_isSharedCheck_838_ == 0)
{
v___x_822_ = v___x_818_;
v_isShared_823_ = v_isSharedCheck_838_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_nextAuxIdx_820_);
lean_inc(v_auxDecls_819_);
lean_dec(v___x_818_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_838_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_828_; 
lean_inc_ref(v___x_815_);
v___x_824_ = lean_array_push(v_auxDecls_819_, v___x_815_);
v___x_825_ = lean_unsigned_to_nat(1u);
v___x_826_ = lean_nat_add(v_nextAuxIdx_820_, v___x_825_);
lean_dec(v_nextAuxIdx_820_);
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 1, v___x_826_);
lean_ctor_set(v___x_822_, 0, v___x_824_);
v___x_828_ = v___x_822_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_824_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v___x_826_);
v___x_828_ = v_reuseFailAlloc_837_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
lean_object* v___x_829_; lean_object* v___y_830_; uint8_t v___y_831_; 
v___x_829_ = lean_st_ref_put(v_a_772_, v___x_828_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveImpure___redArg(v___x_815_, v_a_776_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
if (v___y_831_ == 0)
{
lean_object* v___x_833_; 
lean_dec(v___y_830_);
if (v_isShared_806_ == 0)
{
lean_ctor_set_tag(v___x_805_, 9);
lean_ctor_set(v___x_805_, 1, v___x_811_);
lean_ctor_set(v___x_805_, 0, v___x_809_);
v___x_833_ = v___x_805_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_809_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v___x_811_);
v___x_833_ = v_reuseFailAlloc_835_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
uint8_t v_tag_834_; 
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_833_, v_tag_834_};
return _res;
}
}
else
{
uint8_t v_tag_836_; 
lean_dec(v___x_809_);
lean_del_object(v___x_805_);
v_tag_836_ = 1;
struct lean_results_1 _res = {v___y_830_, v_tag_836_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_847_; 
lean_dec_ref_known(v___x_815_, 3);
lean_dec(v___x_809_);
lean_del_object(v___x_805_);
v_tag_847_ = 1;
struct lean_results_1 _res = {v___y_816_, v_tag_847_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_851_; 
lean_dec(v___y_790_);
lean_del_object(v___x_786_);
lean_dec_ref(v_expectedType_770_);
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_794_, v_tag_851_};
return _res;
}
}
else
{
uint8_t v_tag_852_; 
lean_del_object(v___x_786_);
lean_dec_ref(v_expectedType_770_);
lean_dec_ref(v_fvarIdType_769_);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_790_, v_tag_852_};
return _res;
}
}
}
else
{
lean_object* v___x_782_; uint8_t v_tag_783_; 
lean_dec_ref(v_expectedType_770_);
v___x_782_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_782_, 0, v_fvarIdType_769_);
lean_ctor_set(v___x_782_, 1, v_fvarId_768_);
v_tag_783_ = 0;
struct lean_results_1 _res = {v___x_782_, v_tag_783_};
return _res;
}
}
else
{
uint8_t v_tag_854_; 
lean_dec_ref(v_expectedType_770_);
lean_dec_ref(v_fvarIdType_769_);
lean_dec(v_fvarId_768_);
v_tag_854_ = 1;
struct lean_results_1 _res = {v___y_780_, v_tag_854_};
return _res;
}
}
else
{
lean_object* v___x_855_; uint8_t v_tag_856_; 
lean_dec_ref(v_expectedType_770_);
lean_dec_ref(v_fvarIdType_769_);
v___x_855_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v___x_855_, 0, v_fvarId_768_);
v_tag_856_ = 0;
struct lean_results_1 _res = {v___x_855_, v_tag_856_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast___boxed(lean_object* v_fvarId_857_, lean_object* v_fvarIdType_858_, lean_object* v_expectedType_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
lean_object* v_res_867_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_857_, v_fvarIdType_858_, v_expectedType_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_);
v_res_867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_867_, 0, _res.v0);
}
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
return v_res_867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded(lean_object* v_fvarId_868_, lean_object* v_expectedType_869_, lean_object* v_k_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_){
_start:
{
lean_object* v___y_878_; uint8_t v___y_879_; 
lean_inc(v_fvarId_868_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_868_, v_a_873_, v_a_874_, v_a_875_, v_a_876_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
uint8_t v___x_880_; 
v___x_880_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_878_, v_expectedType_869_);
if (v___x_880_ == 0)
{
lean_object* v___y_881_; uint8_t v___y_882_; 
lean_inc_ref(v_expectedType_869_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_868_, v___y_878_, v_expectedType_869_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_);
v___y_881_ = _res.v0;
v___y_882_ = _res.v1;
}
if (v___y_882_ == 0)
{
uint8_t v___x_883_; lean_object* v___x_884_; lean_object* v___y_885_; uint8_t v___y_886_; 
v___x_883_ = 1;
v___x_884_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_883_, v___x_884_, v_expectedType_869_, v___y_881_, v_a_873_, v_a_874_, v_a_875_, v_a_876_);
v___y_885_ = _res.v0;
v___y_886_ = _res.v1;
}
if (v___y_886_ == 0)
{
lean_object* v_fvarId_887_; lean_object* v___x_888_; 
v_fvarId_887_ = lean_ctor_get(v___y_885_, 0);
lean_inc(v_a_876_);
lean_inc_ref(v_a_875_);
lean_inc(v_a_874_);
lean_inc_ref(v_a_873_);
lean_inc(v_a_872_);
lean_inc_ref(v_a_871_);
lean_inc(v_fvarId_887_);
v___x_888_ = lean_apply_8(v_k_870_, v_fvarId_887_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, lean_box(0));
if (lean_ptr_tag(v___x_888_) == 0)
{
lean_object* v_a_889_; lean_object* v___x_890_; uint8_t v_tag_891_; 
v_a_889_ = lean_ctor_get(v___x_888_, 0);
lean_inc(v_a_889_);
lean_dec_ref_known(v___x_888_, 1);
v___x_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_890_, 0, v___y_885_);
lean_ctor_set(v___x_890_, 1, v_a_889_);
v_tag_891_ = 0;
struct lean_results_1 _res = {v___x_890_, v_tag_891_};
return _res;
}
else
{
lean_dec(v___y_885_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_888_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_888_);
lean_dec_ref(v___x_888_);
return _res;
}
}
else
{
uint8_t v_tag_892_; 
lean_dec_ref(v_k_870_);
v_tag_892_ = 1;
struct lean_results_1 _res = {v___y_885_, v_tag_892_};
return _res;
}
}
else
{
uint8_t v_tag_893_; 
lean_dec_ref(v_k_870_);
lean_dec_ref(v_expectedType_869_);
v_tag_893_ = 1;
struct lean_results_1 _res = {v___y_881_, v_tag_893_};
return _res;
}
}
else
{
lean_object* v___x_894_; 
lean_dec(v___y_878_);
lean_dec_ref(v_expectedType_869_);
lean_inc(v_a_876_);
lean_inc_ref(v_a_875_);
lean_inc(v_a_874_);
lean_inc_ref(v_a_873_);
lean_inc(v_a_872_);
lean_inc_ref(v_a_871_);
v___x_894_ = lean_apply_8(v_k_870_, v_fvarId_868_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_894_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_894_);
lean_dec_ref(v___x_894_);
return _res;
}
}
else
{
uint8_t v_tag_895_; 
lean_dec_ref(v_k_870_);
lean_dec_ref(v_expectedType_869_);
lean_dec(v_fvarId_868_);
v_tag_895_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_895_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded___boxed(lean_object* v_fvarId_896_, lean_object* v_expectedType_897_, lean_object* v_k_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_){
_start:
{
lean_object* v_res_906_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castVarIfNeeded(v_fvarId_896_, v_expectedType_897_, v_k_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
return v_res_906_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(lean_object* v_arg_907_, lean_object* v_k_908_, lean_object* v_x_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateFVarImp___redArg(v_arg_907_, v_x_909_);
lean_inc(v___y_915_);
lean_inc_ref(v___y_914_);
lean_inc(v___y_913_);
lean_inc_ref(v___y_912_);
lean_inc(v___y_911_);
lean_inc_ref(v___y_910_);
v___x_918_ = lean_apply_8(v_k_908_, v___x_917_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_918_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_918_);
lean_dec_ref(v___x_918_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0___boxed(lean_object* v_arg_919_, lean_object* v_k_920_, lean_object* v_x_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(v_arg_919_, v_k_920_, v_x_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded(lean_object* v_arg_930_, lean_object* v_expectedType_931_, lean_object* v_k_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_){
_start:
{
if (!lean_is_scalar(v_arg_930_))
{
lean_object* v_fvarId_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v_fvarId_941_ = lean_ctor_get(v_arg_930_, 0);
lean_inc(v_fvarId_941_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_941_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
if (v___y_943_ == 0)
{
uint8_t v___x_944_; 
v___x_944_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_942_, v_expectedType_931_);
if (v___x_944_ == 0)
{
lean_object* v___y_945_; uint8_t v___y_946_; 
lean_inc_ref(v_expectedType_931_);
lean_inc(v_fvarId_941_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_941_, v___y_942_, v_expectedType_931_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
uint8_t v___x_947_; lean_object* v___x_948_; lean_object* v___y_949_; uint8_t v___y_950_; 
v___x_947_ = 1;
v___x_948_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_947_, v___x_948_, v_expectedType_931_, v___y_945_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v_fvarId_951_; lean_object* v___y_952_; uint8_t v___y_953_; 
v_fvarId_951_ = lean_ctor_get(v___y_949_, 0);
lean_inc(v_fvarId_951_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(v_arg_930_, v_k_932_, v_fvarId_951_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
v___y_952_ = _res.v0;
v___y_953_ = _res.v1;
}
if (v___y_953_ == 0)
{
lean_object* v___x_954_; uint8_t v_tag_955_; 
v___x_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_954_, 0, v___y_949_);
lean_ctor_set(v___x_954_, 1, v___y_952_);
v_tag_955_ = 0;
struct lean_results_1 _res = {v___x_954_, v_tag_955_};
return _res;
}
else
{
lean_dec(v___y_949_);
struct lean_results_1 _res = {v___y_952_, v___y_953_};
return _res;
}
}
else
{
uint8_t v_tag_956_; 
lean_dec_ref_known(v_arg_930_, 1);
lean_dec_ref(v_k_932_);
v_tag_956_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_956_};
return _res;
}
}
else
{
uint8_t v_tag_957_; 
lean_dec_ref_known(v_arg_930_, 1);
lean_dec_ref(v_k_932_);
lean_dec_ref(v_expectedType_931_);
v_tag_957_ = 1;
struct lean_results_1 _res = {v___y_945_, v_tag_957_};
return _res;
}
}
else
{
lean_inc(v_fvarId_941_);
lean_dec(v___y_942_);
lean_dec_ref(v_expectedType_931_);
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___lam__0(v_arg_930_, v_k_932_, v_fvarId_941_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
}
}
else
{
uint8_t v_tag_960_; 
lean_dec_ref_known(v_arg_930_, 1);
lean_dec_ref(v_k_932_);
lean_dec_ref(v_expectedType_931_);
v_tag_960_ = 1;
struct lean_results_1 _res = {v___y_942_, v_tag_960_};
return _res;
}
}
else
{
lean_object* v___x_940_; 
lean_dec_ref(v_expectedType_931_);
lean_inc(v_a_938_);
lean_inc_ref(v_a_937_);
lean_inc(v_a_936_);
lean_inc_ref(v_a_935_);
lean_inc(v_a_934_);
lean_inc_ref(v_a_933_);
v___x_940_ = lean_apply_8(v_k_932_, v_arg_930_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_940_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_940_);
lean_dec_ref(v___x_940_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded___boxed(lean_object* v_arg_961_, lean_object* v_expectedType_962_, lean_object* v_k_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_){
_start:
{
lean_object* v_res_971_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgIfNeeded(v_arg_961_, v_expectedType_962_, v_k_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_);
v_res_971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_971_, 0, _res.v0);
}
lean_dec(v_a_969_);
lean_dec_ref(v_a_968_);
lean_dec(v_a_967_);
lean_dec_ref(v_a_966_);
lean_dec(v_a_965_);
lean_dec_ref(v_a_964_);
return v_res_971_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(lean_object* v_upperBound_972_, lean_object* v_args_973_, lean_object* v_typeFromIdx_974_, lean_object* v_a_975_, lean_object* v_b_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
lean_object* v_a_985_; uint8_t v___x_990_; 
v___x_990_ = lean_nat_dec_lt(v_a_975_, v_upperBound_972_);
if (v___x_990_ == 0)
{
uint8_t v_tag_991_; 
lean_dec(v_a_975_);
lean_dec_ref(v_typeFromIdx_974_);
v_tag_991_ = 0;
struct lean_results_1 _res = {v_b_976_, v_tag_991_};
return _res;
}
else
{
lean_object* v_fst_992_; lean_object* v_snd_993_; lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1035_; 
v_fst_992_ = lean_ctor_get(v_b_976_, 0);
v_snd_993_ = lean_ctor_get(v_b_976_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_b_976_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_995_ = v_b_976_;
v_isShared_996_ = v_isSharedCheck_1035_;
goto v_resetjp_994_;
}
else
{
lean_inc(v_snd_993_);
lean_inc(v_fst_992_);
lean_dec(v_b_976_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1035_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v___x_997_; 
v___x_997_ = lean_array_fget(v_args_973_, v_a_975_);
if (!lean_is_scalar(v___x_997_))
{
lean_object* v_fvarId_1002_; lean_object* v___x_1003_; lean_object* v___y_1004_; uint8_t v___y_1005_; 
v_fvarId_1002_ = lean_ctor_get(v___x_997_, 0);
lean_inc_ref(v_typeFromIdx_974_);
lean_inc(v_a_975_);
v___x_1003_ = lean_apply_1(v_typeFromIdx_974_, v_a_975_);
lean_inc(v_fvarId_1002_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_1002_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
if (v___y_1005_ == 0)
{
uint8_t v___x_1006_; 
v___x_1006_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_1004_, v___x_1003_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1028_; 
lean_inc(v_fvarId_1002_);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1028_ == 0)
{
lean_object* v_unused_1029_; 
v_unused_1029_ = lean_ctor_get(v___x_997_, 0);
lean_dec(v_unused_1029_);
v___x_1008_ = v___x_997_;
v_isShared_1009_ = v_isSharedCheck_1028_;
goto v_resetjp_1007_;
}
else
{
lean_dec(v___x_997_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1028_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v___y_1010_; uint8_t v___y_1011_; 
lean_inc_ref(v___x_1003_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_1002_, v___y_1004_, v___x_1003_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
v___y_1010_ = _res.v0;
v___y_1011_ = _res.v1;
}
if (v___y_1011_ == 0)
{
uint8_t v___x_1012_; lean_object* v___x_1013_; lean_object* v___y_1014_; uint8_t v___y_1015_; 
v___x_1012_ = 1;
v___x_1013_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1012_, v___x_1013_, v___x_1003_, v___y_1010_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
v___y_1014_ = _res.v0;
v___y_1015_ = _res.v1;
}
if (v___y_1015_ == 0)
{
lean_object* v_fvarId_1016_; lean_object* v___x_1018_; 
v_fvarId_1016_ = lean_ctor_get(v___y_1014_, 0);
lean_inc(v_fvarId_1016_);
if (v_isShared_1009_ == 0)
{
lean_ctor_set(v___x_1008_, 0, v_fvarId_1016_);
v___x_1018_ = v___x_1008_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v_fvarId_1016_);
v___x_1018_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1023_; 
v___x_1019_ = lean_array_push(v_fst_992_, v___x_1018_);
v___x_1020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1020_, 0, v___y_1014_);
v___x_1021_ = lean_array_push(v_snd_993_, v___x_1020_);
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 1, v___x_1021_);
lean_ctor_set(v___x_995_, 0, v___x_1019_);
v___x_1023_ = v___x_995_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1019_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v___x_1021_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
v_a_985_ = v___x_1023_;
goto v___jp_984_;
}
}
}
else
{
uint8_t v_tag_1026_; 
lean_del_object(v___x_1008_);
lean_del_object(v___x_995_);
lean_dec(v_snd_993_);
lean_dec(v_fst_992_);
lean_dec(v_a_975_);
lean_dec_ref(v_typeFromIdx_974_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_1014_, v_tag_1026_};
return _res;
}
}
else
{
uint8_t v_tag_1027_; 
lean_del_object(v___x_1008_);
lean_dec_ref(v___x_1003_);
lean_del_object(v___x_995_);
lean_dec(v_snd_993_);
lean_dec(v_fst_992_);
lean_dec(v_a_975_);
lean_dec_ref(v_typeFromIdx_974_);
v_tag_1027_ = 1;
struct lean_results_1 _res = {v___y_1010_, v_tag_1027_};
return _res;
}
}
}
else
{
lean_object* v___x_1030_; lean_object* v___x_1032_; 
lean_dec(v___y_1004_);
lean_dec_ref(v___x_1003_);
v___x_1030_ = lean_array_push(v_fst_992_, v___x_997_);
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 0, v___x_1030_);
v___x_1032_ = v___x_995_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v___x_1030_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_snd_993_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
v_a_985_ = v___x_1032_;
goto v___jp_984_;
}
}
}
else
{
uint8_t v_tag_1034_; 
lean_dec_ref(v___x_1003_);
lean_dec_ref_known(v___x_997_, 1);
lean_del_object(v___x_995_);
lean_dec(v_snd_993_);
lean_dec(v_fst_992_);
lean_dec(v_a_975_);
lean_dec_ref(v_typeFromIdx_974_);
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1034_};
return _res;
}
}
else
{
lean_object* v___x_998_; lean_object* v___x_1000_; 
v___x_998_ = lean_array_push(v_fst_992_, v___x_997_);
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 0, v___x_998_);
v___x_1000_ = v___x_995_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_998_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v_snd_993_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
v_a_985_ = v___x_1000_;
goto v___jp_984_;
}
}
}
}
v___jp_984_:
{
lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_986_ = lean_unsigned_to_nat(1u);
v___x_987_ = lean_nat_add(v_a_975_, v___x_986_);
lean_dec(v_a_975_);
v_a_975_ = v___x_987_;
v_b_976_ = v_a_985_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg___boxed(lean_object* v_upperBound_1036_, lean_object* v_args_1037_, lean_object* v_typeFromIdx_1038_, lean_object* v_a_1039_, lean_object* v_b_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v_res_1048_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(v_upperBound_1036_, v_args_1037_, v_typeFromIdx_1038_, v_a_1039_, v_b_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
v_res_1048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1048_, 0, _res.v0);
}
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec(v___y_1044_);
lean_dec_ref(v___y_1043_);
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec_ref(v_args_1037_);
lean_dec(v_upperBound_1036_);
return v_res_1048_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(lean_object* v_args_1049_, lean_object* v_typeFromIdx_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_){
_start:
{
lean_object* v___x_1058_; lean_object* v_newArgs_1059_; lean_object* v___x_1060_; lean_object* v_casters_1061_; lean_object* v___x_1062_; lean_object* v___y_1063_; uint8_t v___y_1064_; 
v___x_1058_ = lean_array_get_size(v_args_1049_);
v_newArgs_1059_ = lean_mk_empty_array_with_capacity(v___x_1058_);
v___x_1060_ = lean_unsigned_to_nat(0u);
v_casters_1061_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkBoxedVersion___closed__0));
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v_newArgs_1059_);
lean_ctor_set(v___x_1062_, 1, v_casters_1061_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(v___x_1058_, v_args_1049_, v_typeFromIdx_1050_, v___x_1060_, v___x_1062_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_);
v___y_1063_ = _res.v0;
v___y_1064_ = _res.v1;
}
if (v___y_1064_ == 0)
{
lean_object* v_fst_1065_; lean_object* v_snd_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1074_; 
v_fst_1065_ = lean_ctor_get(v___y_1063_, 0);
v_snd_1066_ = lean_ctor_get(v___y_1063_, 1);
v_isSharedCheck_1074_ = !lean_is_exclusive(v___y_1063_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1068_ = v___y_1063_;
v_isShared_1069_ = v_isSharedCheck_1074_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_snd_1066_);
lean_inc(v_fst_1065_);
lean_dec(v___y_1063_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1074_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1071_; 
if (v_isShared_1069_ == 0)
{
v___x_1071_ = v___x_1068_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_fst_1065_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v_snd_1066_);
v___x_1071_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
uint8_t v_tag_1072_; 
v_tag_1072_ = 0;
struct lean_results_1 _res = {v___x_1071_, v_tag_1072_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1063_, v___y_1064_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux___boxed(lean_object* v_args_1075_, lean_object* v_typeFromIdx_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v_res_1084_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1075_, v_typeFromIdx_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_);
v_res_1084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1084_, 0, _res.v0);
}
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
lean_dec(v_a_1078_);
lean_dec_ref(v_a_1077_);
lean_dec_ref(v_args_1075_);
return v_res_1084_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0(lean_object* v_upperBound_1085_, lean_object* v_args_1086_, lean_object* v_typeFromIdx_1087_, lean_object* v_inst_1088_, lean_object* v_R_1089_, lean_object* v_a_1090_, lean_object* v_b_1091_, lean_object* v_c_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___redArg(v_upperBound_1085_, v_args_1086_, v_typeFromIdx_1087_, v_a_1090_, v_b_1091_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0___boxed(lean_object* v_upperBound_1102_, lean_object* v_args_1103_, lean_object* v_typeFromIdx_1104_, lean_object* v_inst_1105_, lean_object* v_R_1106_, lean_object* v_a_1107_, lean_object* v_b_1108_, lean_object* v_c_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux_spec__0(v_upperBound_1102_, v_args_1103_, v_typeFromIdx_1104_, v_inst_1105_, v_R_1106_, v_a_1107_, v_b_1108_, v_c_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec_ref(v_args_1103_);
lean_dec(v_upperBound_1102_);
return v_res_1117_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0(lean_object* v_ps_1119_, lean_object* v_i_1120_){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v_type_1123_; 
v___x_1121_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0);
v___x_1122_ = lean_array_get_borrowed(v___x_1121_, v_ps_1119_, v_i_1120_);
v_type_1123_ = lean_ctor_get(v___x_1122_, 2);
lean_inc_ref(v_type_1123_);
return v_type_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___boxed(lean_object* v_ps_1124_, lean_object* v_i_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0(v_ps_1124_, v_i_1125_);
lean_dec(v_i_1125_);
lean_dec_ref(v_ps_1124_);
return v_res_1126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded(lean_object* v_args_1127_, lean_object* v_ps_1128_, lean_object* v_k_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_){
_start:
{
lean_object* v___f_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v___f_1137_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1137_, 0, v_ps_1128_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1127_, v___f_1137_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
lean_object* v_fst_1140_; lean_object* v_snd_1141_; lean_object* v___x_1142_; 
v_fst_1140_ = lean_ctor_get(v___y_1138_, 0);
lean_inc(v_fst_1140_);
v_snd_1141_ = lean_ctor_get(v___y_1138_, 1);
lean_inc(v_snd_1141_);
lean_dec(v___y_1138_);
lean_inc(v_a_1135_);
lean_inc_ref(v_a_1134_);
lean_inc(v_a_1133_);
lean_inc_ref(v_a_1132_);
lean_inc(v_a_1131_);
lean_inc_ref(v_a_1130_);
v___x_1142_ = lean_apply_8(v_k_1129_, v_fst_1140_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, lean_box(0));
if (lean_ptr_tag(v___x_1142_) == 0)
{
lean_object* v_a_1143_; lean_object* v___x_1144_; uint8_t v_tag_1145_; 
v_a_1143_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_a_1143_);
lean_dec_ref_known(v___x_1142_, 1);
v___x_1144_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1141_, v_a_1143_);
lean_dec(v_snd_1141_);
v_tag_1145_ = 0;
struct lean_results_1 _res = {v___x_1144_, v_tag_1145_};
return _res;
}
else
{
lean_dec(v_snd_1141_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1142_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1142_);
lean_dec_ref(v___x_1142_);
return _res;
}
}
else
{
uint8_t v_tag_1146_; 
lean_dec_ref(v_k_1129_);
v_tag_1146_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___boxed(lean_object* v_args_1147_, lean_object* v_ps_1148_, lean_object* v_k_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded(v_args_1147_, v_ps_1148_, v_k_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec(v_a_1155_);
lean_dec_ref(v_a_1154_);
lean_dec(v_a_1153_);
lean_dec_ref(v_a_1152_);
lean_dec(v_a_1151_);
lean_dec_ref(v_a_1150_);
lean_dec_ref(v_args_1147_);
return v_res_1157_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1161_ = lean_box(0);
v___x_1162_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__1));
v___x_1163_ = l_Lean_Expr_const___override(v___x_1162_, v___x_1161_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0(lean_object* v_x_1164_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___boxed(lean_object* v_x_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0(v_x_1166_);
lean_dec(v_x_1166_);
return v_res_1167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded(lean_object* v_args_1169_, lean_object* v_k_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_){
_start:
{
lean_object* v___f_1178_; lean_object* v___y_1179_; uint8_t v___y_1180_; 
v___f_1178_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1169_, v___f_1178_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_);
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
if (v___y_1180_ == 0)
{
lean_object* v_fst_1181_; lean_object* v_snd_1182_; lean_object* v___x_1183_; 
v_fst_1181_ = lean_ctor_get(v___y_1179_, 0);
lean_inc(v_fst_1181_);
v_snd_1182_ = lean_ctor_get(v___y_1179_, 1);
lean_inc(v_snd_1182_);
lean_dec(v___y_1179_);
lean_inc(v_a_1176_);
lean_inc_ref(v_a_1175_);
lean_inc(v_a_1174_);
lean_inc_ref(v_a_1173_);
lean_inc(v_a_1172_);
lean_inc_ref(v_a_1171_);
v___x_1183_ = lean_apply_8(v_k_1170_, v_fst_1181_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, lean_box(0));
if (lean_ptr_tag(v___x_1183_) == 0)
{
lean_object* v_a_1184_; lean_object* v___x_1185_; uint8_t v_tag_1186_; 
v_a_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc(v_a_1184_);
lean_dec_ref_known(v___x_1183_, 1);
v___x_1185_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1182_, v_a_1184_);
lean_dec(v_snd_1182_);
v_tag_1186_ = 0;
struct lean_results_1 _res = {v___x_1185_, v_tag_1186_};
return _res;
}
else
{
lean_dec(v_snd_1182_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1183_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1183_);
lean_dec_ref(v___x_1183_);
return _res;
}
}
else
{
uint8_t v_tag_1187_; 
lean_dec_ref(v_k_1170_);
v_tag_1187_ = 1;
struct lean_results_1 _res = {v___y_1179_, v_tag_1187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___boxed(lean_object* v_args_1188_, lean_object* v_k_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v_res_1197_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded(v_args_1188_, v_k_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v_res_1197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1197_, 0, _res.v0);
}
lean_dec(v_a_1195_);
lean_dec_ref(v_a_1194_);
lean_dec(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec_ref(v_args_1188_);
return v_res_1197_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(lean_object* v_msg_1199_){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0);
v___x_1201_ = lean_panic_fn_borrowed(v___x_1200_, v_msg_1199_);
return v___x_1201_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3(void){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1205_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1206_ = lean_unsigned_to_nat(9u);
v___x_1207_ = lean_unsigned_to_nat(649u);
v___x_1208_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__1));
v___x_1209_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__0));
v___x_1210_ = l_mkPanicMessageWithDecl(v___x_1209_, v___x_1208_, v___x_1207_, v___x_1206_, v___x_1205_);
return v___x_1210_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(lean_object* v_code_1211_, lean_object* v_decl_1212_, lean_object* v_k_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v_type_1219_; lean_object* v_value_1220_; uint8_t v___x_1221_; 
v_type_1219_ = lean_ctor_get(v_decl_1212_, 2);
v_value_1220_ = lean_ctor_get(v_decl_1212_, 3);
v___x_1221_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_type_1219_);
if (v___x_1221_ == 0)
{
if (lean_ptr_tag(v_code_1211_) == 0)
{
lean_object* v_decl_1222_; lean_object* v_k_1223_; size_t v___x_1224_; size_t v___x_1225_; uint8_t v___x_1226_; 
v_decl_1222_ = lean_ctor_get(v_code_1211_, 0);
v_k_1223_ = lean_ctor_get(v_code_1211_, 1);
v___x_1224_ = lean_ptr_addr(v_k_1223_);
v___x_1225_ = lean_ptr_addr(v_k_1213_);
v___x_1226_ = lean_usize_dec_eq(v___x_1224_, v___x_1225_);
if (v___x_1226_ == 0)
{
lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1234_; 
v_isSharedCheck_1234_ = !lean_is_exclusive(v_code_1211_);
if (v_isSharedCheck_1234_ == 0)
{
lean_object* v_unused_1235_; lean_object* v_unused_1236_; 
v_unused_1235_ = lean_ctor_get(v_code_1211_, 1);
lean_dec(v_unused_1235_);
v_unused_1236_ = lean_ctor_get(v_code_1211_, 0);
lean_dec(v_unused_1236_);
v___x_1228_ = v_code_1211_;
v_isShared_1229_ = v_isSharedCheck_1234_;
goto v_resetjp_1227_;
}
else
{
lean_dec(v_code_1211_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1234_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1231_; 
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 1, v_k_1213_);
lean_ctor_set(v___x_1228_, 0, v_decl_1212_);
v___x_1231_ = v___x_1228_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_decl_1212_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_k_1213_);
v___x_1231_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
uint8_t v_tag_1232_; 
v_tag_1232_ = 0;
struct lean_results_1 _res = {v___x_1231_, v_tag_1232_};
return _res;
}
}
}
else
{
size_t v___x_1237_; size_t v___x_1238_; uint8_t v___x_1239_; 
v___x_1237_ = lean_ptr_addr(v_decl_1222_);
v___x_1238_ = lean_ptr_addr(v_decl_1212_);
v___x_1239_ = lean_usize_dec_eq(v___x_1237_, v___x_1238_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1247_; 
v_isSharedCheck_1247_ = !lean_is_exclusive(v_code_1211_);
if (v_isSharedCheck_1247_ == 0)
{
lean_object* v_unused_1248_; lean_object* v_unused_1249_; 
v_unused_1248_ = lean_ctor_get(v_code_1211_, 1);
lean_dec(v_unused_1248_);
v_unused_1249_ = lean_ctor_get(v_code_1211_, 0);
lean_dec(v_unused_1249_);
v___x_1241_ = v_code_1211_;
v_isShared_1242_ = v_isSharedCheck_1247_;
goto v_resetjp_1240_;
}
else
{
lean_dec(v_code_1211_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1247_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1244_; 
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 1, v_k_1213_);
lean_ctor_set(v___x_1241_, 0, v_decl_1212_);
v___x_1244_ = v___x_1241_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_decl_1212_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_k_1213_);
v___x_1244_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
uint8_t v_tag_1245_; 
v_tag_1245_ = 0;
struct lean_results_1 _res = {v___x_1244_, v_tag_1245_};
return _res;
}
}
}
else
{
uint8_t v_tag_1250_; 
lean_dec_ref(v_k_1213_);
lean_dec_ref(v_decl_1212_);
v_tag_1250_ = 0;
struct lean_results_1 _res = {v_code_1211_, v_tag_1250_};
return _res;
}
}
}
else
{
lean_object* v___x_1251_; lean_object* v___x_1252_; uint8_t v_tag_1253_; 
lean_dec_ref(v_k_1213_);
lean_dec_ref(v_decl_1212_);
lean_dec_ref(v_code_1211_);
v___x_1251_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1252_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1251_);
v_tag_1253_ = 0;
struct lean_results_1 _res = {v___x_1252_, v_tag_1253_};
return _res;
}
}
else
{
uint8_t v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; 
lean_dec_ref(v_code_1211_);
v___x_1254_ = 1;
v___x_1255_ = lean_box(0);
v___x_1256_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2);
lean_inc(v_value_1220_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1254_, v___x_1255_, v___x_1256_, v_value_1220_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v_fvarId_1259_; lean_object* v___x_1260_; lean_object* v___y_1261_; uint8_t v___y_1262_; 
v_fvarId_1259_ = lean_ctor_get(v___y_1257_, 0);
lean_inc(v_fvarId_1259_);
v___x_1260_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v___x_1260_, 0, v_fvarId_1259_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1254_, v_decl_1212_, v___x_1260_, v_a_1215_);
v___y_1261_ = _res.v0;
v___y_1262_ = _res.v1;
}
if (v___y_1262_ == 0)
{
lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v_tag_1265_; 
v___x_1263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1263_, 0, v___y_1261_);
lean_ctor_set(v___x_1263_, 1, v_k_1213_);
v___x_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___y_1257_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___x_1264_, v_tag_1265_};
return _res;
}
else
{
uint8_t v_tag_1266_; 
lean_dec(v___y_1257_);
lean_dec_ref(v_k_1213_);
v_tag_1266_ = 1;
struct lean_results_1 _res = {v___y_1261_, v_tag_1266_};
return _res;
}
}
else
{
uint8_t v_tag_1267_; 
lean_dec_ref(v_k_1213_);
lean_dec_ref(v_decl_1212_);
v_tag_1267_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1267_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___boxed(lean_object* v_code_1268_, lean_object* v_decl_1269_, lean_object* v_k_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(v_code_1268_, v_decl_1269_, v_k_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded(lean_object* v_code_1277_, lean_object* v_decl_1278_, lean_object* v_k_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(v_code_1277_, v_decl_1278_, v_k_1279_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___boxed(lean_object* v_code_1289_, lean_object* v_decl_1290_, lean_object* v_k_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_){
_start:
{
lean_object* v_res_1299_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded(v_code_1289_, v_decl_1290_, v_k_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_);
v_res_1299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1299_, 0, _res.v0);
}
lean_dec(v_a_1297_);
lean_dec_ref(v_a_1296_);
lean_dec(v_a_1295_);
lean_dec_ref(v_a_1294_);
lean_dec(v_a_1293_);
lean_dec_ref(v_a_1292_);
return v_res_1299_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(lean_object* v_code_1300_, lean_object* v_decl_1301_, lean_object* v_expType_1302_, lean_object* v_k_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v_type_1311_; lean_object* v_value_1312_; uint8_t v___x_1313_; 
v_type_1311_ = lean_ctor_get(v_decl_1301_, 2);
v_value_1312_ = lean_ctor_get(v_decl_1301_, 3);
v___x_1313_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v_type_1311_, v_expType_1302_);
if (v___x_1313_ == 0)
{
lean_object* v_boxedTy_1314_; uint8_t v___x_1315_; lean_object* v___x_1316_; lean_object* v___y_1317_; uint8_t v___y_1318_; 
lean_dec_ref(v_code_1300_);
v_boxedTy_1314_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_type_1311_);
v___x_1315_ = 1;
v___x_1316_ = lean_box(0);
lean_inc(v_value_1312_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1315_, v___x_1316_, v_boxedTy_1314_, v_value_1312_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
if (v___y_1318_ == 0)
{
lean_object* v_fvarId_1319_; lean_object* v_type_1320_; lean_object* v___y_1321_; uint8_t v___y_1322_; 
v_fvarId_1319_ = lean_ctor_get(v___y_1317_, 0);
v_type_1320_ = lean_ctor_get(v___y_1317_, 2);
lean_inc_ref(v_type_1311_);
lean_inc_ref(v_type_1320_);
lean_inc(v_fvarId_1319_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_1319_, v_type_1320_, v_type_1311_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
v___y_1321_ = _res.v0;
v___y_1322_ = _res.v1;
}
if (v___y_1322_ == 0)
{
lean_object* v___y_1323_; uint8_t v___y_1324_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1315_, v_decl_1301_, v___y_1321_, v_a_1307_);
v___y_1323_ = _res.v0;
v___y_1324_ = _res.v1;
}
if (v___y_1324_ == 0)
{
lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v_tag_1327_; 
v___x_1325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___y_1323_);
lean_ctor_set(v___x_1325_, 1, v_k_1303_);
v___x_1326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1326_, 0, v___y_1317_);
lean_ctor_set(v___x_1326_, 1, v___x_1325_);
v_tag_1327_ = 0;
struct lean_results_1 _res = {v___x_1326_, v_tag_1327_};
return _res;
}
else
{
uint8_t v_tag_1328_; 
lean_dec(v___y_1317_);
lean_dec_ref(v_k_1303_);
v_tag_1328_ = 1;
struct lean_results_1 _res = {v___y_1323_, v_tag_1328_};
return _res;
}
}
else
{
uint8_t v_tag_1329_; 
lean_dec(v___y_1317_);
lean_dec_ref(v_k_1303_);
lean_dec_ref(v_decl_1301_);
v_tag_1329_ = 1;
struct lean_results_1 _res = {v___y_1321_, v_tag_1329_};
return _res;
}
}
else
{
uint8_t v_tag_1330_; 
lean_dec_ref(v_k_1303_);
lean_dec_ref(v_decl_1301_);
v_tag_1330_ = 1;
struct lean_results_1 _res = {v___y_1317_, v_tag_1330_};
return _res;
}
}
else
{
if (lean_ptr_tag(v_code_1300_) == 0)
{
lean_object* v_decl_1331_; lean_object* v_k_1332_; size_t v___x_1333_; size_t v___x_1334_; uint8_t v___x_1335_; 
v_decl_1331_ = lean_ctor_get(v_code_1300_, 0);
v_k_1332_ = lean_ctor_get(v_code_1300_, 1);
v___x_1333_ = lean_ptr_addr(v_k_1332_);
v___x_1334_ = lean_ptr_addr(v_k_1303_);
v___x_1335_ = lean_usize_dec_eq(v___x_1333_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1343_; 
v_isSharedCheck_1343_ = !lean_is_exclusive(v_code_1300_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; lean_object* v_unused_1345_; 
v_unused_1344_ = lean_ctor_get(v_code_1300_, 1);
lean_dec(v_unused_1344_);
v_unused_1345_ = lean_ctor_get(v_code_1300_, 0);
lean_dec(v_unused_1345_);
v___x_1337_ = v_code_1300_;
v_isShared_1338_ = v_isSharedCheck_1343_;
goto v_resetjp_1336_;
}
else
{
lean_dec(v_code_1300_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1343_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1340_; 
if (v_isShared_1338_ == 0)
{
lean_ctor_set(v___x_1337_, 1, v_k_1303_);
lean_ctor_set(v___x_1337_, 0, v_decl_1301_);
v___x_1340_ = v___x_1337_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_decl_1301_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_k_1303_);
v___x_1340_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
uint8_t v_tag_1341_; 
v_tag_1341_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1341_};
return _res;
}
}
}
else
{
size_t v___x_1346_; size_t v___x_1347_; uint8_t v___x_1348_; 
v___x_1346_ = lean_ptr_addr(v_decl_1331_);
v___x_1347_ = lean_ptr_addr(v_decl_1301_);
v___x_1348_ = lean_usize_dec_eq(v___x_1346_, v___x_1347_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1356_; 
v_isSharedCheck_1356_ = !lean_is_exclusive(v_code_1300_);
if (v_isSharedCheck_1356_ == 0)
{
lean_object* v_unused_1357_; lean_object* v_unused_1358_; 
v_unused_1357_ = lean_ctor_get(v_code_1300_, 1);
lean_dec(v_unused_1357_);
v_unused_1358_ = lean_ctor_get(v_code_1300_, 0);
lean_dec(v_unused_1358_);
v___x_1350_ = v_code_1300_;
v_isShared_1351_ = v_isSharedCheck_1356_;
goto v_resetjp_1349_;
}
else
{
lean_dec(v_code_1300_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1356_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 1, v_k_1303_);
lean_ctor_set(v___x_1350_, 0, v_decl_1301_);
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_decl_1301_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_k_1303_);
v___x_1353_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
uint8_t v_tag_1354_; 
v_tag_1354_ = 0;
struct lean_results_1 _res = {v___x_1353_, v_tag_1354_};
return _res;
}
}
}
else
{
uint8_t v_tag_1359_; 
lean_dec_ref(v_k_1303_);
lean_dec_ref(v_decl_1301_);
v_tag_1359_ = 0;
struct lean_results_1 _res = {v_code_1300_, v_tag_1359_};
return _res;
}
}
}
else
{
lean_object* v___x_1360_; lean_object* v___x_1361_; uint8_t v_tag_1362_; 
lean_dec_ref(v_k_1303_);
lean_dec_ref(v_decl_1301_);
lean_dec_ref(v_code_1300_);
v___x_1360_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1361_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1360_);
v_tag_1362_ = 0;
struct lean_results_1 _res = {v___x_1361_, v_tag_1362_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded___boxed(lean_object* v_code_1363_, lean_object* v_decl_1364_, lean_object* v_expType_1365_, lean_object* v_k_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(v_code_1363_, v_decl_1364_, v_expType_1365_, v_k_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v_a_1372_);
lean_dec_ref(v_a_1371_);
lean_dec(v_a_1370_);
lean_dec_ref(v_a_1369_);
lean_dec(v_a_1368_);
lean_dec_ref(v_a_1367_);
lean_dec_ref(v_expType_1365_);
return v_res_1374_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1375_; 
v___x_1375_ = l_instMonadEIO___redArg();
return v___x_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(lean_object* v_msg_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v_toApplicative_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1453_; 
v___x_1388_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0);
v___x_1389_ = l_StateRefT_x27_instMonad___redArg(v___x_1388_);
v_toApplicative_1390_ = lean_ctor_get(v___x_1389_, 0);
v_isSharedCheck_1453_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1453_ == 0)
{
lean_object* v_unused_1454_; 
v_unused_1454_ = lean_ctor_get(v___x_1389_, 1);
lean_dec(v_unused_1454_);
v___x_1392_ = v___x_1389_;
v_isShared_1393_ = v_isSharedCheck_1453_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_toApplicative_1390_);
lean_dec(v___x_1389_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1453_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v_toFunctor_1394_; lean_object* v_toSeq_1395_; lean_object* v_toSeqLeft_1396_; lean_object* v_toSeqRight_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1451_; 
v_toFunctor_1394_ = lean_ctor_get(v_toApplicative_1390_, 0);
v_toSeq_1395_ = lean_ctor_get(v_toApplicative_1390_, 2);
v_toSeqLeft_1396_ = lean_ctor_get(v_toApplicative_1390_, 3);
v_toSeqRight_1397_ = lean_ctor_get(v_toApplicative_1390_, 4);
v_isSharedCheck_1451_ = !lean_is_exclusive(v_toApplicative_1390_);
if (v_isSharedCheck_1451_ == 0)
{
lean_object* v_unused_1452_; 
v_unused_1452_ = lean_ctor_get(v_toApplicative_1390_, 1);
lean_dec(v_unused_1452_);
v___x_1399_ = v_toApplicative_1390_;
v_isShared_1400_ = v_isSharedCheck_1451_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_toSeqRight_1397_);
lean_inc(v_toSeqLeft_1396_);
lean_inc(v_toSeq_1395_);
lean_inc(v_toFunctor_1394_);
lean_dec(v_toApplicative_1390_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1451_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___f_1401_; lean_object* v___f_1402_; lean_object* v___f_1403_; lean_object* v___f_1404_; lean_object* v___x_1405_; lean_object* v___f_1406_; lean_object* v___f_1407_; lean_object* v___f_1408_; lean_object* v___x_1410_; 
v___f_1401_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1));
v___f_1402_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1394_);
v___f_1403_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1403_, 0, v_toFunctor_1394_);
v___f_1404_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1404_, 0, v_toFunctor_1394_);
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___f_1403_);
lean_ctor_set(v___x_1405_, 1, v___f_1404_);
v___f_1406_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1406_, 0, v_toSeqRight_1397_);
v___f_1407_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1407_, 0, v_toSeqLeft_1396_);
v___f_1408_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1408_, 0, v_toSeq_1395_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v___f_1406_);
lean_ctor_set(v___x_1399_, 3, v___f_1407_);
lean_ctor_set(v___x_1399_, 2, v___f_1408_);
lean_ctor_set(v___x_1399_, 1, v___f_1401_);
lean_ctor_set(v___x_1399_, 0, v___x_1405_);
v___x_1410_ = v___x_1399_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1450_, 1, v___f_1401_);
lean_ctor_set(v_reuseFailAlloc_1450_, 2, v___f_1408_);
lean_ctor_set(v_reuseFailAlloc_1450_, 3, v___f_1407_);
lean_ctor_set(v_reuseFailAlloc_1450_, 4, v___f_1406_);
v___x_1410_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 1, v___f_1402_);
lean_ctor_set(v___x_1392_, 0, v___x_1410_);
v___x_1412_ = v___x_1392_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v___f_1402_);
v___x_1412_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; lean_object* v_toApplicative_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1447_; 
v___x_1413_ = l_StateRefT_x27_instMonad___redArg(v___x_1412_);
v_toApplicative_1414_ = lean_ctor_get(v___x_1413_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1413_);
if (v_isSharedCheck_1447_ == 0)
{
lean_object* v_unused_1448_; 
v_unused_1448_ = lean_ctor_get(v___x_1413_, 1);
lean_dec(v_unused_1448_);
v___x_1416_ = v___x_1413_;
v_isShared_1417_ = v_isSharedCheck_1447_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_toApplicative_1414_);
lean_dec(v___x_1413_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1447_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v_toFunctor_1418_; lean_object* v_toSeq_1419_; lean_object* v_toSeqLeft_1420_; lean_object* v_toSeqRight_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1445_; 
v_toFunctor_1418_ = lean_ctor_get(v_toApplicative_1414_, 0);
v_toSeq_1419_ = lean_ctor_get(v_toApplicative_1414_, 2);
v_toSeqLeft_1420_ = lean_ctor_get(v_toApplicative_1414_, 3);
v_toSeqRight_1421_ = lean_ctor_get(v_toApplicative_1414_, 4);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_toApplicative_1414_);
if (v_isSharedCheck_1445_ == 0)
{
lean_object* v_unused_1446_; 
v_unused_1446_ = lean_ctor_get(v_toApplicative_1414_, 1);
lean_dec(v_unused_1446_);
v___x_1423_ = v_toApplicative_1414_;
v_isShared_1424_ = v_isSharedCheck_1445_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_toSeqRight_1421_);
lean_inc(v_toSeqLeft_1420_);
lean_inc(v_toSeq_1419_);
lean_inc(v_toFunctor_1418_);
lean_dec(v_toApplicative_1414_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1445_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___f_1425_; lean_object* v___f_1426_; lean_object* v___f_1427_; lean_object* v___f_1428_; lean_object* v___x_1429_; lean_object* v___f_1430_; lean_object* v___f_1431_; lean_object* v___f_1432_; lean_object* v___x_1434_; 
v___f_1425_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3));
v___f_1426_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1418_);
v___f_1427_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1427_, 0, v_toFunctor_1418_);
v___f_1428_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1428_, 0, v_toFunctor_1418_);
v___x_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___f_1427_);
lean_ctor_set(v___x_1429_, 1, v___f_1428_);
v___f_1430_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1430_, 0, v_toSeqRight_1421_);
v___f_1431_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1431_, 0, v_toSeqLeft_1420_);
v___f_1432_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1432_, 0, v_toSeq_1419_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 4, v___f_1430_);
lean_ctor_set(v___x_1423_, 3, v___f_1431_);
lean_ctor_set(v___x_1423_, 2, v___f_1432_);
lean_ctor_set(v___x_1423_, 1, v___f_1425_);
lean_ctor_set(v___x_1423_, 0, v___x_1429_);
v___x_1434_ = v___x_1423_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v___f_1425_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v___f_1432_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v___f_1431_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v___f_1430_);
v___x_1434_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1436_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 1, v___f_1426_);
lean_ctor_set(v___x_1416_, 0, v___x_1434_);
v___x_1436_ = v___x_1416_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1434_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v___f_1426_);
v___x_1436_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___f_1440_; lean_object* v___x_1667__overap_1441_; lean_object* v___x_1442_; 
v___x_1437_ = l_StateRefT_x27_instMonad___redArg(v___x_1436_);
v___x_1438_ = l_Lean_instInhabitedExpr;
v___x_1439_ = l_instInhabitedOfMonad___redArg(v___x_1437_, v___x_1438_);
v___f_1440_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1440_, 0, v___x_1439_);
v___x_1667__overap_1441_ = lean_panic_fn_borrowed(v___f_1440_, v_msg_1380_);
lean_dec_ref(v___f_1440_);
lean_inc(v___y_1386_);
lean_inc_ref(v___y_1385_);
lean_inc(v___y_1384_);
lean_inc_ref(v___y_1383_);
lean_inc(v___y_1382_);
lean_inc_ref(v___y_1381_);
v___x_1442_ = lean_apply_7(v___x_1667__overap_1441_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1442_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1442_);
lean_dec_ref(v___x_1442_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___boxed(lean_object* v_msg_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v_res_1463_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v_msg_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
v_res_1463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1463_, 0, _res.v0);
}
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec(v___y_1457_);
lean_dec_ref(v___y_1456_);
return v_res_1463_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2(void){
_start:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1466_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1467_ = lean_unsigned_to_nat(44u);
v___x_1468_ = lean_unsigned_to_nat(337u);
v___x_1469_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1));
v___x_1470_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1471_ = l_mkPanicMessageWithDecl(v___x_1470_, v___x_1469_, v___x_1468_, v___x_1467_, v___x_1466_);
return v___x_1471_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5(void){
_start:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1475_ = lean_box(0);
v___x_1476_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__4));
v___x_1477_ = l_Lean_Expr_const___override(v___x_1476_, v___x_1475_);
return v___x_1477_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1481_ = lean_box(0);
v___x_1482_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__7));
v___x_1483_ = l_Lean_Expr_const___override(v___x_1482_, v___x_1481_);
return v___x_1483_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11(void){
_start:
{
lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1487_ = lean_box(0);
v___x_1488_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__10));
v___x_1489_ = l_Lean_Expr_const___override(v___x_1488_, v___x_1487_);
return v___x_1489_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12(void){
_start:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1490_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1491_ = lean_unsigned_to_nat(45u);
v___x_1492_ = lean_unsigned_to_nat(322u);
v___x_1493_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__1));
v___x_1494_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1495_ = l_mkPanicMessageWithDecl(v___x_1494_, v___x_1493_, v___x_1492_, v___x_1491_, v___x_1490_);
return v___x_1495_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(lean_object* v_currentType_1496_, lean_object* v_value_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_){
_start:
{
lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; 
switch(lean_obj_tag(v_value_1497_))
{
case 0:
{
lean_object* v_value_1515_; 
v_value_1515_ = lean_ctor_get(v_value_1497_, 0);
lean_inc_ref(v_value_1515_);
lean_dec_ref_known(v_value_1497_, 1);
switch(lean_ptr_tag(v_value_1515_))
{
case 0:
{
lean_object* v_val_1516_; uint8_t v___x_1517_; 
v_val_1516_ = lean_ctor_get(v_value_1515_, 0);
lean_inc(v_val_1516_);
lean_dec_ref_known(v_value_1515_, 1);
v___x_1517_ = l_Lean_Compiler_LCNF_Nat_isPossibleRef(v_val_1516_);
lean_dec(v_val_1516_);
if (v___x_1517_ == 0)
{
lean_object* v___x_1518_; uint8_t v_tag_1519_; 
lean_dec_ref(v_currentType_1496_);
v___x_1518_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v___x_1518_, v_tag_1519_};
return _res;
}
else
{
uint8_t v_tag_1520_; 
v_tag_1520_ = 0;
struct lean_results_1 _res = {v_currentType_1496_, v_tag_1520_};
return _res;
}
}
case 1:
{
lean_object* v___x_1521_; uint8_t v_tag_1522_; 
lean_dec_ref_known(v_value_1515_, 1);
lean_dec_ref(v_currentType_1496_);
v___x_1521_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8);
v_tag_1522_ = 0;
struct lean_results_1 _res = {v___x_1521_, v_tag_1522_};
return _res;
}
case 7:
{
lean_object* v___x_1523_; uint8_t v_tag_1524_; 
lean_dec_ref_known(v_value_1515_, 1);
lean_dec_ref(v_currentType_1496_);
v___x_1523_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8);
v_tag_1524_ = 0;
struct lean_results_1 _res = {v___x_1523_, v_tag_1524_};
return _res;
}
default: 
{
uint8_t v_tag_1525_; 
lean_dec_ref(v_value_1515_);
v_tag_1525_ = 0;
struct lean_results_1 _res = {v_currentType_1496_, v_tag_1525_};
return _res;
}
}
}
case 1:
{
lean_object* v___x_1526_; uint8_t v_tag_1527_; 
lean_dec_ref(v_currentType_1496_);
v___x_1526_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__5);
v_tag_1527_ = 0;
struct lean_results_1 _res = {v___x_1526_, v_tag_1527_};
return _res;
}
case 5:
{
lean_object* v_i_1528_; lean_object* v___x_1529_; uint8_t v_tag_1530_; 
lean_dec_ref(v_currentType_1496_);
v_i_1528_ = lean_ctor_get(v_value_1497_, 0);
lean_inc_ref(v_i_1528_);
lean_dec_ref_known(v_value_1497_, 2);
v___x_1529_ = l_Lean_Compiler_LCNF_CtorInfo_type(v_i_1528_);
lean_dec_ref(v_i_1528_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v___x_1529_, v_tag_1530_};
return _res;
}
case 7:
{
lean_object* v___x_1531_; uint8_t v_tag_1532_; 
lean_dec_ref_known(v_value_1497_, 2);
lean_dec_ref(v_currentType_1496_);
v___x_1531_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___x_1531_, v_tag_1532_};
return _res;
}
case 9:
{
lean_object* v_fn_1533_; lean_object* v___y_1534_; uint8_t v___y_1535_; 
lean_dec_ref(v_currentType_1496_);
v_fn_1533_ = lean_ctor_get(v_value_1497_, 0);
lean_inc(v_fn_1533_);
lean_dec_ref_known(v_value_1497_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1533_, v_a_1503_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
if (lean_obj_tag(v___y_1534_) == 1)
{
lean_object* v_val_1536_; lean_object* v_type_1537_; uint8_t v_tag_1538_; 
v_val_1536_ = lean_ctor_get(v___y_1534_, 0);
lean_inc(v_val_1536_);
lean_dec_ref_known(v___y_1534_, 1);
v_type_1537_ = lean_ctor_get(v_val_1536_, 2);
lean_inc_ref(v_type_1537_);
lean_dec(v_val_1536_);
v_tag_1538_ = 0;
struct lean_results_1 _res = {v_type_1537_, v_tag_1538_};
return _res;
}
else
{
lean_object* v___x_1539_; 
lean_dec(v___y_1534_);
v___x_1539_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__12);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v___x_1539_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
}
}
else
{
uint8_t v_tag_1542_; 
v_tag_1542_ = 1;
struct lean_results_1 _res = {v___y_1534_, v_tag_1542_};
return _res;
}
}
case 10:
{
lean_object* v___x_1543_; uint8_t v_tag_1544_; 
lean_dec_ref_known(v_value_1497_, 2);
lean_dec_ref(v_currentType_1496_);
v___x_1543_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__8);
v_tag_1544_ = 0;
struct lean_results_1 _res = {v___x_1543_, v_tag_1544_};
return _res;
}
case 13:
{
lean_object* v___x_1545_; 
lean_dec_ref_known(v_value_1497_, 2);
lean_dec_ref(v_currentType_1496_);
v___x_1545_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v___x_1545_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
}
case 14:
{
lean_dec_ref_known(v_value_1497_, 1);
lean_dec_ref(v_currentType_1496_);
v___y_1506_ = v_a_1498_;
v___y_1507_ = v_a_1499_;
v___y_1508_ = v_a_1500_;
v___y_1509_ = v_a_1501_;
v___y_1510_ = v_a_1502_;
v___y_1511_ = v_a_1503_;
goto v___jp_1505_;
}
case 15:
{
lean_dec_ref_known(v_value_1497_, 1);
lean_dec_ref(v_currentType_1496_);
v___y_1506_ = v_a_1498_;
v___y_1507_ = v_a_1499_;
v___y_1508_ = v_a_1500_;
v___y_1509_ = v_a_1501_;
v___y_1510_ = v_a_1502_;
v___y_1511_ = v_a_1503_;
goto v___jp_1505_;
}
default: 
{
uint8_t v_tag_1548_; 
lean_dec(v_value_1497_);
v_tag_1548_ = 0;
struct lean_results_1 _res = {v_currentType_1496_, v_tag_1548_};
return _res;
}
}
v___jp_1505_:
{
lean_object* v___x_1512_; 
v___x_1512_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0(v___x_1512_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___boxed(lean_object* v_currentType_1549_, lean_object* v_value_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_){
_start:
{
lean_object* v_res_1558_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(v_currentType_1549_, v_value_1550_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_);
v_res_1558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1558_, 0, _res.v0);
}
lean_dec(v_a_1556_);
lean_dec_ref(v_a_1555_);
lean_dec(v_a_1554_);
lean_dec_ref(v_a_1553_);
lean_dec(v_a_1552_);
lean_dec_ref(v_a_1551_);
return v_res_1558_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(lean_object* v_msg_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v_toApplicative_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1632_; 
v___x_1567_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__0);
v___x_1568_ = l_StateRefT_x27_instMonad___redArg(v___x_1567_);
v_toApplicative_1569_ = lean_ctor_get(v___x_1568_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___x_1568_);
if (v_isSharedCheck_1632_ == 0)
{
lean_object* v_unused_1633_; 
v_unused_1633_ = lean_ctor_get(v___x_1568_, 1);
lean_dec(v_unused_1633_);
v___x_1571_ = v___x_1568_;
v_isShared_1572_ = v_isSharedCheck_1632_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_toApplicative_1569_);
lean_dec(v___x_1568_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1632_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v_toFunctor_1573_; lean_object* v_toSeq_1574_; lean_object* v_toSeqLeft_1575_; lean_object* v_toSeqRight_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1630_; 
v_toFunctor_1573_ = lean_ctor_get(v_toApplicative_1569_, 0);
v_toSeq_1574_ = lean_ctor_get(v_toApplicative_1569_, 2);
v_toSeqLeft_1575_ = lean_ctor_get(v_toApplicative_1569_, 3);
v_toSeqRight_1576_ = lean_ctor_get(v_toApplicative_1569_, 4);
v_isSharedCheck_1630_ = !lean_is_exclusive(v_toApplicative_1569_);
if (v_isSharedCheck_1630_ == 0)
{
lean_object* v_unused_1631_; 
v_unused_1631_ = lean_ctor_get(v_toApplicative_1569_, 1);
lean_dec(v_unused_1631_);
v___x_1578_ = v_toApplicative_1569_;
v_isShared_1579_ = v_isSharedCheck_1630_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_toSeqRight_1576_);
lean_inc(v_toSeqLeft_1575_);
lean_inc(v_toSeq_1574_);
lean_inc(v_toFunctor_1573_);
lean_dec(v_toApplicative_1569_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1630_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___f_1580_; lean_object* v___f_1581_; lean_object* v___f_1582_; lean_object* v___f_1583_; lean_object* v___x_1584_; lean_object* v___f_1585_; lean_object* v___f_1586_; lean_object* v___f_1587_; lean_object* v___x_1589_; 
v___f_1580_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__1));
v___f_1581_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1573_);
v___f_1582_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1582_, 0, v_toFunctor_1573_);
v___f_1583_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1583_, 0, v_toFunctor_1573_);
v___x_1584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1584_, 0, v___f_1582_);
lean_ctor_set(v___x_1584_, 1, v___f_1583_);
v___f_1585_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1585_, 0, v_toSeqRight_1576_);
v___f_1586_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1586_, 0, v_toSeqLeft_1575_);
v___f_1587_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1587_, 0, v_toSeq_1574_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 4, v___f_1585_);
lean_ctor_set(v___x_1578_, 3, v___f_1586_);
lean_ctor_set(v___x_1578_, 2, v___f_1587_);
lean_ctor_set(v___x_1578_, 1, v___f_1580_);
lean_ctor_set(v___x_1578_, 0, v___x_1584_);
v___x_1589_ = v___x_1578_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1584_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v___f_1580_);
lean_ctor_set(v_reuseFailAlloc_1629_, 2, v___f_1587_);
lean_ctor_set(v_reuseFailAlloc_1629_, 3, v___f_1586_);
lean_ctor_set(v_reuseFailAlloc_1629_, 4, v___f_1585_);
v___x_1589_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
lean_object* v___x_1591_; 
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 1, v___f_1581_);
lean_ctor_set(v___x_1571_, 0, v___x_1589_);
v___x_1591_ = v___x_1571_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1589_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v___f_1581_);
v___x_1591_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
lean_object* v___x_1592_; lean_object* v_toApplicative_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1626_; 
v___x_1592_ = l_StateRefT_x27_instMonad___redArg(v___x_1591_);
v_toApplicative_1593_ = lean_ctor_get(v___x_1592_, 0);
v_isSharedCheck_1626_ = !lean_is_exclusive(v___x_1592_);
if (v_isSharedCheck_1626_ == 0)
{
lean_object* v_unused_1627_; 
v_unused_1627_ = lean_ctor_get(v___x_1592_, 1);
lean_dec(v_unused_1627_);
v___x_1595_ = v___x_1592_;
v_isShared_1596_ = v_isSharedCheck_1626_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_toApplicative_1593_);
lean_dec(v___x_1592_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1626_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v_toFunctor_1597_; lean_object* v_toSeq_1598_; lean_object* v_toSeqLeft_1599_; lean_object* v_toSeqRight_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1624_; 
v_toFunctor_1597_ = lean_ctor_get(v_toApplicative_1593_, 0);
v_toSeq_1598_ = lean_ctor_get(v_toApplicative_1593_, 2);
v_toSeqLeft_1599_ = lean_ctor_get(v_toApplicative_1593_, 3);
v_toSeqRight_1600_ = lean_ctor_get(v_toApplicative_1593_, 4);
v_isSharedCheck_1624_ = !lean_is_exclusive(v_toApplicative_1593_);
if (v_isSharedCheck_1624_ == 0)
{
lean_object* v_unused_1625_; 
v_unused_1625_ = lean_ctor_get(v_toApplicative_1593_, 1);
lean_dec(v_unused_1625_);
v___x_1602_ = v_toApplicative_1593_;
v_isShared_1603_ = v_isSharedCheck_1624_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_toSeqRight_1600_);
lean_inc(v_toSeqLeft_1599_);
lean_inc(v_toSeq_1598_);
lean_inc(v_toFunctor_1597_);
lean_dec(v_toApplicative_1593_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1624_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___f_1604_; lean_object* v___f_1605_; lean_object* v___f_1606_; lean_object* v___f_1607_; lean_object* v___x_1608_; lean_object* v___f_1609_; lean_object* v___f_1610_; lean_object* v___f_1611_; lean_object* v___x_1613_; 
v___f_1604_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__3));
v___f_1605_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1597_);
v___f_1606_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1606_, 0, v_toFunctor_1597_);
v___f_1607_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1607_, 0, v_toFunctor_1597_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___f_1606_);
lean_ctor_set(v___x_1608_, 1, v___f_1607_);
v___f_1609_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1609_, 0, v_toSeqRight_1600_);
v___f_1610_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1610_, 0, v_toSeqLeft_1599_);
v___f_1611_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1611_, 0, v_toSeq_1598_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 4, v___f_1609_);
lean_ctor_set(v___x_1602_, 3, v___f_1610_);
lean_ctor_set(v___x_1602_, 2, v___f_1611_);
lean_ctor_set(v___x_1602_, 1, v___f_1604_);
lean_ctor_set(v___x_1602_, 0, v___x_1608_);
v___x_1613_ = v___x_1602_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1608_);
lean_ctor_set(v_reuseFailAlloc_1623_, 1, v___f_1604_);
lean_ctor_set(v_reuseFailAlloc_1623_, 2, v___f_1611_);
lean_ctor_set(v_reuseFailAlloc_1623_, 3, v___f_1610_);
lean_ctor_set(v_reuseFailAlloc_1623_, 4, v___f_1609_);
v___x_1613_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 1, v___f_1605_);
lean_ctor_set(v___x_1595_, 0, v___x_1613_);
v___x_1615_ = v___x_1595_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v___f_1605_);
v___x_1615_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___f_1619_; lean_object* v___x_22753__overap_1620_; lean_object* v___x_1621_; 
v___x_1616_ = l_StateRefT_x27_instMonad___redArg(v___x_1615_);
v___x_1617_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0___closed__0);
v___x_1618_ = l_instInhabitedOfMonad___redArg(v___x_1616_, v___x_1617_);
v___f_1619_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1619_, 0, v___x_1618_);
v___x_22753__overap_1620_ = lean_panic_fn_borrowed(v___f_1619_, v_msg_1559_);
lean_dec_ref(v___f_1619_);
lean_inc(v___y_1565_);
lean_inc_ref(v___y_1564_);
lean_inc(v___y_1563_);
lean_inc_ref(v___y_1562_);
lean_inc(v___y_1561_);
lean_inc_ref(v___y_1560_);
v___x_1621_ = lean_apply_7(v___x_22753__overap_1620_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1621_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1621_);
lean_dec_ref(v___x_1621_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0___boxed(lean_object* v_msg_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_){
_start:
{
lean_object* v_res_1642_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v_msg_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v_res_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1642_, 0, _res.v0);
}
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0(lean_object* v_x_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_boxArgsIfNeeded___lam__0___closed__2);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0___boxed(lean_object* v_x_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__0(v_x_1645_);
lean_dec(v_x_1645_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4(lean_object* v_params_1647_, lean_object* v_i_1648_){
_start:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v_type_1651_; 
v___x_1649_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0);
v___x_1650_ = lean_array_get_borrowed(v___x_1649_, v_params_1647_, v_i_1648_);
v_type_1651_ = lean_ctor_get(v___x_1650_, 2);
lean_inc_ref(v_type_1651_);
return v_type_1651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed(lean_object* v_params_1652_, lean_object* v_i_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4(v_params_1652_, v_i_1653_);
lean_dec(v_i_1653_);
lean_dec_ref(v_params_1652_);
return v_res_1654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(lean_object* v_fvarId_1655_, lean_object* v_code_1656_, lean_object* v_fvarId_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_){
_start:
{
uint8_t v___x_1665_; 
v___x_1665_ = l_Lean_instBEqFVarId_beq(v_fvarId_1655_, v_fvarId_1657_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; uint8_t v_tag_1667_; 
lean_dec_ref(v_code_1656_);
v___x_1666_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1666_, 0, v_fvarId_1657_);
v_tag_1667_ = 0;
struct lean_results_1 _res = {v___x_1666_, v_tag_1667_};
return _res;
}
else
{
uint8_t v_tag_1668_; 
lean_dec(v_fvarId_1657_);
v_tag_1668_ = 0;
struct lean_results_1 _res = {v_code_1656_, v_tag_1668_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2___boxed(lean_object* v_fvarId_1669_, lean_object* v_code_1670_, lean_object* v_fvarId_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(v_fvarId_1669_, v_code_1670_, v_fvarId_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec(v_fvarId_1669_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(lean_object* v_typeName_1680_, lean_object* v_a_1681_, lean_object* v_alts_1682_, lean_object* v_resultType_1683_, lean_object* v_discr_1684_, lean_object* v_code_1685_, lean_object* v_discr_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
lean_object* v_currDeclResultType_1694_; size_t v___x_1699_; size_t v___x_1700_; uint8_t v___x_1701_; 
v_currDeclResultType_1694_ = lean_ctor_get(v___y_1687_, 1);
v___x_1699_ = lean_ptr_addr(v_alts_1682_);
v___x_1700_ = lean_ptr_addr(v_a_1681_);
v___x_1701_ = lean_usize_dec_eq(v___x_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_dec_ref(v_code_1685_);
goto v___jp_1695_;
}
else
{
size_t v___x_1702_; size_t v___x_1703_; uint8_t v___x_1704_; 
v___x_1702_ = lean_ptr_addr(v_resultType_1683_);
v___x_1703_ = lean_ptr_addr(v_currDeclResultType_1694_);
v___x_1704_ = lean_usize_dec_eq(v___x_1702_, v___x_1703_);
if (v___x_1704_ == 0)
{
lean_dec_ref(v_code_1685_);
goto v___jp_1695_;
}
else
{
uint8_t v___x_1705_; 
v___x_1705_ = l_Lean_instBEqFVarId_beq(v_discr_1684_, v_discr_1686_);
if (v___x_1705_ == 0)
{
lean_dec_ref(v_code_1685_);
goto v___jp_1695_;
}
else
{
uint8_t v_tag_1706_; 
lean_dec(v_discr_1686_);
lean_dec_ref(v_a_1681_);
lean_dec(v_typeName_1680_);
v_tag_1706_ = 0;
struct lean_results_1 _res = {v_code_1685_, v_tag_1706_};
return _res;
}
}
}
v___jp_1695_:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v_tag_1698_; 
lean_inc_ref(v_currDeclResultType_1694_);
v___x_1696_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1696_, 0, v_typeName_1680_);
lean_ctor_set(v___x_1696_, 1, v_currDeclResultType_1694_);
lean_ctor_set(v___x_1696_, 2, v_discr_1686_);
lean_ctor_set(v___x_1696_, 3, v_a_1681_);
v___x_1697_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1697_, 0, v___x_1696_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1697_, v_tag_1698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1___boxed(lean_object* v_typeName_1707_, lean_object* v_a_1708_, lean_object* v_alts_1709_, lean_object* v_resultType_1710_, lean_object* v_discr_1711_, lean_object* v_code_1712_, lean_object* v_discr_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(v_typeName_1707_, v_a_1708_, v_alts_1709_, v_resultType_1710_, v_discr_1711_, v_code_1712_, v_discr_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
v_res_1721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1721_, 0, _res.v0);
}
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v_discr_1711_);
lean_dec_ref(v_resultType_1710_);
lean_dec_ref(v_alts_1709_);
return v_res_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(lean_object* v_alt_1722_, lean_object* v_f_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v___y_1732_; 
switch(lean_ptr_tag(v_alt_1722_))
{
case 0:
{
lean_object* v_code_1739_; 
v_code_1739_ = lean_ctor_get(v_alt_1722_, 2);
lean_inc_ref(v_code_1739_);
v___y_1732_ = v_code_1739_;
goto v___jp_1731_;
}
case 1:
{
lean_object* v_code_1740_; 
v_code_1740_ = lean_ctor_get(v_alt_1722_, 1);
lean_inc_ref(v_code_1740_);
v___y_1732_ = v_code_1740_;
goto v___jp_1731_;
}
case 2:
{
lean_object* v_code_1741_; 
v_code_1741_ = lean_ctor_get(v_alt_1722_, 0);
lean_inc_ref(v_code_1741_);
v___y_1732_ = v_code_1741_;
goto v___jp_1731_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1731_:
{
lean_object* v___x_1733_; 
lean_inc(v___y_1729_);
lean_inc_ref(v___y_1728_);
lean_inc(v___y_1727_);
lean_inc_ref(v___y_1726_);
lean_inc(v___y_1725_);
lean_inc_ref(v___y_1724_);
v___x_1733_ = lean_apply_8(v_f_1723_, v___y_1732_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, lean_box(0));
if (lean_ptr_tag(v___x_1733_) == 0)
{
lean_object* v_a_1734_; lean_object* v___x_1735_; uint8_t v_tag_1736_; 
v_a_1734_ = lean_ctor_get(v___x_1733_, 0);
lean_inc(v_a_1734_);
lean_dec_ref_known(v___x_1733_, 1);
v___x_1735_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1722_, v_a_1734_);
v_tag_1736_ = 0;
struct lean_results_1 _res = {v___x_1735_, v_tag_1736_};
return _res;
}
else
{
lean_object* v_a_1737_; uint8_t v_tag_1738_; 
lean_dec_ref(v_alt_1722_);
v_a_1737_ = lean_ctor_get(v___x_1733_, 0);
lean_inc(v_a_1737_);
lean_dec_ref_known(v___x_1733_, 1);
v_tag_1738_ = 1;
struct lean_results_1 _res = {v_a_1737_, v_tag_1738_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg___boxed(lean_object* v_alt_1742_, lean_object* v_f_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
lean_object* v_res_1751_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(v_alt_1742_, v_f_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v_res_1751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1751_, 0, _res.v0);
}
lean_dec(v___y_1749_);
lean_dec_ref(v___y_1748_);
lean_dec(v___y_1747_);
lean_dec_ref(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
return v_res_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(lean_object* v_fvarId_1752_, lean_object* v_i_1753_, lean_object* v_offset_1754_, lean_object* v_ty_1755_, lean_object* v_a_1756_, lean_object* v_y_1757_, lean_object* v_k_1758_, lean_object* v_code_1759_, lean_object* v_y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_){
_start:
{
size_t v___x_1768_; size_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1768_ = lean_ptr_addr(v_fvarId_1752_);
v___x_1769_ = lean_ptr_addr(v_fvarId_1752_);
v___x_1770_ = lean_usize_dec_eq(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; uint8_t v_tag_1772_; 
lean_dec_ref(v_code_1759_);
v___x_1771_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1771_, 0, v_fvarId_1752_);
lean_ctor_set(v___x_1771_, 1, v_i_1753_);
lean_ctor_set(v___x_1771_, 2, v_offset_1754_);
lean_ctor_set(v___x_1771_, 3, v_y_1760_);
lean_ctor_set(v___x_1771_, 4, v_ty_1755_);
lean_ctor_set(v___x_1771_, 5, v_a_1756_);
v_tag_1772_ = 0;
struct lean_results_1 _res = {v___x_1771_, v_tag_1772_};
return _res;
}
else
{
uint8_t v___x_1773_; 
v___x_1773_ = lean_nat_dec_eq(v_i_1753_, v_i_1753_);
if (v___x_1773_ == 0)
{
lean_object* v___x_1774_; uint8_t v_tag_1775_; 
lean_dec_ref(v_code_1759_);
v___x_1774_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1774_, 0, v_fvarId_1752_);
lean_ctor_set(v___x_1774_, 1, v_i_1753_);
lean_ctor_set(v___x_1774_, 2, v_offset_1754_);
lean_ctor_set(v___x_1774_, 3, v_y_1760_);
lean_ctor_set(v___x_1774_, 4, v_ty_1755_);
lean_ctor_set(v___x_1774_, 5, v_a_1756_);
v_tag_1775_ = 0;
struct lean_results_1 _res = {v___x_1774_, v_tag_1775_};
return _res;
}
else
{
uint8_t v___x_1776_; 
v___x_1776_ = lean_nat_dec_eq(v_offset_1754_, v_offset_1754_);
if (v___x_1776_ == 0)
{
lean_object* v___x_1777_; uint8_t v_tag_1778_; 
lean_dec_ref(v_code_1759_);
v___x_1777_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1777_, 0, v_fvarId_1752_);
lean_ctor_set(v___x_1777_, 1, v_i_1753_);
lean_ctor_set(v___x_1777_, 2, v_offset_1754_);
lean_ctor_set(v___x_1777_, 3, v_y_1760_);
lean_ctor_set(v___x_1777_, 4, v_ty_1755_);
lean_ctor_set(v___x_1777_, 5, v_a_1756_);
v_tag_1778_ = 0;
struct lean_results_1 _res = {v___x_1777_, v_tag_1778_};
return _res;
}
else
{
size_t v___x_1779_; size_t v___x_1780_; uint8_t v___x_1781_; 
v___x_1779_ = lean_ptr_addr(v_y_1757_);
v___x_1780_ = lean_ptr_addr(v_y_1760_);
v___x_1781_ = lean_usize_dec_eq(v___x_1779_, v___x_1780_);
if (v___x_1781_ == 0)
{
lean_object* v___x_1782_; uint8_t v_tag_1783_; 
lean_dec_ref(v_code_1759_);
v___x_1782_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1782_, 0, v_fvarId_1752_);
lean_ctor_set(v___x_1782_, 1, v_i_1753_);
lean_ctor_set(v___x_1782_, 2, v_offset_1754_);
lean_ctor_set(v___x_1782_, 3, v_y_1760_);
lean_ctor_set(v___x_1782_, 4, v_ty_1755_);
lean_ctor_set(v___x_1782_, 5, v_a_1756_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
else
{
size_t v___x_1784_; size_t v___x_1785_; uint8_t v___x_1786_; 
v___x_1784_ = lean_ptr_addr(v_ty_1755_);
v___x_1785_ = lean_ptr_addr(v_ty_1755_);
v___x_1786_ = lean_usize_dec_eq(v___x_1784_, v___x_1785_);
if (v___x_1786_ == 0)
{
lean_object* v___x_1787_; uint8_t v_tag_1788_; 
lean_dec_ref(v_code_1759_);
v___x_1787_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1787_, 0, v_fvarId_1752_);
lean_ctor_set(v___x_1787_, 1, v_i_1753_);
lean_ctor_set(v___x_1787_, 2, v_offset_1754_);
lean_ctor_set(v___x_1787_, 3, v_y_1760_);
lean_ctor_set(v___x_1787_, 4, v_ty_1755_);
lean_ctor_set(v___x_1787_, 5, v_a_1756_);
v_tag_1788_ = 0;
struct lean_results_1 _res = {v___x_1787_, v_tag_1788_};
return _res;
}
else
{
size_t v___x_1789_; size_t v___x_1790_; uint8_t v___x_1791_; 
v___x_1789_ = lean_ptr_addr(v_k_1758_);
v___x_1790_ = lean_ptr_addr(v_a_1756_);
v___x_1791_ = lean_usize_dec_eq(v___x_1789_, v___x_1790_);
if (v___x_1791_ == 0)
{
lean_object* v___x_1792_; uint8_t v_tag_1793_; 
lean_dec_ref(v_code_1759_);
v___x_1792_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1792_, 0, v_fvarId_1752_);
lean_ctor_set(v___x_1792_, 1, v_i_1753_);
lean_ctor_set(v___x_1792_, 2, v_offset_1754_);
lean_ctor_set(v___x_1792_, 3, v_y_1760_);
lean_ctor_set(v___x_1792_, 4, v_ty_1755_);
lean_ctor_set(v___x_1792_, 5, v_a_1756_);
v_tag_1793_ = 0;
struct lean_results_1 _res = {v___x_1792_, v_tag_1793_};
return _res;
}
else
{
uint8_t v_tag_1794_; 
lean_dec(v_y_1760_);
lean_dec_ref(v_a_1756_);
lean_dec_ref(v_ty_1755_);
lean_dec(v_offset_1754_);
lean_dec(v_i_1753_);
lean_dec(v_fvarId_1752_);
v_tag_1794_ = 0;
struct lean_results_1 _res = {v_code_1759_, v_tag_1794_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4___boxed(lean_object* v_fvarId_1795_, lean_object* v_i_1796_, lean_object* v_offset_1797_, lean_object* v_ty_1798_, lean_object* v_a_1799_, lean_object* v_y_1800_, lean_object* v_k_1801_, lean_object* v_code_1802_, lean_object* v_y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v_res_1811_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(v_fvarId_1795_, v_i_1796_, v_offset_1797_, v_ty_1798_, v_a_1799_, v_y_1800_, v_k_1801_, v_code_1802_, v_y_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_);
v_res_1811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1811_, 0, _res.v0);
}
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec_ref(v_k_1801_);
lean_dec(v_y_1800_);
return v_res_1811_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(lean_object* v_fvarId_1812_, lean_object* v_i_1813_, lean_object* v_a_1814_, lean_object* v_y_1815_, lean_object* v_k_1816_, lean_object* v_code_1817_, lean_object* v_y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
size_t v___x_1826_; size_t v___x_1827_; uint8_t v___x_1828_; 
v___x_1826_ = lean_ptr_addr(v_fvarId_1812_);
v___x_1827_ = lean_ptr_addr(v_fvarId_1812_);
v___x_1828_ = lean_usize_dec_eq(v___x_1826_, v___x_1827_);
if (v___x_1828_ == 0)
{
lean_object* v___x_1829_; uint8_t v_tag_1830_; 
lean_dec_ref(v_code_1817_);
v___x_1829_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1829_, 0, v_fvarId_1812_);
lean_ctor_set(v___x_1829_, 1, v_i_1813_);
lean_ctor_set(v___x_1829_, 2, v_y_1818_);
lean_ctor_set(v___x_1829_, 3, v_a_1814_);
v_tag_1830_ = 0;
struct lean_results_1 _res = {v___x_1829_, v_tag_1830_};
return _res;
}
else
{
uint8_t v___x_1831_; 
v___x_1831_ = lean_nat_dec_eq(v_i_1813_, v_i_1813_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; uint8_t v_tag_1833_; 
lean_dec_ref(v_code_1817_);
v___x_1832_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1832_, 0, v_fvarId_1812_);
lean_ctor_set(v___x_1832_, 1, v_i_1813_);
lean_ctor_set(v___x_1832_, 2, v_y_1818_);
lean_ctor_set(v___x_1832_, 3, v_a_1814_);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v___x_1832_, v_tag_1833_};
return _res;
}
else
{
size_t v___x_1834_; size_t v___x_1835_; uint8_t v___x_1836_; 
v___x_1834_ = lean_ptr_addr(v_y_1815_);
v___x_1835_ = lean_ptr_addr(v_y_1818_);
v___x_1836_ = lean_usize_dec_eq(v___x_1834_, v___x_1835_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; uint8_t v_tag_1838_; 
lean_dec_ref(v_code_1817_);
v___x_1837_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1837_, 0, v_fvarId_1812_);
lean_ctor_set(v___x_1837_, 1, v_i_1813_);
lean_ctor_set(v___x_1837_, 2, v_y_1818_);
lean_ctor_set(v___x_1837_, 3, v_a_1814_);
v_tag_1838_ = 0;
struct lean_results_1 _res = {v___x_1837_, v_tag_1838_};
return _res;
}
else
{
size_t v___x_1839_; size_t v___x_1840_; uint8_t v___x_1841_; 
v___x_1839_ = lean_ptr_addr(v_k_1816_);
v___x_1840_ = lean_ptr_addr(v_a_1814_);
v___x_1841_ = lean_usize_dec_eq(v___x_1839_, v___x_1840_);
if (v___x_1841_ == 0)
{
lean_object* v___x_1842_; uint8_t v_tag_1843_; 
lean_dec_ref(v_code_1817_);
v___x_1842_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1842_, 0, v_fvarId_1812_);
lean_ctor_set(v___x_1842_, 1, v_i_1813_);
lean_ctor_set(v___x_1842_, 2, v_y_1818_);
lean_ctor_set(v___x_1842_, 3, v_a_1814_);
v_tag_1843_ = 0;
struct lean_results_1 _res = {v___x_1842_, v_tag_1843_};
return _res;
}
else
{
uint8_t v_tag_1844_; 
lean_dec(v_y_1818_);
lean_dec_ref(v_a_1814_);
lean_dec(v_i_1813_);
lean_dec(v_fvarId_1812_);
v_tag_1844_ = 0;
struct lean_results_1 _res = {v_code_1817_, v_tag_1844_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3___boxed(lean_object* v_fvarId_1845_, lean_object* v_i_1846_, lean_object* v_a_1847_, lean_object* v_y_1848_, lean_object* v_k_1849_, lean_object* v_code_1850_, lean_object* v_y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v_res_1859_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(v_fvarId_1845_, v_i_1846_, v_a_1847_, v_y_1848_, v_k_1849_, v_code_1850_, v_y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
v_res_1859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1859_, 0, _res.v0);
}
lean_dec(v___y_1857_);
lean_dec_ref(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec_ref(v_k_1849_);
lean_dec(v_y_1848_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6(lean_object* v___x_1860_, lean_object* v___x_1861_, lean_object* v_i_1862_){
_start:
{
lean_object* v___x_1863_; 
v___x_1863_ = lean_array_get_borrowed(v___x_1860_, v___x_1861_, v_i_1862_);
lean_inc(v___x_1863_);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6___boxed(lean_object* v___x_1864_, lean_object* v___x_1865_, lean_object* v_i_1866_){
_start:
{
lean_object* v_res_1867_; 
v_res_1867_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6(v___x_1864_, v___x_1865_, v_i_1866_);
lean_dec(v_i_1866_);
lean_dec_ref(v___x_1865_);
lean_dec_ref(v___x_1864_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0(lean_object* v_params_1868_, lean_object* v_i_1869_){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v_type_1872_; 
v___x_1870_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeeded___lam__0___closed__0);
v___x_1871_ = lean_array_get_borrowed(v___x_1870_, v_params_1868_, v_i_1869_);
v_type_1872_ = lean_ctor_get(v___x_1871_, 2);
lean_inc_ref(v_type_1872_);
return v_type_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0___boxed(lean_object* v_params_1873_, lean_object* v_i_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0(v_params_1873_, v_i_1874_);
lean_dec(v_i_1874_);
lean_dec_ref(v_params_1873_);
return v_res_1875_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1877_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1878_ = lean_unsigned_to_nat(44u);
v___x_1879_ = lean_unsigned_to_nat(374u);
v___x_1880_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0));
v___x_1881_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1882_ = l_mkPanicMessageWithDecl(v___x_1881_, v___x_1880_, v___x_1879_, v___x_1878_, v___x_1877_);
return v___x_1882_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3(void){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; 
v___x_1884_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1885_ = lean_unsigned_to_nat(45u);
v___x_1886_ = lean_unsigned_to_nat(357u);
v___x_1887_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0));
v___x_1888_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1889_ = l_mkPanicMessageWithDecl(v___x_1888_, v___x_1887_, v___x_1886_, v___x_1885_, v___x_1884_);
return v___x_1889_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1890_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_1891_ = lean_unsigned_to_nat(45u);
v___x_1892_ = lean_unsigned_to_nat(362u);
v___x_1893_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__0));
v___x_1894_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_1895_ = l_mkPanicMessageWithDecl(v___x_1894_, v___x_1893_, v___x_1892_, v___x_1891_, v___x_1890_);
return v___x_1895_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(lean_object* v_code_1896_, lean_object* v_decl_1897_, lean_object* v_k_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_){
_start:
{
lean_object* v___y_1907_; lean_object* v___y_1908_; lean_object* v___y_1912_; lean_object* v___y_1913_; lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v_type_1926_; lean_object* v_value_1927_; lean_object* v___f_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
v_type_1926_ = lean_ctor_get(v_decl_1897_, 2);
v_value_1927_ = lean_ctor_get(v_decl_1897_, 3);
lean_inc_n(v_value_1927_, 2);
v___f_1928_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__2));
lean_inc_ref(v_type_1926_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType(v_type_1926_, v_value_1927_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
if (v___y_1930_ == 0)
{
uint8_t v___x_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v___x_1931_ = 1;
lean_inc(v___y_1929_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_1931_, v_decl_1897_, v___y_1929_, v_value_1927_, v_a_1902_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
lean_object* v___y_1934_; uint8_t v___y_1935_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_1898_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_1934_ = _res.v0;
v___y_1935_ = _res.v1;
}
if (v___y_1935_ == 0)
{
lean_object* v_value_1936_; lean_object* v___y_1938_; 
v_value_1936_ = lean_ctor_get(v___y_1932_, 3);
switch(lean_obj_tag(v_value_1936_))
{
case 4:
{
lean_object* v_args_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_dec(v___y_1929_);
v_args_1974_ = lean_ctor_get(v_value_1936_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1974_, v___f_1928_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
lean_object* v_fst_1977_; lean_object* v_snd_1978_; lean_object* v___x_1979_; lean_object* v___y_1980_; uint8_t v___y_1981_; 
v_fst_1977_ = lean_ctor_get(v___y_1975_, 0);
lean_inc(v_fst_1977_);
v_snd_1978_ = lean_ctor_get(v___y_1975_, 1);
lean_inc(v_snd_1978_);
lean_dec(v___y_1975_);
lean_inc_ref(v_value_1936_);
v___x_1979_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1936_, v_fst_1977_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1931_, v___y_1932_, v___x_1979_, v_a_1902_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
lean_object* v___y_1982_; uint8_t v___y_1983_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg(v_code_1896_, v___y_1980_, v___y_1934_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
if (v___y_1983_ == 0)
{
lean_object* v___x_1984_; uint8_t v_tag_1985_; 
v___x_1984_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1978_, v___y_1982_);
lean_dec(v_snd_1978_);
v_tag_1985_ = 0;
struct lean_results_1 _res = {v___x_1984_, v_tag_1985_};
return _res;
}
else
{
lean_dec(v_snd_1978_);
struct lean_results_1 _res = {v___y_1982_, v___y_1983_};
return _res;
}
}
else
{
uint8_t v_tag_1986_; 
lean_dec(v_snd_1978_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_1986_ = 1;
struct lean_results_1 _res = {v___y_1980_, v_tag_1986_};
return _res;
}
}
else
{
uint8_t v_tag_1987_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1987_};
return _res;
}
}
case 5:
{
lean_object* v_i_1988_; lean_object* v_args_1989_; uint8_t v___x_2028_; 
v_i_1988_ = lean_ctor_get(v_value_1936_, 0);
v_args_1989_ = lean_ctor_get(v_value_1936_, 1);
v___x_2028_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_i_1988_);
if (v___x_2028_ == 0)
{
lean_dec(v___y_1929_);
goto v___jp_1990_;
}
else
{
uint8_t v___x_2029_; 
v___x_2029_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v___y_1929_);
if (v___x_2029_ == 0)
{
lean_dec(v___y_1929_);
goto v___jp_1990_;
}
else
{
lean_object* v_cidx_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___y_2033_; uint8_t v___y_2034_; 
v_cidx_2030_ = lean_ctor_get(v_i_1988_, 1);
v___x_2031_ = l_Lean_Compiler_LCNF_LitValue_impureTypeScalarNumLit(v___y_1929_, v_cidx_2030_);
lean_dec(v___y_1929_);
v___x_2032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2031_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1931_, v___y_1932_, v___x_2032_, v_a_1902_);
v___y_2033_ = _res.v0;
v___y_2034_ = _res.v1;
}
if (v___y_2034_ == 0)
{
if (lean_ptr_tag(v_code_1896_) == 0)
{
lean_object* v_decl_2035_; lean_object* v_k_2036_; size_t v___x_2037_; size_t v___x_2038_; uint8_t v___x_2039_; 
v_decl_2035_ = lean_ctor_get(v_code_1896_, 0);
v_k_2036_ = lean_ctor_get(v_code_1896_, 1);
v___x_2037_ = lean_ptr_addr(v_k_2036_);
v___x_2038_ = lean_ptr_addr(v___y_1934_);
v___x_2039_ = lean_usize_dec_eq(v___x_2037_, v___x_2038_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2041_; uint8_t v_isShared_2042_; uint8_t v_isSharedCheck_2047_; 
v_isSharedCheck_2047_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2047_ == 0)
{
lean_object* v_unused_2048_; lean_object* v_unused_2049_; 
v_unused_2048_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2048_);
v_unused_2049_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2049_);
v___x_2041_ = v_code_1896_;
v_isShared_2042_ = v_isSharedCheck_2047_;
goto v_resetjp_2040_;
}
else
{
lean_dec(v_code_1896_);
v___x_2041_ = lean_box(0);
v_isShared_2042_ = v_isSharedCheck_2047_;
goto v_resetjp_2040_;
}
v_resetjp_2040_:
{
lean_object* v___x_2044_; 
if (v_isShared_2042_ == 0)
{
lean_ctor_set(v___x_2041_, 1, v___y_1934_);
lean_ctor_set(v___x_2041_, 0, v___y_2033_);
v___x_2044_ = v___x_2041_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v___y_2033_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___y_1934_);
v___x_2044_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
uint8_t v_tag_2045_; 
v_tag_2045_ = 0;
struct lean_results_1 _res = {v___x_2044_, v_tag_2045_};
return _res;
}
}
}
else
{
size_t v___x_2050_; size_t v___x_2051_; uint8_t v___x_2052_; 
v___x_2050_ = lean_ptr_addr(v_decl_2035_);
v___x_2051_ = lean_ptr_addr(v___y_2033_);
v___x_2052_ = lean_usize_dec_eq(v___x_2050_, v___x_2051_);
if (v___x_2052_ == 0)
{
lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2060_; 
v_isSharedCheck_2060_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2060_ == 0)
{
lean_object* v_unused_2061_; lean_object* v_unused_2062_; 
v_unused_2061_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2061_);
v_unused_2062_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2062_);
v___x_2054_ = v_code_1896_;
v_isShared_2055_ = v_isSharedCheck_2060_;
goto v_resetjp_2053_;
}
else
{
lean_dec(v_code_1896_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2060_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
lean_object* v___x_2057_; 
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 1, v___y_1934_);
lean_ctor_set(v___x_2054_, 0, v___y_2033_);
v___x_2057_ = v___x_2054_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v___y_2033_);
lean_ctor_set(v_reuseFailAlloc_2059_, 1, v___y_1934_);
v___x_2057_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
uint8_t v_tag_2058_; 
v_tag_2058_ = 0;
struct lean_results_1 _res = {v___x_2057_, v_tag_2058_};
return _res;
}
}
}
else
{
uint8_t v_tag_2063_; 
lean_dec(v___y_2033_);
lean_dec(v___y_1934_);
v_tag_2063_ = 0;
struct lean_results_1 _res = {v_code_1896_, v_tag_2063_};
return _res;
}
}
}
else
{
lean_object* v___x_2064_; lean_object* v___x_2065_; uint8_t v_tag_2066_; 
lean_dec(v___y_2033_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v___x_2064_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_2065_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_2064_);
v_tag_2066_ = 0;
struct lean_results_1 _res = {v___x_2065_, v_tag_2066_};
return _res;
}
}
else
{
uint8_t v_tag_2067_; 
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_2067_ = 1;
struct lean_results_1 _res = {v___y_2033_, v_tag_2067_};
return _res;
}
}
}
v___jp_1990_:
{
lean_object* v___y_1991_; uint8_t v___y_1992_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_1989_, v___f_1928_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_1991_ = _res.v0;
v___y_1992_ = _res.v1;
}
if (v___y_1992_ == 0)
{
lean_object* v_fst_1993_; lean_object* v_snd_1994_; lean_object* v___x_1995_; lean_object* v___y_1996_; uint8_t v___y_1997_; 
v_fst_1993_ = lean_ctor_get(v___y_1991_, 0);
lean_inc(v_fst_1993_);
v_snd_1994_ = lean_ctor_get(v___y_1991_, 1);
lean_inc(v_snd_1994_);
lean_dec(v___y_1991_);
lean_inc_ref(v_value_1936_);
v___x_1995_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1936_, v_fst_1993_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1931_, v___y_1932_, v___x_1995_, v_a_1902_);
v___y_1996_ = _res.v0;
v___y_1997_ = _res.v1;
}
if (v___y_1997_ == 0)
{
if (lean_ptr_tag(v_code_1896_) == 0)
{
lean_object* v_decl_1998_; lean_object* v_k_1999_; size_t v___x_2000_; size_t v___x_2001_; uint8_t v___x_2002_; 
v_decl_1998_ = lean_ctor_get(v_code_1896_, 0);
v_k_1999_ = lean_ctor_get(v_code_1896_, 1);
v___x_2000_ = lean_ptr_addr(v_k_1999_);
v___x_2001_ = lean_ptr_addr(v___y_1934_);
v___x_2002_ = lean_usize_dec_eq(v___x_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2009_; 
v_isSharedCheck_2009_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2009_ == 0)
{
lean_object* v_unused_2010_; lean_object* v_unused_2011_; 
v_unused_2010_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2010_);
v_unused_2011_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2011_);
v___x_2004_ = v_code_1896_;
v_isShared_2005_ = v_isSharedCheck_2009_;
goto v_resetjp_2003_;
}
else
{
lean_dec(v_code_1896_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2009_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v___x_2007_; 
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 1, v___y_1934_);
lean_ctor_set(v___x_2004_, 0, v___y_1996_);
v___x_2007_ = v___x_2004_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v___y_1996_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v___y_1934_);
v___x_2007_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
v___y_1912_ = v_snd_1994_;
v___y_1913_ = v___x_2007_;
goto v___jp_1911_;
}
}
}
else
{
size_t v___x_2012_; size_t v___x_2013_; uint8_t v___x_2014_; 
v___x_2012_ = lean_ptr_addr(v_decl_1998_);
v___x_2013_ = lean_ptr_addr(v___y_1996_);
v___x_2014_ = lean_usize_dec_eq(v___x_2012_, v___x_2013_);
if (v___x_2014_ == 0)
{
lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2021_; 
v_isSharedCheck_2021_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2021_ == 0)
{
lean_object* v_unused_2022_; lean_object* v_unused_2023_; 
v_unused_2022_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2022_);
v_unused_2023_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2023_);
v___x_2016_ = v_code_1896_;
v_isShared_2017_ = v_isSharedCheck_2021_;
goto v_resetjp_2015_;
}
else
{
lean_dec(v_code_1896_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2021_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v___x_2019_; 
if (v_isShared_2017_ == 0)
{
lean_ctor_set(v___x_2016_, 1, v___y_1934_);
lean_ctor_set(v___x_2016_, 0, v___y_1996_);
v___x_2019_ = v___x_2016_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v___y_1996_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v___y_1934_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
v___y_1912_ = v_snd_1994_;
v___y_1913_ = v___x_2019_;
goto v___jp_1911_;
}
}
}
else
{
lean_dec(v___y_1996_);
lean_dec(v___y_1934_);
v___y_1912_ = v_snd_1994_;
v___y_1913_ = v_code_1896_;
goto v___jp_1911_;
}
}
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2025_; 
lean_dec(v___y_1996_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v___x_2024_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_2025_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_2024_);
v___y_1912_ = v_snd_1994_;
v___y_1913_ = v___x_2025_;
goto v___jp_1911_;
}
}
else
{
uint8_t v_tag_2026_; 
lean_dec(v_snd_1994_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_2026_ = 1;
struct lean_results_1 _res = {v___y_1996_, v_tag_2026_};
return _res;
}
}
else
{
uint8_t v_tag_2027_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2027_ = 1;
struct lean_results_1 _res = {v___y_1991_, v_tag_2027_};
return _res;
}
}
}
case 6:
{
lean_inc_ref(v_value_1936_);
v___y_1938_ = v_a_1902_;
goto v___jp_1937_;
}
case 7:
{
lean_inc_ref(v_value_1936_);
v___y_1938_ = v_a_1902_;
goto v___jp_1937_;
}
case 9:
{
lean_object* v_fn_2068_; lean_object* v_args_2069_; lean_object* v___y_2070_; uint8_t v___y_2071_; 
lean_dec(v___y_1929_);
v_fn_2068_ = lean_ctor_get(v_value_1936_, 0);
v_args_2069_ = lean_ctor_get(v_value_1936_, 1);
lean_inc(v_fn_2068_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_2068_, v_a_1904_);
v___y_2070_ = _res.v0;
v___y_2071_ = _res.v1;
}
if (v___y_2071_ == 0)
{
if (lean_obj_tag(v___y_2070_) == 1)
{
lean_object* v_val_2072_; lean_object* v_type_2073_; lean_object* v_params_2074_; lean_object* v___f_2075_; lean_object* v___y_2076_; uint8_t v___y_2077_; 
v_val_2072_ = lean_ctor_get(v___y_2070_, 0);
lean_inc(v_val_2072_);
lean_dec_ref_known(v___y_2070_, 1);
v_type_2073_ = lean_ctor_get(v_val_2072_, 2);
lean_inc_ref(v_type_2073_);
v_params_2074_ = lean_ctor_get(v_val_2072_, 3);
lean_inc_ref(v_params_2074_);
lean_dec(v_val_2072_);
v___f_2075_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed), 2, 1);
lean_closure_set(v___f_2075_, 0, v_params_2074_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2069_, v___f_2075_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
if (v___y_2077_ == 0)
{
lean_object* v_fst_2078_; lean_object* v_snd_2079_; lean_object* v___x_2080_; lean_object* v___y_2081_; uint8_t v___y_2082_; 
v_fst_2078_ = lean_ctor_get(v___y_2076_, 0);
lean_inc(v_fst_2078_);
v_snd_2079_ = lean_ctor_get(v___y_2076_, 1);
lean_inc(v_snd_2079_);
lean_dec(v___y_2076_);
lean_inc_ref(v_value_1936_);
v___x_2080_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1936_, v_fst_2078_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1931_, v___y_1932_, v___x_2080_, v_a_1902_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
if (v___y_2082_ == 0)
{
lean_object* v___y_2083_; uint8_t v___y_2084_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castResultIfNeeded(v_code_1896_, v___y_2081_, v_type_2073_, v___y_1934_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_2083_ = _res.v0;
v___y_2084_ = _res.v1;
}
lean_dec_ref(v_type_2073_);
if (v___y_2084_ == 0)
{
lean_object* v___x_2085_; uint8_t v_tag_2086_; 
v___x_2085_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2079_, v___y_2083_);
lean_dec(v_snd_2079_);
v_tag_2086_ = 0;
struct lean_results_1 _res = {v___x_2085_, v_tag_2086_};
return _res;
}
else
{
lean_dec(v_snd_2079_);
struct lean_results_1 _res = {v___y_2083_, v___y_2084_};
return _res;
}
}
else
{
uint8_t v_tag_2087_; 
lean_dec(v_snd_2079_);
lean_dec_ref(v_type_2073_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_2087_ = 1;
struct lean_results_1 _res = {v___y_2081_, v_tag_2087_};
return _res;
}
}
else
{
uint8_t v_tag_2088_; 
lean_dec_ref(v_type_2073_);
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2088_ = 1;
struct lean_results_1 _res = {v___y_2076_, v_tag_2088_};
return _res;
}
}
else
{
lean_object* v___x_2089_; 
lean_dec(v___y_2070_);
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v___x_2089_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__3);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2089_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
}
}
else
{
uint8_t v_tag_2092_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2092_ = 1;
struct lean_results_1 _res = {v___y_2070_, v_tag_2092_};
return _res;
}
}
case 10:
{
lean_object* v_fn_2093_; lean_object* v_args_2094_; lean_object* v___y_2095_; uint8_t v___y_2096_; 
lean_dec(v___y_1929_);
v_fn_2093_ = lean_ctor_get(v_value_1936_, 0);
v_args_2094_ = lean_ctor_get(v_value_1936_, 1);
lean_inc(v_fn_2093_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_2093_, v_a_1904_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
if (v___y_2096_ == 0)
{
if (lean_obj_tag(v___y_2095_) == 1)
{
lean_object* v_val_2097_; lean_object* v___y_2098_; uint8_t v___y_2099_; 
v_val_2097_ = lean_ctor_get(v___y_2095_, 0);
lean_inc(v_val_2097_);
lean_dec_ref_known(v___y_2095_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_requiresBoxedVersion___redArg(v_val_2097_, v_a_1904_);
v___y_2098_ = _res.v0;
v___y_2099_ = _res.v1;
}
if (v___y_2099_ == 0)
{
lean_object* v___y_2101_; uint8_t v___x_2139_; 
v___x_2139_ = lean_unbox(v___y_2098_);
lean_dec(v___y_2098_);
if (v___x_2139_ == 0)
{
lean_inc(v_fn_2093_);
v___y_2101_ = v_fn_2093_;
goto v___jp_2100_;
}
else
{
lean_object* v___x_2140_; 
lean_inc(v_fn_2093_);
v___x_2140_ = l_Lean_Compiler_LCNF_mkBoxedName(v_fn_2093_);
v___y_2101_ = v___x_2140_;
goto v___jp_2100_;
}
v___jp_2100_:
{
lean_object* v___y_2102_; uint8_t v___y_2103_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2094_, v___f_1928_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_2102_ = _res.v0;
v___y_2103_ = _res.v1;
}
if (v___y_2103_ == 0)
{
lean_object* v_fst_2104_; lean_object* v_snd_2105_; lean_object* v___x_2106_; lean_object* v___y_2107_; uint8_t v___y_2108_; 
v_fst_2104_ = lean_ctor_get(v___y_2102_, 0);
lean_inc(v_fst_2104_);
v_snd_2105_ = lean_ctor_get(v___y_2102_, 1);
lean_inc(v_snd_2105_);
lean_dec(v___y_2102_);
lean_inc_ref(v_value_1936_);
v___x_2106_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updatePapImp___redArg(v_value_1936_, v___y_2101_, v_fst_2104_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1931_, v___y_1932_, v___x_2106_, v_a_1902_);
v___y_2107_ = _res.v0;
v___y_2108_ = _res.v1;
}
if (v___y_2108_ == 0)
{
if (lean_ptr_tag(v_code_1896_) == 0)
{
lean_object* v_decl_2109_; lean_object* v_k_2110_; size_t v___x_2111_; size_t v___x_2112_; uint8_t v___x_2113_; 
v_decl_2109_ = lean_ctor_get(v_code_1896_, 0);
v_k_2110_ = lean_ctor_get(v_code_1896_, 1);
v___x_2111_ = lean_ptr_addr(v_k_2110_);
v___x_2112_ = lean_ptr_addr(v___y_1934_);
v___x_2113_ = lean_usize_dec_eq(v___x_2111_, v___x_2112_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2120_; 
v_isSharedCheck_2120_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2120_ == 0)
{
lean_object* v_unused_2121_; lean_object* v_unused_2122_; 
v_unused_2121_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2121_);
v_unused_2122_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2122_);
v___x_2115_ = v_code_1896_;
v_isShared_2116_ = v_isSharedCheck_2120_;
goto v_resetjp_2114_;
}
else
{
lean_dec(v_code_1896_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2120_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v___x_2118_; 
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 1, v___y_1934_);
lean_ctor_set(v___x_2115_, 0, v___y_2107_);
v___x_2118_ = v___x_2115_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v___y_2107_);
lean_ctor_set(v_reuseFailAlloc_2119_, 1, v___y_1934_);
v___x_2118_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
v___y_1907_ = v_snd_2105_;
v___y_1908_ = v___x_2118_;
goto v___jp_1906_;
}
}
}
else
{
size_t v___x_2123_; size_t v___x_2124_; uint8_t v___x_2125_; 
v___x_2123_ = lean_ptr_addr(v_decl_2109_);
v___x_2124_ = lean_ptr_addr(v___y_2107_);
v___x_2125_ = lean_usize_dec_eq(v___x_2123_, v___x_2124_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2132_; 
v_isSharedCheck_2132_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2132_ == 0)
{
lean_object* v_unused_2133_; lean_object* v_unused_2134_; 
v_unused_2133_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2133_);
v_unused_2134_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2134_);
v___x_2127_ = v_code_1896_;
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
else
{
lean_dec(v_code_1896_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2130_; 
if (v_isShared_2128_ == 0)
{
lean_ctor_set(v___x_2127_, 1, v___y_1934_);
lean_ctor_set(v___x_2127_, 0, v___y_2107_);
v___x_2130_ = v___x_2127_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___y_2107_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v___y_1934_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
v___y_1907_ = v_snd_2105_;
v___y_1908_ = v___x_2130_;
goto v___jp_1906_;
}
}
}
else
{
lean_dec(v___y_2107_);
lean_dec(v___y_1934_);
v___y_1907_ = v_snd_2105_;
v___y_1908_ = v_code_1896_;
goto v___jp_1906_;
}
}
}
else
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
lean_dec(v___y_2107_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v___x_2135_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_2136_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_2135_);
v___y_1907_ = v_snd_2105_;
v___y_1908_ = v___x_2136_;
goto v___jp_1906_;
}
}
else
{
uint8_t v_tag_2137_; 
lean_dec(v_snd_2105_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_2137_ = 1;
struct lean_results_1 _res = {v___y_2107_, v_tag_2137_};
return _res;
}
}
else
{
uint8_t v_tag_2138_; 
lean_dec(v___y_2101_);
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2138_ = 1;
struct lean_results_1 _res = {v___y_2102_, v_tag_2138_};
return _res;
}
}
}
else
{
uint8_t v_tag_2141_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2141_ = 1;
struct lean_results_1 _res = {v___y_2098_, v_tag_2141_};
return _res;
}
}
else
{
lean_object* v___x_2142_; 
lean_dec(v___y_2095_);
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v___x_2142_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__4);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2142_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
}
}
else
{
uint8_t v_tag_2145_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v___y_2095_, v_tag_2145_};
return _res;
}
}
case 11:
{
lean_inc_ref(v_value_1936_);
v___y_1938_ = v_a_1902_;
goto v___jp_1937_;
}
case 12:
{
lean_object* v_args_2146_; lean_object* v___y_2147_; uint8_t v___y_2148_; 
lean_dec(v___y_1929_);
v_args_2146_ = lean_ctor_get(v_value_1936_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2146_, v___f_1928_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
v___y_2147_ = _res.v0;
v___y_2148_ = _res.v1;
}
if (v___y_2148_ == 0)
{
lean_object* v_fst_2149_; lean_object* v_snd_2150_; lean_object* v___x_2151_; lean_object* v___y_2152_; uint8_t v___y_2153_; 
v_fst_2149_ = lean_ctor_get(v___y_2147_, 0);
lean_inc(v_fst_2149_);
v_snd_2150_ = lean_ctor_get(v___y_2147_, 1);
lean_inc(v_snd_2150_);
lean_dec(v___y_2147_);
lean_inc_ref(v_value_1936_);
v___x_2151_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_value_1936_, v_fst_2149_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_1931_, v___y_1932_, v___x_2151_, v_a_1902_);
v___y_2152_ = _res.v0;
v___y_2153_ = _res.v1;
}
if (v___y_2153_ == 0)
{
lean_object* v___y_2155_; 
if (lean_ptr_tag(v_code_1896_) == 0)
{
lean_object* v_decl_2158_; lean_object* v_k_2159_; size_t v___x_2160_; size_t v___x_2161_; uint8_t v___x_2162_; 
v_decl_2158_ = lean_ctor_get(v_code_1896_, 0);
v_k_2159_ = lean_ctor_get(v_code_1896_, 1);
v___x_2160_ = lean_ptr_addr(v_k_2159_);
v___x_2161_ = lean_ptr_addr(v___y_1934_);
v___x_2162_ = lean_usize_dec_eq(v___x_2160_, v___x_2161_);
if (v___x_2162_ == 0)
{
lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2169_; 
v_isSharedCheck_2169_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; lean_object* v_unused_2171_; 
v_unused_2170_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2171_);
v___x_2164_ = v_code_1896_;
v_isShared_2165_ = v_isSharedCheck_2169_;
goto v_resetjp_2163_;
}
else
{
lean_dec(v_code_1896_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2169_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v___x_2167_; 
if (v_isShared_2165_ == 0)
{
lean_ctor_set(v___x_2164_, 1, v___y_1934_);
lean_ctor_set(v___x_2164_, 0, v___y_2152_);
v___x_2167_ = v___x_2164_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v___y_2152_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v___y_1934_);
v___x_2167_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
v___y_2155_ = v___x_2167_;
goto v___jp_2154_;
}
}
}
else
{
size_t v___x_2172_; size_t v___x_2173_; uint8_t v___x_2174_; 
v___x_2172_ = lean_ptr_addr(v_decl_2158_);
v___x_2173_ = lean_ptr_addr(v___y_2152_);
v___x_2174_ = lean_usize_dec_eq(v___x_2172_, v___x_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2181_; 
v_isSharedCheck_2181_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2181_ == 0)
{
lean_object* v_unused_2182_; lean_object* v_unused_2183_; 
v_unused_2182_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2182_);
v_unused_2183_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2183_);
v___x_2176_ = v_code_1896_;
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
else
{
lean_dec(v_code_1896_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 1, v___y_1934_);
lean_ctor_set(v___x_2176_, 0, v___y_2152_);
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___y_2152_);
lean_ctor_set(v_reuseFailAlloc_2180_, 1, v___y_1934_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
v___y_2155_ = v___x_2179_;
goto v___jp_2154_;
}
}
}
else
{
lean_dec(v___y_2152_);
lean_dec(v___y_1934_);
v___y_2155_ = v_code_1896_;
goto v___jp_2154_;
}
}
}
else
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
lean_dec(v___y_2152_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v___x_2184_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_2185_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_2184_);
v___y_2155_ = v___x_2185_;
goto v___jp_2154_;
}
v___jp_2154_:
{
lean_object* v___x_2156_; uint8_t v_tag_2157_; 
v___x_2156_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2150_, v___y_2155_);
lean_dec(v_snd_2150_);
v_tag_2157_ = 0;
struct lean_results_1 _res = {v___x_2156_, v_tag_2157_};
return _res;
}
}
else
{
uint8_t v_tag_2186_; 
lean_dec(v_snd_2150_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_2186_ = 1;
struct lean_results_1 _res = {v___y_2152_, v_tag_2186_};
return _res;
}
}
else
{
uint8_t v_tag_2187_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec_ref(v_code_1896_);
v_tag_2187_ = 1;
struct lean_results_1 _res = {v___y_2147_, v_tag_2187_};
return _res;
}
}
case 13:
{
lean_object* v___x_2188_; 
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec(v___y_1929_);
lean_dec_ref(v_code_1896_);
v___x_2188_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2188_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
}
case 14:
{
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec(v___y_1929_);
lean_dec_ref(v_code_1896_);
v___y_1917_ = v_a_1899_;
v___y_1918_ = v_a_1900_;
v___y_1919_ = v_a_1901_;
v___y_1920_ = v_a_1902_;
v___y_1921_ = v_a_1903_;
v___y_1922_ = v_a_1904_;
goto v___jp_1916_;
}
case 15:
{
lean_dec(v___y_1934_);
lean_dec(v___y_1932_);
lean_dec(v___y_1929_);
lean_dec_ref(v_code_1896_);
v___y_1917_ = v_a_1899_;
v___y_1918_ = v_a_1900_;
v___y_1919_ = v_a_1901_;
v___y_1920_ = v_a_1902_;
v___y_1921_ = v_a_1903_;
v___y_1922_ = v_a_1904_;
goto v___jp_1916_;
}
default: 
{
lean_object* v___y_2191_; uint8_t v___y_2192_; 
lean_inc(v_value_1936_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_1931_, v___y_1932_, v___y_1929_, v_value_1936_, v_a_1902_);
v___y_2191_ = _res.v0;
v___y_2192_ = _res.v1;
}
if (v___y_2192_ == 0)
{
if (lean_ptr_tag(v_code_1896_) == 0)
{
lean_object* v_decl_2193_; lean_object* v_k_2194_; size_t v___x_2195_; size_t v___x_2196_; uint8_t v___x_2197_; 
v_decl_2193_ = lean_ctor_get(v_code_1896_, 0);
v_k_2194_ = lean_ctor_get(v_code_1896_, 1);
v___x_2195_ = lean_ptr_addr(v_k_2194_);
v___x_2196_ = lean_ptr_addr(v___y_1934_);
v___x_2197_ = lean_usize_dec_eq(v___x_2195_, v___x_2196_);
if (v___x_2197_ == 0)
{
lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2205_; 
v_isSharedCheck_2205_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2205_ == 0)
{
lean_object* v_unused_2206_; lean_object* v_unused_2207_; 
v_unused_2206_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2206_);
v_unused_2207_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2207_);
v___x_2199_ = v_code_1896_;
v_isShared_2200_ = v_isSharedCheck_2205_;
goto v_resetjp_2198_;
}
else
{
lean_dec(v_code_1896_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2205_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v___x_2202_; 
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 1, v___y_1934_);
lean_ctor_set(v___x_2199_, 0, v___y_2191_);
v___x_2202_ = v___x_2199_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v___y_2191_);
lean_ctor_set(v_reuseFailAlloc_2204_, 1, v___y_1934_);
v___x_2202_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
uint8_t v_tag_2203_; 
v_tag_2203_ = 0;
struct lean_results_1 _res = {v___x_2202_, v_tag_2203_};
return _res;
}
}
}
else
{
size_t v___x_2208_; size_t v___x_2209_; uint8_t v___x_2210_; 
v___x_2208_ = lean_ptr_addr(v_decl_2193_);
v___x_2209_ = lean_ptr_addr(v___y_2191_);
v___x_2210_ = lean_usize_dec_eq(v___x_2208_, v___x_2209_);
if (v___x_2210_ == 0)
{
lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2218_; 
v_isSharedCheck_2218_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_2218_ == 0)
{
lean_object* v_unused_2219_; lean_object* v_unused_2220_; 
v_unused_2219_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_2219_);
v_unused_2220_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_2220_);
v___x_2212_ = v_code_1896_;
v_isShared_2213_ = v_isSharedCheck_2218_;
goto v_resetjp_2211_;
}
else
{
lean_dec(v_code_1896_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2218_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 1, v___y_1934_);
lean_ctor_set(v___x_2212_, 0, v___y_2191_);
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v___y_2191_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v___y_1934_);
v___x_2215_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
uint8_t v_tag_2216_; 
v_tag_2216_ = 0;
struct lean_results_1 _res = {v___x_2215_, v_tag_2216_};
return _res;
}
}
}
else
{
uint8_t v_tag_2221_; 
lean_dec(v___y_2191_);
lean_dec(v___y_1934_);
v_tag_2221_ = 0;
struct lean_results_1 _res = {v_code_1896_, v_tag_2221_};
return _res;
}
}
}
else
{
lean_object* v___x_2222_; lean_object* v___x_2223_; uint8_t v_tag_2224_; 
lean_dec(v___y_2191_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v___x_2222_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_2223_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_2222_);
v_tag_2224_ = 0;
struct lean_results_1 _res = {v___x_2223_, v_tag_2224_};
return _res;
}
}
else
{
uint8_t v_tag_2225_; 
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_2225_ = 1;
struct lean_results_1 _res = {v___y_2191_, v_tag_2225_};
return _res;
}
}
}
v___jp_1937_:
{
lean_object* v___y_1939_; uint8_t v___y_1940_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_1931_, v___y_1932_, v___y_1929_, v_value_1936_, v___y_1938_);
v___y_1939_ = _res.v0;
v___y_1940_ = _res.v1;
}
if (v___y_1940_ == 0)
{
if (lean_ptr_tag(v_code_1896_) == 0)
{
lean_object* v_decl_1941_; lean_object* v_k_1942_; size_t v___x_1943_; size_t v___x_1944_; uint8_t v___x_1945_; 
v_decl_1941_ = lean_ctor_get(v_code_1896_, 0);
v_k_1942_ = lean_ctor_get(v_code_1896_, 1);
v___x_1943_ = lean_ptr_addr(v_k_1942_);
v___x_1944_ = lean_ptr_addr(v___y_1934_);
v___x_1945_ = lean_usize_dec_eq(v___x_1943_, v___x_1944_);
if (v___x_1945_ == 0)
{
lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1953_; 
v_isSharedCheck_1953_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_1953_ == 0)
{
lean_object* v_unused_1954_; lean_object* v_unused_1955_; 
v_unused_1954_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_1954_);
v_unused_1955_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_1955_);
v___x_1947_ = v_code_1896_;
v_isShared_1948_ = v_isSharedCheck_1953_;
goto v_resetjp_1946_;
}
else
{
lean_dec(v_code_1896_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1953_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1950_; 
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 1, v___y_1934_);
lean_ctor_set(v___x_1947_, 0, v___y_1939_);
v___x_1950_ = v___x_1947_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v___y_1939_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v___y_1934_);
v___x_1950_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
uint8_t v_tag_1951_; 
v_tag_1951_ = 0;
struct lean_results_1 _res = {v___x_1950_, v_tag_1951_};
return _res;
}
}
}
else
{
size_t v___x_1956_; size_t v___x_1957_; uint8_t v___x_1958_; 
v___x_1956_ = lean_ptr_addr(v_decl_1941_);
v___x_1957_ = lean_ptr_addr(v___y_1939_);
v___x_1958_ = lean_usize_dec_eq(v___x_1956_, v___x_1957_);
if (v___x_1958_ == 0)
{
lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1966_; 
v_isSharedCheck_1966_ = !lean_is_exclusive(v_code_1896_);
if (v_isSharedCheck_1966_ == 0)
{
lean_object* v_unused_1967_; lean_object* v_unused_1968_; 
v_unused_1967_ = lean_ctor_get(v_code_1896_, 1);
lean_dec(v_unused_1967_);
v_unused_1968_ = lean_ctor_get(v_code_1896_, 0);
lean_dec(v_unused_1968_);
v___x_1960_ = v_code_1896_;
v_isShared_1961_ = v_isSharedCheck_1966_;
goto v_resetjp_1959_;
}
else
{
lean_dec(v_code_1896_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1966_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___x_1963_; 
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 1, v___y_1934_);
lean_ctor_set(v___x_1960_, 0, v___y_1939_);
v___x_1963_ = v___x_1960_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v___y_1939_);
lean_ctor_set(v_reuseFailAlloc_1965_, 1, v___y_1934_);
v___x_1963_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
uint8_t v_tag_1964_; 
v_tag_1964_ = 0;
struct lean_results_1 _res = {v___x_1963_, v_tag_1964_};
return _res;
}
}
}
else
{
uint8_t v_tag_1969_; 
lean_dec(v___y_1939_);
lean_dec(v___y_1934_);
v_tag_1969_ = 0;
struct lean_results_1 _res = {v_code_1896_, v_tag_1969_};
return _res;
}
}
}
else
{
lean_object* v___x_1970_; lean_object* v___x_1971_; uint8_t v_tag_1972_; 
lean_dec(v___y_1939_);
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v___x_1970_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__3);
v___x_1971_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded_spec__0(v___x_1970_);
v_tag_1972_ = 0;
struct lean_results_1 _res = {v___x_1971_, v_tag_1972_};
return _res;
}
}
else
{
uint8_t v_tag_1973_; 
lean_dec(v___y_1934_);
lean_dec_ref(v_code_1896_);
v_tag_1973_ = 1;
struct lean_results_1 _res = {v___y_1939_, v_tag_1973_};
return _res;
}
}
}
else
{
lean_dec(v___y_1932_);
lean_dec(v___y_1929_);
lean_dec_ref(v_code_1896_);
struct lean_results_1 _res = {v___y_1934_, v___y_1935_};
return _res;
}
}
else
{
uint8_t v_tag_2226_; 
lean_dec(v___y_1929_);
lean_dec_ref(v_k_1898_);
lean_dec_ref(v_code_1896_);
v_tag_2226_ = 1;
struct lean_results_1 _res = {v___y_1932_, v_tag_2226_};
return _res;
}
}
else
{
uint8_t v_tag_2227_; 
lean_dec(v_value_1927_);
lean_dec_ref(v_k_1898_);
lean_dec_ref(v_decl_1897_);
lean_dec_ref(v_code_1896_);
v_tag_2227_ = 1;
struct lean_results_1 _res = {v___y_1929_, v_tag_2227_};
return _res;
}
v___jp_1906_:
{
lean_object* v___x_1909_; uint8_t v_tag_1910_; 
v___x_1909_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1907_, v___y_1908_);
lean_dec_ref(v___y_1907_);
v_tag_1910_ = 0;
struct lean_results_1 _res = {v___x_1909_, v_tag_1910_};
return _res;
}
v___jp_1911_:
{
lean_object* v___x_1914_; uint8_t v_tag_1915_; 
v___x_1914_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1912_, v___y_1913_);
lean_dec_ref(v___y_1912_);
v_tag_1915_ = 0;
struct lean_results_1 _res = {v___x_1914_, v_tag_1915_};
return _res;
}
v___jp_1916_:
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_1923_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1(void){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2229_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_2230_ = lean_unsigned_to_nat(44u);
v___x_2231_ = lean_unsigned_to_nat(305u);
v___x_2232_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_2233_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_2234_ = l_mkPanicMessageWithDecl(v___x_2233_, v___x_2232_, v___x_2231_, v___x_2230_, v___x_2229_);
return v___x_2234_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3(void){
_start:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2235_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_2236_ = lean_unsigned_to_nat(43u);
v___x_2237_ = lean_unsigned_to_nat(277u);
v___x_2238_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_2239_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_2240_ = l_mkPanicMessageWithDecl(v___x_2239_, v___x_2238_, v___x_2237_, v___x_2236_, v___x_2235_);
return v___x_2240_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4(void){
_start:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2241_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_2242_ = lean_unsigned_to_nat(59u);
v___x_2243_ = lean_unsigned_to_nat(281u);
v___x_2244_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_2245_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_2246_ = l_mkPanicMessageWithDecl(v___x_2245_, v___x_2244_, v___x_2243_, v___x_2242_, v___x_2241_);
return v___x_2246_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2(void){
_start:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
v___x_2247_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_unboxResultIfNeeded___redArg___closed__2));
v___x_2248_ = lean_unsigned_to_nat(59u);
v___x_2249_ = lean_unsigned_to_nat(308u);
v___x_2250_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__0));
v___x_2251_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__0));
v___x_2252_ = l_mkPanicMessageWithDecl(v___x_2251_, v___x_2250_, v___x_2249_, v___x_2248_, v___x_2247_);
return v___x_2252_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(lean_object* v_code_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_){
_start:
{
switch(lean_ptr_tag(v_code_2253_))
{
case 0:
{
lean_object* v_decl_2261_; lean_object* v_k_2262_; 
v_decl_2261_ = lean_ctor_get(v_code_2253_, 0);
lean_inc_ref(v_decl_2261_);
v_k_2262_ = lean_ctor_get(v_code_2253_, 1);
lean_inc_ref(v_k_2262_);
return l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(v_code_2253_, v_decl_2261_, v_k_2262_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
}
case 2:
{
lean_object* v_decl_2265_; lean_object* v_k_2266_; lean_object* v_params_2267_; lean_object* v_value_2268_; uint8_t v___x_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; 
v_decl_2265_ = lean_ctor_get(v_code_2253_, 0);
v_k_2266_ = lean_ctor_get(v_code_2253_, 1);
v_params_2267_ = lean_ctor_get(v_decl_2265_, 2);
v_value_2268_ = lean_ctor_get(v_decl_2265_, 4);
v___x_2269_ = 1;
lean_inc_ref(v_value_2268_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_value_2268_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
if (v___y_2271_ == 0)
{
lean_object* v_currDeclResultType_2272_; lean_object* v___y_2273_; uint8_t v___y_2274_; 
v_currDeclResultType_2272_ = lean_ctor_get(v_a_2254_, 1);
lean_inc_ref(v_params_2267_);
lean_inc_ref(v_currDeclResultType_2272_);
lean_inc_ref(v_decl_2265_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2269_, v_decl_2265_, v_currDeclResultType_2272_, v_params_2267_, v___y_2270_, v_a_2257_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
if (v___y_2274_ == 0)
{
lean_object* v___y_2275_; uint8_t v___y_2276_; 
lean_inc_ref(v_k_2266_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2266_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
if (v___y_2276_ == 0)
{
size_t v___x_2277_; size_t v___x_2278_; uint8_t v___x_2279_; 
v___x_2277_ = lean_ptr_addr(v_k_2266_);
v___x_2278_ = lean_ptr_addr(v___y_2275_);
v___x_2279_ = lean_usize_dec_eq(v___x_2277_, v___x_2278_);
if (v___x_2279_ == 0)
{
lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2287_; 
v_isSharedCheck_2287_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2287_ == 0)
{
lean_object* v_unused_2288_; lean_object* v_unused_2289_; 
v_unused_2288_ = lean_ctor_get(v_code_2253_, 1);
lean_dec(v_unused_2288_);
v_unused_2289_ = lean_ctor_get(v_code_2253_, 0);
lean_dec(v_unused_2289_);
v___x_2281_ = v_code_2253_;
v_isShared_2282_ = v_isSharedCheck_2287_;
goto v_resetjp_2280_;
}
else
{
lean_dec(v_code_2253_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2287_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2284_; 
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 1, v___y_2275_);
lean_ctor_set(v___x_2281_, 0, v___y_2273_);
v___x_2284_ = v___x_2281_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v___y_2273_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v___y_2275_);
v___x_2284_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
uint8_t v_tag_2285_; 
v_tag_2285_ = 0;
struct lean_results_1 _res = {v___x_2284_, v_tag_2285_};
return _res;
}
}
}
else
{
size_t v___x_2290_; size_t v___x_2291_; uint8_t v___x_2292_; 
v___x_2290_ = lean_ptr_addr(v_decl_2265_);
v___x_2291_ = lean_ptr_addr(v___y_2273_);
v___x_2292_ = lean_usize_dec_eq(v___x_2290_, v___x_2291_);
if (v___x_2292_ == 0)
{
lean_object* v___x_2294_; uint8_t v_isShared_2295_; uint8_t v_isSharedCheck_2300_; 
v_isSharedCheck_2300_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2300_ == 0)
{
lean_object* v_unused_2301_; lean_object* v_unused_2302_; 
v_unused_2301_ = lean_ctor_get(v_code_2253_, 1);
lean_dec(v_unused_2301_);
v_unused_2302_ = lean_ctor_get(v_code_2253_, 0);
lean_dec(v_unused_2302_);
v___x_2294_ = v_code_2253_;
v_isShared_2295_ = v_isSharedCheck_2300_;
goto v_resetjp_2293_;
}
else
{
lean_dec(v_code_2253_);
v___x_2294_ = lean_box(0);
v_isShared_2295_ = v_isSharedCheck_2300_;
goto v_resetjp_2293_;
}
v_resetjp_2293_:
{
lean_object* v___x_2297_; 
if (v_isShared_2295_ == 0)
{
lean_ctor_set(v___x_2294_, 1, v___y_2275_);
lean_ctor_set(v___x_2294_, 0, v___y_2273_);
v___x_2297_ = v___x_2294_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v___y_2273_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v___y_2275_);
v___x_2297_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
uint8_t v_tag_2298_; 
v_tag_2298_ = 0;
struct lean_results_1 _res = {v___x_2297_, v_tag_2298_};
return _res;
}
}
}
else
{
uint8_t v_tag_2303_; 
lean_dec(v___y_2275_);
lean_dec(v___y_2273_);
v_tag_2303_ = 0;
struct lean_results_1 _res = {v_code_2253_, v_tag_2303_};
return _res;
}
}
}
else
{
lean_dec(v___y_2273_);
lean_dec_ref_known(v_code_2253_, 2);
struct lean_results_1 _res = {v___y_2275_, v___y_2276_};
return _res;
}
}
else
{
uint8_t v_tag_2304_; 
lean_dec_ref_known(v_code_2253_, 2);
v_tag_2304_ = 1;
struct lean_results_1 _res = {v___y_2273_, v_tag_2304_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2253_, 2);
struct lean_results_1 _res = {v___y_2270_, v___y_2271_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_2305_; lean_object* v_args_2306_; uint8_t v___x_2307_; lean_object* v___y_2308_; uint8_t v___y_2309_; 
v_fvarId_2305_ = lean_ctor_get(v_code_2253_, 0);
v_args_2306_ = lean_ctor_get(v_code_2253_, 1);
v___x_2307_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_2307_, v_fvarId_2305_, v_a_2257_);
v___y_2308_ = _res.v0;
v___y_2309_ = _res.v1;
}
if (v___y_2309_ == 0)
{
if (lean_obj_tag(v___y_2308_) == 1)
{
lean_object* v_val_2310_; lean_object* v_params_2311_; lean_object* v___f_2312_; lean_object* v___y_2313_; uint8_t v___y_2314_; 
v_val_2310_ = lean_ctor_get(v___y_2308_, 0);
lean_inc(v_val_2310_);
lean_dec_ref_known(v___y_2308_, 1);
v_params_2311_ = lean_ctor_get(v_val_2310_, 2);
lean_inc_ref(v_params_2311_);
lean_dec(v_val_2310_);
v___f_2312_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2312_, 0, v_params_2311_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2306_, v___f_2312_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2313_ = _res.v0;
v___y_2314_ = _res.v1;
}
if (v___y_2314_ == 0)
{
lean_object* v_fst_2315_; lean_object* v_snd_2316_; lean_object* v___y_2318_; uint8_t v___x_2321_; 
v_fst_2315_ = lean_ctor_get(v___y_2313_, 0);
lean_inc(v_fst_2315_);
v_snd_2316_ = lean_ctor_get(v___y_2313_, 1);
lean_inc(v_snd_2316_);
lean_dec(v___y_2313_);
v___x_2321_ = l_Lean_instBEqFVarId_beq(v_fvarId_2305_, v_fvarId_2305_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2323_; uint8_t v_isShared_2324_; uint8_t v_isSharedCheck_2328_; 
lean_inc(v_fvarId_2305_);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; lean_object* v_unused_2330_; 
v_unused_2329_ = lean_ctor_get(v_code_2253_, 1);
lean_dec(v_unused_2329_);
v_unused_2330_ = lean_ctor_get(v_code_2253_, 0);
lean_dec(v_unused_2330_);
v___x_2323_ = v_code_2253_;
v_isShared_2324_ = v_isSharedCheck_2328_;
goto v_resetjp_2322_;
}
else
{
lean_dec(v_code_2253_);
v___x_2323_ = lean_box(0);
v_isShared_2324_ = v_isSharedCheck_2328_;
goto v_resetjp_2322_;
}
v_resetjp_2322_:
{
lean_object* v___x_2326_; 
if (v_isShared_2324_ == 0)
{
lean_ctor_set(v___x_2323_, 1, v_fst_2315_);
v___x_2326_ = v___x_2323_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v_fvarId_2305_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_fst_2315_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
v___y_2318_ = v___x_2326_;
goto v___jp_2317_;
}
}
}
else
{
size_t v___x_2331_; size_t v___x_2332_; uint8_t v___x_2333_; 
v___x_2331_ = lean_ptr_addr(v_args_2306_);
v___x_2332_ = lean_ptr_addr(v_fst_2315_);
v___x_2333_ = lean_usize_dec_eq(v___x_2331_, v___x_2332_);
if (v___x_2333_ == 0)
{
lean_object* v___x_2335_; uint8_t v_isShared_2336_; uint8_t v_isSharedCheck_2340_; 
lean_inc(v_fvarId_2305_);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2340_ == 0)
{
lean_object* v_unused_2341_; lean_object* v_unused_2342_; 
v_unused_2341_ = lean_ctor_get(v_code_2253_, 1);
lean_dec(v_unused_2341_);
v_unused_2342_ = lean_ctor_get(v_code_2253_, 0);
lean_dec(v_unused_2342_);
v___x_2335_ = v_code_2253_;
v_isShared_2336_ = v_isSharedCheck_2340_;
goto v_resetjp_2334_;
}
else
{
lean_dec(v_code_2253_);
v___x_2335_ = lean_box(0);
v_isShared_2336_ = v_isSharedCheck_2340_;
goto v_resetjp_2334_;
}
v_resetjp_2334_:
{
lean_object* v___x_2338_; 
if (v_isShared_2336_ == 0)
{
lean_ctor_set(v___x_2335_, 1, v_fst_2315_);
v___x_2338_ = v___x_2335_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v_fvarId_2305_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_fst_2315_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
v___y_2318_ = v___x_2338_;
goto v___jp_2317_;
}
}
}
else
{
lean_dec(v_fst_2315_);
v___y_2318_ = v_code_2253_;
goto v___jp_2317_;
}
}
v___jp_2317_:
{
lean_object* v___x_2319_; uint8_t v_tag_2320_; 
v___x_2319_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2316_, v___y_2318_);
lean_dec(v_snd_2316_);
v_tag_2320_ = 0;
struct lean_results_1 _res = {v___x_2319_, v_tag_2320_};
return _res;
}
}
else
{
uint8_t v_tag_2343_; 
lean_dec_ref_known(v_code_2253_, 2);
v_tag_2343_ = 1;
struct lean_results_1 _res = {v___y_2313_, v_tag_2343_};
return _res;
}
}
else
{
lean_object* v___x_2344_; 
lean_dec(v___y_2308_);
lean_dec_ref_known(v_code_2253_, 2);
v___x_2344_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2344_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
}
}
else
{
uint8_t v_tag_2347_; 
lean_dec_ref_known(v_code_2253_, 2);
v_tag_2347_ = 1;
struct lean_results_1 _res = {v___y_2308_, v_tag_2347_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2348_; lean_object* v_typeName_2349_; lean_object* v_resultType_2350_; lean_object* v_discr_2351_; lean_object* v_alts_2352_; uint8_t v___x_2353_; lean_object* v___x_2354_; lean_object* v___y_2355_; uint8_t v___y_2356_; 
v_cases_2348_ = lean_ctor_get(v_code_2253_, 0);
v_typeName_2349_ = lean_ctor_get(v_cases_2348_, 0);
lean_inc(v_typeName_2349_);
v_resultType_2350_ = lean_ctor_get(v_cases_2348_, 1);
lean_inc_ref(v_resultType_2350_);
v_discr_2351_ = lean_ctor_get(v_cases_2348_, 2);
lean_inc(v_discr_2351_);
v_alts_2352_ = lean_ctor_get(v_cases_2348_, 3);
lean_inc_ref_n(v_alts_2352_, 2);
v___x_2353_ = 1;
v___x_2354_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(v___x_2354_, v_alts_2352_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2355_ = _res.v0;
v___y_2356_ = _res.v1;
}
if (v___y_2356_ == 0)
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; 
v___x_2357_ = lean_box(0);
lean_inc(v_typeName_2349_);
v___x_2358_ = l_Lean_mkConst(v_typeName_2349_, v___x_2357_);
lean_inc(v_discr_2351_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_discr_2351_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
uint8_t v___x_2361_; 
v___x_2361_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2359_, v___x_2358_);
if (v___x_2361_ == 0)
{
lean_object* v___y_2362_; uint8_t v___y_2363_; 
lean_inc_ref(v___x_2358_);
lean_inc(v_discr_2351_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_discr_2351_, v___y_2359_, v___x_2358_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v___x_2364_; lean_object* v___y_2365_; uint8_t v___y_2366_; 
v___x_2364_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2353_, v___x_2364_, v___x_2358_, v___y_2362_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2365_ = _res.v0;
v___y_2366_ = _res.v1;
}
if (v___y_2366_ == 0)
{
lean_object* v_fvarId_2367_; lean_object* v___y_2368_; uint8_t v___y_2369_; 
v_fvarId_2367_ = lean_ctor_get(v___y_2365_, 0);
lean_inc(v_fvarId_2367_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(v_typeName_2349_, v___y_2355_, v_alts_2352_, v_resultType_2350_, v_discr_2351_, v_code_2253_, v_fvarId_2367_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2368_ = _res.v0;
v___y_2369_ = _res.v1;
}
lean_dec(v_discr_2351_);
lean_dec_ref(v_resultType_2350_);
lean_dec_ref(v_alts_2352_);
if (v___y_2369_ == 0)
{
lean_object* v___x_2370_; uint8_t v_tag_2371_; 
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___y_2365_);
lean_ctor_set(v___x_2370_, 1, v___y_2368_);
v_tag_2371_ = 0;
struct lean_results_1 _res = {v___x_2370_, v_tag_2371_};
return _res;
}
else
{
lean_dec(v___y_2365_);
struct lean_results_1 _res = {v___y_2368_, v___y_2369_};
return _res;
}
}
else
{
uint8_t v_tag_2372_; 
lean_dec(v___y_2355_);
lean_dec_ref(v_alts_2352_);
lean_dec(v_discr_2351_);
lean_dec_ref(v_resultType_2350_);
lean_dec(v_typeName_2349_);
lean_dec_ref_known(v_code_2253_, 1);
v_tag_2372_ = 1;
struct lean_results_1 _res = {v___y_2365_, v_tag_2372_};
return _res;
}
}
else
{
uint8_t v_tag_2373_; 
lean_dec_ref(v___x_2358_);
lean_dec(v___y_2355_);
lean_dec_ref(v_alts_2352_);
lean_dec(v_discr_2351_);
lean_dec_ref(v_resultType_2350_);
lean_dec(v_typeName_2349_);
lean_dec_ref_known(v_code_2253_, 1);
v_tag_2373_ = 1;
struct lean_results_1 _res = {v___y_2362_, v_tag_2373_};
return _res;
}
}
else
{
lean_object* v___y_2374_; uint8_t v___y_2375_; 
lean_dec(v___y_2359_);
lean_dec_ref(v___x_2358_);
lean_inc(v_discr_2351_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__1(v_typeName_2349_, v___y_2355_, v_alts_2352_, v_resultType_2350_, v_discr_2351_, v_code_2253_, v_discr_2351_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2374_ = _res.v0;
v___y_2375_ = _res.v1;
}
lean_dec(v_discr_2351_);
lean_dec_ref(v_resultType_2350_);
lean_dec_ref(v_alts_2352_);
struct lean_results_1 _res = {v___y_2374_, v___y_2375_};
return _res;
}
}
else
{
uint8_t v_tag_2376_; 
lean_dec_ref(v___x_2358_);
lean_dec(v___y_2355_);
lean_dec_ref(v_alts_2352_);
lean_dec(v_discr_2351_);
lean_dec_ref(v_resultType_2350_);
lean_dec(v_typeName_2349_);
lean_dec_ref_known(v_code_2253_, 1);
v_tag_2376_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2376_};
return _res;
}
}
else
{
uint8_t v_tag_2377_; 
lean_dec_ref(v_alts_2352_);
lean_dec(v_discr_2351_);
lean_dec_ref(v_resultType_2350_);
lean_dec(v_typeName_2349_);
lean_dec_ref_known(v_code_2253_, 1);
v_tag_2377_ = 1;
struct lean_results_1 _res = {v___y_2355_, v_tag_2377_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_2378_; lean_object* v_currDeclResultType_2379_; lean_object* v___y_2380_; uint8_t v___y_2381_; 
v_fvarId_2378_ = lean_ctor_get(v_code_2253_, 0);
lean_inc_n(v_fvarId_2378_, 2);
v_currDeclResultType_2379_ = lean_ctor_get(v_a_2254_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_2378_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
uint8_t v___x_2382_; 
v___x_2382_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2380_, v_currDeclResultType_2379_);
if (v___x_2382_ == 0)
{
lean_object* v___y_2383_; uint8_t v___y_2384_; 
lean_inc_ref(v_currDeclResultType_2379_);
lean_inc(v_fvarId_2378_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_fvarId_2378_, v___y_2380_, v_currDeclResultType_2379_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
if (v___y_2384_ == 0)
{
uint8_t v___x_2385_; lean_object* v___x_2386_; lean_object* v___y_2387_; uint8_t v___y_2388_; 
v___x_2385_ = 1;
v___x_2386_ = lean_box(0);
lean_inc_ref(v_currDeclResultType_2379_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2385_, v___x_2386_, v_currDeclResultType_2379_, v___y_2383_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2387_ = _res.v0;
v___y_2388_ = _res.v1;
}
if (v___y_2388_ == 0)
{
lean_object* v_fvarId_2389_; lean_object* v___y_2390_; uint8_t v___y_2391_; 
v_fvarId_2389_ = lean_ctor_get(v___y_2387_, 0);
lean_inc(v_fvarId_2389_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(v_fvarId_2378_, v_code_2253_, v_fvarId_2389_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
lean_dec(v_fvarId_2378_);
if (v___y_2391_ == 0)
{
lean_object* v___x_2392_; uint8_t v_tag_2393_; 
v___x_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2392_, 0, v___y_2387_);
lean_ctor_set(v___x_2392_, 1, v___y_2390_);
v_tag_2393_ = 0;
struct lean_results_1 _res = {v___x_2392_, v_tag_2393_};
return _res;
}
else
{
lean_dec(v___y_2387_);
struct lean_results_1 _res = {v___y_2390_, v___y_2391_};
return _res;
}
}
else
{
uint8_t v_tag_2394_; 
lean_dec_ref_known(v_code_2253_, 1);
lean_dec(v_fvarId_2378_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2387_, v_tag_2394_};
return _res;
}
}
else
{
uint8_t v_tag_2395_; 
lean_dec_ref_known(v_code_2253_, 1);
lean_dec(v_fvarId_2378_);
v_tag_2395_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2395_};
return _res;
}
}
else
{
lean_object* v___y_2396_; uint8_t v___y_2397_; 
lean_dec(v___y_2380_);
lean_inc(v_fvarId_2378_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__2(v_fvarId_2378_, v_code_2253_, v_fvarId_2378_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2396_ = _res.v0;
v___y_2397_ = _res.v1;
}
lean_dec(v_fvarId_2378_);
struct lean_results_1 _res = {v___y_2396_, v___y_2397_};
return _res;
}
}
else
{
uint8_t v_tag_2398_; 
lean_dec_ref_known(v_code_2253_, 1);
lean_dec(v_fvarId_2378_);
v_tag_2398_ = 1;
struct lean_results_1 _res = {v___y_2380_, v_tag_2398_};
return _res;
}
}
case 6:
{
lean_object* v_type_2399_; lean_object* v_currDeclResultType_2400_; size_t v___x_2401_; size_t v___x_2402_; uint8_t v___x_2403_; 
v_type_2399_ = lean_ctor_get(v_code_2253_, 0);
v_currDeclResultType_2400_ = lean_ctor_get(v_a_2254_, 1);
v___x_2401_ = lean_ptr_addr(v_type_2399_);
v___x_2402_ = lean_ptr_addr(v_currDeclResultType_2400_);
v___x_2403_ = lean_usize_dec_eq(v___x_2401_, v___x_2402_);
if (v___x_2403_ == 0)
{
lean_object* v___x_2405_; uint8_t v_isShared_2406_; uint8_t v_isSharedCheck_2411_; 
v_isSharedCheck_2411_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2411_ == 0)
{
lean_object* v_unused_2412_; 
v_unused_2412_ = lean_ctor_get(v_code_2253_, 0);
lean_dec(v_unused_2412_);
v___x_2405_ = v_code_2253_;
v_isShared_2406_ = v_isSharedCheck_2411_;
goto v_resetjp_2404_;
}
else
{
lean_dec(v_code_2253_);
v___x_2405_ = lean_box(0);
v_isShared_2406_ = v_isSharedCheck_2411_;
goto v_resetjp_2404_;
}
v_resetjp_2404_:
{
lean_object* v___x_2408_; 
lean_inc_ref(v_currDeclResultType_2400_);
if (v_isShared_2406_ == 0)
{
lean_ctor_set(v___x_2405_, 0, v_currDeclResultType_2400_);
v___x_2408_ = v___x_2405_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2410_; 
v_reuseFailAlloc_2410_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2410_, 0, v_currDeclResultType_2400_);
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
else
{
uint8_t v_tag_2413_; 
v_tag_2413_ = 0;
struct lean_results_1 _res = {v_code_2253_, v_tag_2413_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_2414_; lean_object* v_i_2415_; lean_object* v_y_2416_; lean_object* v_k_2417_; lean_object* v___y_2418_; uint8_t v___y_2419_; 
v_fvarId_2414_ = lean_ctor_get(v_code_2253_, 0);
lean_inc(v_fvarId_2414_);
v_i_2415_ = lean_ctor_get(v_code_2253_, 1);
lean_inc(v_i_2415_);
v_y_2416_ = lean_ctor_get(v_code_2253_, 2);
lean_inc(v_y_2416_);
v_k_2417_ = lean_ctor_get(v_code_2253_, 3);
lean_inc_ref_n(v_k_2417_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2417_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2418_ = _res.v0;
v___y_2419_ = _res.v1;
}
if (v___y_2419_ == 0)
{
lean_object* v___x_2420_; lean_object* v___y_2421_; uint8_t v___y_2422_; 
v___x_2420_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_tryCorrectLetDeclType___closed__11);
lean_inc(v_y_2416_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_y_2416_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2421_ = _res.v0;
v___y_2422_ = _res.v1;
}
if (v___y_2422_ == 0)
{
uint8_t v___x_2423_; 
v___x_2423_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2421_, v___x_2420_);
if (v___x_2423_ == 0)
{
lean_object* v___y_2424_; uint8_t v___y_2425_; 
lean_inc(v_y_2416_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_y_2416_, v___y_2421_, v___x_2420_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2424_ = _res.v0;
v___y_2425_ = _res.v1;
}
if (v___y_2425_ == 0)
{
uint8_t v___x_2426_; lean_object* v___x_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; 
v___x_2426_ = 1;
v___x_2427_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2426_, v___x_2427_, v___x_2420_, v___y_2424_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
if (v___y_2429_ == 0)
{
lean_object* v_fvarId_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; 
v_fvarId_2430_ = lean_ctor_get(v___y_2428_, 0);
lean_inc(v_fvarId_2430_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(v_fvarId_2414_, v_i_2415_, v___y_2418_, v_y_2416_, v_k_2417_, v_code_2253_, v_fvarId_2430_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
lean_dec_ref(v_k_2417_);
lean_dec(v_y_2416_);
if (v___y_2432_ == 0)
{
lean_object* v___x_2433_; uint8_t v_tag_2434_; 
v___x_2433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___y_2428_);
lean_ctor_set(v___x_2433_, 1, v___y_2431_);
v_tag_2434_ = 0;
struct lean_results_1 _res = {v___x_2433_, v_tag_2434_};
return _res;
}
else
{
lean_dec(v___y_2428_);
struct lean_results_1 _res = {v___y_2431_, v___y_2432_};
return _res;
}
}
else
{
uint8_t v_tag_2435_; 
lean_dec(v___y_2418_);
lean_dec_ref(v_k_2417_);
lean_dec(v_y_2416_);
lean_dec(v_i_2415_);
lean_dec(v_fvarId_2414_);
lean_dec_ref_known(v_code_2253_, 4);
v_tag_2435_ = 1;
struct lean_results_1 _res = {v___y_2428_, v_tag_2435_};
return _res;
}
}
else
{
uint8_t v_tag_2436_; 
lean_dec(v___y_2418_);
lean_dec_ref(v_k_2417_);
lean_dec(v_y_2416_);
lean_dec(v_i_2415_);
lean_dec(v_fvarId_2414_);
lean_dec_ref_known(v_code_2253_, 4);
v_tag_2436_ = 1;
struct lean_results_1 _res = {v___y_2424_, v_tag_2436_};
return _res;
}
}
else
{
lean_object* v___y_2437_; uint8_t v___y_2438_; 
lean_dec(v___y_2421_);
lean_inc(v_y_2416_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__3(v_fvarId_2414_, v_i_2415_, v___y_2418_, v_y_2416_, v_k_2417_, v_code_2253_, v_y_2416_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2437_ = _res.v0;
v___y_2438_ = _res.v1;
}
lean_dec_ref(v_k_2417_);
lean_dec(v_y_2416_);
struct lean_results_1 _res = {v___y_2437_, v___y_2438_};
return _res;
}
}
else
{
uint8_t v_tag_2439_; 
lean_dec(v___y_2418_);
lean_dec_ref(v_k_2417_);
lean_dec(v_y_2416_);
lean_dec(v_i_2415_);
lean_dec(v_fvarId_2414_);
lean_dec_ref_known(v_code_2253_, 4);
v_tag_2439_ = 1;
struct lean_results_1 _res = {v___y_2421_, v_tag_2439_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2417_);
lean_dec(v_y_2416_);
lean_dec(v_i_2415_);
lean_dec(v_fvarId_2414_);
lean_dec_ref_known(v_code_2253_, 4);
struct lean_results_1 _res = {v___y_2418_, v___y_2419_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_2440_; lean_object* v_i_2441_; lean_object* v_offset_2442_; lean_object* v_y_2443_; lean_object* v_ty_2444_; lean_object* v_k_2445_; lean_object* v___y_2446_; uint8_t v___y_2447_; 
v_fvarId_2440_ = lean_ctor_get(v_code_2253_, 0);
lean_inc(v_fvarId_2440_);
v_i_2441_ = lean_ctor_get(v_code_2253_, 1);
lean_inc(v_i_2441_);
v_offset_2442_ = lean_ctor_get(v_code_2253_, 2);
lean_inc(v_offset_2442_);
v_y_2443_ = lean_ctor_get(v_code_2253_, 3);
lean_inc(v_y_2443_);
v_ty_2444_ = lean_ctor_get(v_code_2253_, 4);
lean_inc_ref(v_ty_2444_);
v_k_2445_ = lean_ctor_get(v_code_2253_, 5);
lean_inc_ref_n(v_k_2445_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2445_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2446_ = _res.v0;
v___y_2447_ = _res.v1;
}
if (v___y_2447_ == 0)
{
lean_object* v___y_2448_; uint8_t v___y_2449_; 
lean_inc(v_y_2443_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_y_2443_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2448_ = _res.v0;
v___y_2449_ = _res.v1;
}
if (v___y_2449_ == 0)
{
uint8_t v___x_2450_; 
v___x_2450_ = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_typesEqvForBoxing(v___y_2448_, v_ty_2444_);
if (v___x_2450_ == 0)
{
lean_object* v___y_2451_; uint8_t v___y_2452_; 
lean_inc_ref(v_ty_2444_);
lean_inc(v_y_2443_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_mkCast(v_y_2443_, v___y_2448_, v_ty_2444_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2451_ = _res.v0;
v___y_2452_ = _res.v1;
}
if (v___y_2452_ == 0)
{
uint8_t v___x_2453_; lean_object* v___x_2454_; lean_object* v___y_2455_; uint8_t v___y_2456_; 
v___x_2453_ = 1;
v___x_2454_ = lean_box(0);
lean_inc_ref(v_ty_2444_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2453_, v___x_2454_, v_ty_2444_, v___y_2451_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2455_ = _res.v0;
v___y_2456_ = _res.v1;
}
if (v___y_2456_ == 0)
{
lean_object* v_fvarId_2457_; lean_object* v___y_2458_; uint8_t v___y_2459_; 
v_fvarId_2457_ = lean_ctor_get(v___y_2455_, 0);
lean_inc(v_fvarId_2457_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(v_fvarId_2440_, v_i_2441_, v_offset_2442_, v_ty_2444_, v___y_2446_, v_y_2443_, v_k_2445_, v_code_2253_, v_fvarId_2457_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2458_ = _res.v0;
v___y_2459_ = _res.v1;
}
lean_dec_ref(v_k_2445_);
lean_dec(v_y_2443_);
if (v___y_2459_ == 0)
{
lean_object* v___x_2460_; uint8_t v_tag_2461_; 
v___x_2460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___y_2455_);
lean_ctor_set(v___x_2460_, 1, v___y_2458_);
v_tag_2461_ = 0;
struct lean_results_1 _res = {v___x_2460_, v_tag_2461_};
return _res;
}
else
{
lean_dec(v___y_2455_);
struct lean_results_1 _res = {v___y_2458_, v___y_2459_};
return _res;
}
}
else
{
uint8_t v_tag_2462_; 
lean_dec(v___y_2446_);
lean_dec_ref(v_k_2445_);
lean_dec_ref(v_ty_2444_);
lean_dec(v_y_2443_);
lean_dec(v_offset_2442_);
lean_dec(v_i_2441_);
lean_dec_ref_known(v_code_2253_, 6);
lean_dec(v_fvarId_2440_);
v_tag_2462_ = 1;
struct lean_results_1 _res = {v___y_2455_, v_tag_2462_};
return _res;
}
}
else
{
uint8_t v_tag_2463_; 
lean_dec(v___y_2446_);
lean_dec_ref(v_k_2445_);
lean_dec_ref(v_ty_2444_);
lean_dec(v_y_2443_);
lean_dec(v_offset_2442_);
lean_dec(v_i_2441_);
lean_dec_ref_known(v_code_2253_, 6);
lean_dec(v_fvarId_2440_);
v_tag_2463_ = 1;
struct lean_results_1 _res = {v___y_2451_, v_tag_2463_};
return _res;
}
}
else
{
lean_object* v___y_2464_; uint8_t v___y_2465_; 
lean_dec(v___y_2448_);
lean_inc(v_y_2443_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__4(v_fvarId_2440_, v_i_2441_, v_offset_2442_, v_ty_2444_, v___y_2446_, v_y_2443_, v_k_2445_, v_code_2253_, v_y_2443_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2464_ = _res.v0;
v___y_2465_ = _res.v1;
}
lean_dec_ref(v_k_2445_);
lean_dec(v_y_2443_);
struct lean_results_1 _res = {v___y_2464_, v___y_2465_};
return _res;
}
}
else
{
uint8_t v_tag_2466_; 
lean_dec(v___y_2446_);
lean_dec_ref(v_k_2445_);
lean_dec_ref(v_ty_2444_);
lean_dec(v_y_2443_);
lean_dec(v_offset_2442_);
lean_dec(v_i_2441_);
lean_dec_ref_known(v_code_2253_, 6);
lean_dec(v_fvarId_2440_);
v_tag_2466_ = 1;
struct lean_results_1 _res = {v___y_2448_, v_tag_2466_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2445_);
lean_dec_ref(v_ty_2444_);
lean_dec(v_y_2443_);
lean_dec(v_offset_2442_);
lean_dec(v_i_2441_);
lean_dec_ref_known(v_code_2253_, 6);
lean_dec(v_fvarId_2440_);
struct lean_results_1 _res = {v___y_2446_, v___y_2447_};
return _res;
}
}
case 14:
{
lean_object* v_results_2467_; lean_object* v_fn_2468_; lean_object* v_args_2469_; lean_object* v_k_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2495_; 
v_results_2467_ = lean_ctor_get(v_code_2253_, 0);
v_fn_2468_ = lean_ctor_get(v_code_2253_, 1);
v_args_2469_ = lean_ctor_get(v_code_2253_, 2);
v_k_2470_ = lean_ctor_get(v_code_2253_, 3);
v_isSharedCheck_2495_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2472_ = v_code_2253_;
v_isShared_2473_ = v_isSharedCheck_2495_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_k_2470_);
lean_inc(v_args_2469_);
lean_inc(v_fn_2468_);
lean_inc(v_results_2467_);
lean_dec(v_code_2253_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2495_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___y_2474_; uint8_t v___y_2475_; 
lean_inc(v_fn_2468_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_2468_, v_a_2259_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
if (lean_obj_tag(v___y_2474_) == 1)
{
lean_object* v_val_2476_; lean_object* v___y_2477_; uint8_t v___y_2478_; 
v_val_2476_ = lean_ctor_get(v___y_2474_, 0);
lean_inc(v_val_2476_);
lean_dec_ref_known(v___y_2474_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_k_2470_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
if (v___y_2478_ == 0)
{
lean_object* v_params_2479_; lean_object* v___f_2480_; lean_object* v___y_2481_; uint8_t v___y_2482_; 
v_params_2479_ = lean_ctor_get(v_val_2476_, 3);
lean_inc_ref(v_params_2479_);
lean_dec(v_val_2476_);
v___f_2480_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___lam__4___boxed), 2, 1);
lean_closure_set(v___f_2480_, 0, v_params_2479_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2469_, v___f_2480_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2481_ = _res.v0;
v___y_2482_ = _res.v1;
}
lean_dec_ref(v_args_2469_);
if (v___y_2482_ == 0)
{
lean_object* v_fst_2483_; lean_object* v_snd_2484_; lean_object* v___x_2486_; 
v_fst_2483_ = lean_ctor_get(v___y_2481_, 0);
lean_inc(v_fst_2483_);
v_snd_2484_ = lean_ctor_get(v___y_2481_, 1);
lean_inc(v_snd_2484_);
lean_dec(v___y_2481_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 3, v___y_2477_);
lean_ctor_set(v___x_2472_, 2, v_fst_2483_);
v___x_2486_ = v___x_2472_;
goto v_reusejp_2485_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_results_2467_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v_fn_2468_);
lean_ctor_set(v_reuseFailAlloc_2489_, 2, v_fst_2483_);
lean_ctor_set(v_reuseFailAlloc_2489_, 3, v___y_2477_);
v___x_2486_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2485_;
}
v_reusejp_2485_:
{
lean_object* v___x_2487_; uint8_t v_tag_2488_; 
v___x_2487_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2484_, v___x_2486_);
lean_dec(v_snd_2484_);
v_tag_2488_ = 0;
struct lean_results_1 _res = {v___x_2487_, v_tag_2488_};
return _res;
}
}
else
{
uint8_t v_tag_2490_; 
lean_dec(v___y_2477_);
lean_del_object(v___x_2472_);
lean_dec(v_fn_2468_);
lean_dec_ref(v_results_2467_);
v_tag_2490_ = 1;
struct lean_results_1 _res = {v___y_2481_, v_tag_2490_};
return _res;
}
}
else
{
lean_dec(v_val_2476_);
lean_del_object(v___x_2472_);
lean_dec_ref(v_args_2469_);
lean_dec(v_fn_2468_);
lean_dec_ref(v_results_2467_);
struct lean_results_1 _res = {v___y_2477_, v___y_2478_};
return _res;
}
}
else
{
lean_object* v___x_2491_; 
lean_dec(v___y_2474_);
lean_del_object(v___x_2472_);
lean_dec_ref(v_k_2470_);
lean_dec_ref(v_args_2469_);
lean_dec(v_fn_2468_);
lean_dec_ref(v_results_2467_);
v___x_2491_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__3);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2491_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
}
}
else
{
uint8_t v_tag_2494_; 
lean_del_object(v___x_2472_);
lean_dec_ref(v_k_2470_);
lean_dec_ref(v_args_2469_);
lean_dec(v_fn_2468_);
lean_dec_ref(v_results_2467_);
v_tag_2494_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2494_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2521_; 
v_args_2496_ = lean_ctor_get(v_code_2253_, 0);
v_isSharedCheck_2521_ = !lean_is_exclusive(v_code_2253_);
if (v_isSharedCheck_2521_ == 0)
{
v___x_2498_ = v_code_2253_;
v_isShared_2499_ = v_isSharedCheck_2521_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_args_2496_);
lean_dec(v_code_2253_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2521_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v_currDecl_2500_; lean_object* v___x_2501_; lean_object* v___y_2502_; uint8_t v___y_2503_; 
v_currDecl_2500_ = lean_ctor_get(v_a_2254_, 0);
v___x_2501_ = l_Lean_instInhabitedExpr;
lean_inc(v_currDecl_2500_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_currDecl_2500_, v_a_2259_);
v___y_2502_ = _res.v0;
v___y_2503_ = _res.v1;
}
if (v___y_2503_ == 0)
{
if (lean_obj_tag(v___y_2502_) == 1)
{
lean_object* v_val_2504_; lean_object* v___x_2505_; lean_object* v___f_2506_; lean_object* v___y_2507_; uint8_t v___y_2508_; 
v_val_2504_ = lean_ctor_get(v___y_2502_, 0);
lean_inc(v_val_2504_);
lean_dec_ref_known(v___y_2502_, 1);
v___x_2505_ = l_Lean_Compiler_LCNF_ResultLayout_types(v_val_2504_);
v___f_2506_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___lam__6___boxed), 3, 2);
lean_closure_set(v___f_2506_, 0, v___x_2501_);
lean_closure_set(v___f_2506_, 1, v___x_2505_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_castArgsIfNeededAux(v_args_2496_, v___f_2506_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
v___y_2507_ = _res.v0;
v___y_2508_ = _res.v1;
}
lean_dec_ref(v_args_2496_);
if (v___y_2508_ == 0)
{
lean_object* v_fst_2509_; lean_object* v_snd_2510_; lean_object* v___x_2512_; 
v_fst_2509_ = lean_ctor_get(v___y_2507_, 0);
lean_inc(v_fst_2509_);
v_snd_2510_ = lean_ctor_get(v___y_2507_, 1);
lean_inc(v_snd_2510_);
lean_dec(v___y_2507_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 0, v_fst_2509_);
v___x_2512_ = v___x_2498_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2515_; 
v_reuseFailAlloc_2515_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2515_, 0, v_fst_2509_);
v___x_2512_ = v_reuseFailAlloc_2515_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
lean_object* v___x_2513_; uint8_t v_tag_2514_; 
v___x_2513_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2510_, v___x_2512_);
lean_dec(v_snd_2510_);
v_tag_2514_ = 0;
struct lean_results_1 _res = {v___x_2513_, v_tag_2514_};
return _res;
}
}
else
{
uint8_t v_tag_2516_; 
lean_del_object(v___x_2498_);
v_tag_2516_ = 1;
struct lean_results_1 _res = {v___y_2507_, v_tag_2516_};
return _res;
}
}
else
{
lean_object* v___x_2517_; 
lean_dec(v___y_2502_);
lean_del_object(v___x_2498_);
lean_dec_ref(v_args_2496_);
v___x_2517_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__4);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2517_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
}
}
else
{
uint8_t v_tag_2520_; 
lean_del_object(v___x_2498_);
lean_dec_ref(v_args_2496_);
v_tag_2520_ = 1;
struct lean_results_1 _res = {v___y_2502_, v_tag_2520_};
return _res;
}
}
}
default: 
{
lean_object* v___x_2522_; 
lean_dec_ref(v_code_2253_);
v___x_2522_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___closed__2);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet_spec__0(v___x_2522_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___boxed(lean_object* v_code_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_){
_start:
{
lean_object* v_res_2533_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_code_2525_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_);
v_res_2533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2533_, 0, _res.v0);
}
lean_dec(v_a_2531_);
lean_dec_ref(v_a_2530_);
lean_dec(v_a_2529_);
lean_dec_ref(v_a_2528_);
lean_dec(v_a_2527_);
lean_dec_ref(v_a_2526_);
return v_res_2533_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(lean_object* v_i_2534_, lean_object* v_as_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_){
_start:
{
lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2543_ = lean_array_get_size(v_as_2535_);
v___x_2544_ = lean_nat_dec_lt(v_i_2534_, v___x_2543_);
if (v___x_2544_ == 0)
{
uint8_t v_tag_2545_; 
lean_dec(v_i_2534_);
v_tag_2545_ = 0;
struct lean_results_1 _res = {v_as_2535_, v_tag_2545_};
return _res;
}
else
{
lean_object* v___f_2546_; lean_object* v_a_2547_; lean_object* v___y_2548_; uint8_t v___y_2549_; 
v___f_2546_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing___boxed), 8, 0);
v_a_2547_ = lean_array_fget_borrowed(v_as_2535_, v_i_2534_);
lean_inc(v_a_2547_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(v_a_2547_, v___f_2546_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_);
v___y_2548_ = _res.v0;
v___y_2549_ = _res.v1;
}
if (v___y_2549_ == 0)
{
size_t v___x_2550_; size_t v___x_2551_; uint8_t v___x_2552_; 
v___x_2550_ = lean_ptr_addr(v_a_2547_);
v___x_2551_ = lean_ptr_addr(v___y_2548_);
v___x_2552_ = lean_usize_dec_eq(v___x_2550_, v___x_2551_);
if (v___x_2552_ == 0)
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2553_ = lean_unsigned_to_nat(1u);
v___x_2554_ = lean_nat_add(v_i_2534_, v___x_2553_);
v___x_2555_ = lean_array_fset(v_as_2535_, v_i_2534_, v___y_2548_);
lean_dec(v_i_2534_);
v_i_2534_ = v___x_2554_;
v_as_2535_ = v___x_2555_;
goto _start;
}
else
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
lean_dec(v___y_2548_);
v___x_2558_ = lean_unsigned_to_nat(1u);
v___x_2559_ = lean_nat_add(v_i_2534_, v___x_2558_);
lean_dec(v_i_2534_);
v_i_2534_ = v___x_2559_;
goto _start;
}
}
else
{
uint8_t v_tag_2562_; 
lean_dec_ref(v_as_2535_);
lean_dec(v_i_2534_);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___y_2548_, v_tag_2562_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3___boxed(lean_object* v_i_2563_, lean_object* v_as_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_){
_start:
{
lean_object* v_res_2572_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__3(v_i_2563_, v_as_2564_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_);
v_res_2572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2572_, 0, _res.v0);
}
lean_dec(v___y_2570_);
lean_dec_ref(v___y_2569_);
lean_dec(v___y_2568_);
lean_dec_ref(v___y_2567_);
lean_dec(v___y_2566_);
lean_dec_ref(v___y_2565_);
return v_res_2572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet___boxed(lean_object* v_code_2573_, lean_object* v_decl_2574_, lean_object* v_k_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_){
_start:
{
lean_object* v_res_2583_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_visitLet(v_code_2573_, v_decl_2574_, v_k_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
v_res_2583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2583_, 0, _res.v0);
}
lean_dec(v_a_2581_);
lean_dec_ref(v_a_2580_);
lean_dec(v_a_2579_);
lean_dec_ref(v_a_2578_);
lean_dec(v_a_2577_);
lean_dec_ref(v_a_2576_);
return v_res_2583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2(uint8_t v_pu_2584_, lean_object* v_alt_2585_, lean_object* v_f_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___redArg(v_alt_2585_, v_f_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2___boxed(lean_object* v_pu_2596_, lean_object* v_alt_2597_, lean_object* v_f_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_){
_start:
{
uint8_t v_pu_boxed_2606_; lean_object* v_res_2607_; 
v_pu_boxed_2606_ = lean_unbox(v_pu_2596_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing_spec__2(v_pu_boxed_2606_, v_alt_2597_, v_f_2598_, v___y_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_);
v_res_2607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2607_, 0, _res.v0);
}
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
lean_dec(v___y_2602_);
lean_dec_ref(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
return v_res_2607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(lean_object* v_as_2611_, size_t v_i_2612_, size_t v_stop_2613_, lean_object* v_b_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
lean_object* v_a_2621_; uint8_t v___x_2626_; 
v___x_2626_ = lean_usize_dec_eq(v_i_2612_, v_stop_2613_);
if (v___x_2626_ == 0)
{
lean_object* v___x_2627_; lean_object* v_value_2628_; 
v___x_2627_ = lean_array_uget(v_as_2611_, v_i_2612_);
v_value_2628_ = lean_ctor_get(v___x_2627_, 1);
lean_inc_ref(v_value_2628_);
if (lean_ptr_tag(v_value_2628_) == 0)
{
lean_object* v_toSignature_2629_; uint8_t v_recursive_2630_; lean_object* v_inlineAttr_x3f_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2662_; 
v_toSignature_2629_ = lean_ctor_get(v___x_2627_, 0);
v_recursive_2630_ = lean_ctor_get_uint8(v___x_2627_, sizeof(void*)*3);
v_inlineAttr_x3f_2631_ = lean_ctor_get(v___x_2627_, 2);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2662_ == 0)
{
lean_object* v_unused_2663_; 
v_unused_2663_ = lean_ctor_get(v___x_2627_, 1);
lean_dec(v_unused_2663_);
v___x_2633_ = v___x_2627_;
v_isShared_2634_ = v_isSharedCheck_2662_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_inlineAttr_x3f_2631_);
lean_inc(v_toSignature_2629_);
lean_dec(v___x_2627_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2662_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v_code_2635_; lean_object* v___x_2637_; uint8_t v_isShared_2638_; uint8_t v_isSharedCheck_2661_; 
v_code_2635_ = lean_ctor_get(v_value_2628_, 0);
v_isSharedCheck_2661_ = !lean_is_exclusive(v_value_2628_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2637_ = v_value_2628_;
v_isShared_2638_ = v_isSharedCheck_2661_;
goto v_resetjp_2636_;
}
else
{
lean_inc(v_code_2635_);
lean_dec(v_value_2628_);
v___x_2637_ = lean_box(0);
v_isShared_2638_ = v_isSharedCheck_2661_;
goto v_resetjp_2636_;
}
v_resetjp_2636_:
{
lean_object* v_name_2639_; lean_object* v_type_2640_; lean_object* v_s_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___y_2644_; uint8_t v___y_2645_; 
v_name_2639_ = lean_ctor_get(v_toSignature_2629_, 0);
v_type_2640_ = lean_ctor_get(v_toSignature_2629_, 2);
lean_inc_ref(v_type_2640_);
lean_inc(v_name_2639_);
v_s_2641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_2641_, 0, v_name_2639_);
lean_ctor_set(v_s_2641_, 1, v_type_2640_);
v___x_2642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___closed__0));
v___x_2643_ = lean_st_mk_ref(v___x_2642_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_Code_explicitBoxing(v_code_2635_, v_s_2641_, v___x_2643_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_);
v___y_2644_ = _res.v0;
v___y_2645_ = _res.v1;
}
lean_dec_ref_known(v_s_2641_, 2);
if (v___y_2645_ == 0)
{
lean_object* v___x_2646_; lean_object* v_auxDecls_2647_; lean_object* v___x_2648_; uint8_t v___x_2649_; lean_object* v___x_2651_; 
v___x_2646_ = lean_st_ref_get(v___x_2643_);
lean_dec(v___x_2643_);
v_auxDecls_2647_ = lean_ctor_get(v___x_2646_, 0);
lean_inc_ref(v_auxDecls_2647_);
lean_dec(v___x_2646_);
v___x_2648_ = l_Array_append___redArg(v_b_2614_, v_auxDecls_2647_);
lean_dec_ref(v_auxDecls_2647_);
v___x_2649_ = 1;
if (v_isShared_2638_ == 0)
{
lean_ctor_set(v___x_2637_, 0, v___y_2644_);
v___x_2651_ = v___x_2637_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___y_2644_);
v___x_2651_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
lean_object* v___x_2653_; 
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 1, v___x_2651_);
v___x_2653_ = v___x_2633_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_toSignature_2629_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v___x_2651_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_inlineAttr_x3f_2631_);
lean_ctor_set_uint8(v_reuseFailAlloc_2658_, sizeof(void*)*3, v_recursive_2630_);
v___x_2653_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
lean_object* v___y_2654_; uint8_t v___y_2655_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadVars(v___x_2649_, v___x_2653_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_);
v___y_2654_ = _res.v0;
v___y_2655_ = _res.v1;
}
if (v___y_2655_ == 0)
{
lean_object* v___x_2656_; 
v___x_2656_ = lean_array_push(v___x_2648_, v___y_2654_);
v_a_2621_ = v___x_2656_;
goto v___jp_2620_;
}
else
{
uint8_t v_tag_2657_; 
lean_dec_ref(v___x_2648_);
v_tag_2657_ = 1;
struct lean_results_1 _res = {v___y_2654_, v_tag_2657_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2660_; 
lean_dec(v___x_2643_);
lean_del_object(v___x_2637_);
lean_del_object(v___x_2633_);
lean_dec(v_inlineAttr_x3f_2631_);
lean_dec_ref(v_toSignature_2629_);
lean_dec_ref(v_b_2614_);
v_tag_2660_ = 1;
struct lean_results_1 _res = {v___y_2644_, v_tag_2660_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2664_; 
lean_dec_ref_known(v_value_2628_, 1);
v___x_2664_ = lean_array_push(v_b_2614_, v___x_2627_);
v_a_2621_ = v___x_2664_;
goto v___jp_2620_;
}
}
else
{
uint8_t v_tag_2665_; 
v_tag_2665_ = 0;
struct lean_results_1 _res = {v_b_2614_, v_tag_2665_};
return _res;
}
v___jp_2620_:
{
size_t v___x_2622_; size_t v___x_2623_; 
v___x_2622_ = ((size_t)1ULL);
v___x_2623_ = lean_usize_add(v_i_2612_, v___x_2622_);
v_i_2612_ = v___x_2623_;
v_b_2614_ = v_a_2621_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0___boxed(lean_object* v_as_2666_, lean_object* v_i_2667_, lean_object* v_stop_2668_, lean_object* v_b_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
size_t v_i_boxed_2675_; size_t v_stop_boxed_2676_; lean_object* v_res_2677_; 
v_i_boxed_2675_ = lean_unbox_usize(v_i_2667_);
lean_dec(v_i_2667_);
v_stop_boxed_2676_ = lean_unbox_usize(v_stop_2668_);
lean_dec(v_stop_2668_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(v_as_2666_, v_i_boxed_2675_, v_stop_boxed_2676_, v_b_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v_res_2677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2677_, 0, _res.v0);
}
lean_dec(v___y_2673_);
lean_dec_ref(v___y_2672_);
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
lean_dec_ref(v_as_2666_);
return v_res_2677_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run(lean_object* v_decls_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_){
_start:
{
lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; uint8_t v___x_2687_; 
v___x_2684_ = lean_unsigned_to_nat(0u);
v___x_2685_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Compiler_LCNF_addBoxedVersions_spec__0___closed__0));
v___x_2686_ = lean_array_get_size(v_decls_2678_);
v___x_2687_ = lean_nat_dec_lt(v___x_2684_, v___x_2686_);
if (v___x_2687_ == 0)
{
return l_Lean_Compiler_LCNF_addBoxedVersions(v___x_2685_, v_a_2679_, v_a_2680_, v_a_2681_, v_a_2682_);
}
else
{
size_t v___x_2690_; size_t v___x_2691_; lean_object* v___y_2692_; uint8_t v___y_2693_; 
v___x_2690_ = ((size_t)0ULL);
v___x_2691_ = lean_usize_of_nat(v___x_2686_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run_spec__0(v_decls_2678_, v___x_2690_, v___x_2691_, v___x_2685_, v_a_2679_, v_a_2680_, v_a_2681_, v_a_2682_);
v___y_2692_ = _res.v0;
v___y_2693_ = _res.v1;
}
if (v___y_2693_ == 0)
{
return l_Lean_Compiler_LCNF_addBoxedVersions(v___y_2692_, v_a_2679_, v_a_2680_, v_a_2681_, v_a_2682_);
}
else
{
struct lean_results_1 _res = {v___y_2692_, v___y_2693_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run___boxed(lean_object* v_decls_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_){
_start:
{
lean_object* v_res_2702_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run(v_decls_2696_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_);
v_res_2702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2702_, 0, _res.v0);
}
lean_dec(v_a_2700_);
lean_dec_ref(v_a_2699_);
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
lean_dec_ref(v_decls_2696_);
return v_res_2702_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2784_; uint8_t v___x_2785_; lean_object* v___x_2786_; 
v___x_2784_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_));
v___x_2785_ = 1;
v___x_2786_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2784_, v___x_2785_, v___x_2786_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2____boxed(lean_object* v_a_2789_){
_start:
{
lean_object* v_res_2790_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitBoxing_654907530____hygCtx___hyg_2_();
v_res_2790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2790_, 0, _res.v0);
}
return v_res_2790_;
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
