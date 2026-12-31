// Lean compiler output
// Module: Lean.Compiler.LCNF.ElimDead
// Imports: public import Lean.Compiler.LCNF.PassManager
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
size_t lean_ptr_addr(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_LetValue_safeToElim(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_LetValue_safeToElim___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadVars___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadVars___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadVars(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_elimDeadVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elimDeadVars"};
static const lean_object* l_Lean_Compiler_LCNF_elimDeadVars___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_elimDeadVars___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_elimDeadVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_elimDeadVars___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 0, 81, 239, 85, 207, 93, 43)}};
static const lean_object* l_Lean_Compiler_LCNF_elimDeadVars___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_elimDeadVars___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_elimDeadVars(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_elimDeadVars___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_elimDeadVars___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 243, 129, 181, 154, 70, 99, 130)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ElimDead"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(229, 82, 16, 255, 163, 142, 141, 196)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(48, 8, 203, 14, 95, 80, 254, 83)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(137, 234, 121, 60, 250, 43, 214, 104)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(23, 227, 118, 194, 153, 141, 66, 82)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 98, 178, 120, 48, 202, 193, 105)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(175, 72, 106, 172, 157, 167, 211, 99)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(154, 254, 227, 186, 107, 229, 199, 236)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(59, 208, 60, 24, 36, 96, 26, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(125, 167, 57, 206, 2, 48, 8, 63)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 61, 197, 124, 13, 119, 183, 129)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 167, 154, 33, 100, 235, 233, 237)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)(((size_t)(792928910) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(49, 145, 23, 34, 28, 29, 91, 149)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(82, 85, 234, 87, 122, 159, 213, 105)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 221, 1, 151, 193, 161, 193, 61)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(79, 252, 64, 212, 189, 9, 17, 216)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(lean_object* v_s_1_, lean_object* v_arg_2_){
_start:
{
if (lean_obj_tag(v_arg_2_) == 1)
{
lean_object* v_fvarId_3_; lean_object* v___x_4_; 
v_fvarId_3_ = lean_ctor_get(v_arg_2_, 0);
lean_inc(v_fvarId_3_);
lean_dec_ref_known(v_arg_2_, 1);
v___x_4_ = l_Lean_FVarIdSet_insert(v_s_1_, v_fvarId_3_);
return v___x_4_;
}
else
{
lean_dec(v_arg_2_);
return v_s_1_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg(uint8_t v_pu_5_, lean_object* v_s_6_, lean_object* v_arg_7_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(v_s_6_, v_arg_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___boxed(lean_object* v_pu_9_, lean_object* v_s_10_, lean_object* v_arg_11_){
_start:
{
uint8_t v_pu_boxed_12_; lean_object* v_res_13_; 
v_pu_boxed_12_ = lean_unbox(v_pu_9_);
v_res_13_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg(v_pu_boxed_12_, v_s_10_, v_arg_11_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg(lean_object* v_as_14_, size_t v_i_15_, size_t v_stop_16_, lean_object* v_b_17_){
_start:
{
uint8_t v___x_18_; 
v___x_18_ = lean_usize_dec_eq(v_i_15_, v_stop_16_);
if (v___x_18_ == 0)
{
lean_object* v___x_19_; lean_object* v___x_20_; size_t v___x_21_; size_t v___x_22_; 
v___x_19_ = lean_array_uget_borrowed(v_as_14_, v_i_15_);
lean_inc(v___x_19_);
v___x_20_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(v_b_17_, v___x_19_);
v___x_21_ = ((size_t)1ULL);
v___x_22_ = lean_usize_add(v_i_15_, v___x_21_);
v_i_15_ = v___x_22_;
v_b_17_ = v___x_20_;
goto _start;
}
else
{
return v_b_17_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg___boxed(lean_object* v_as_24_, lean_object* v_i_25_, lean_object* v_stop_26_, lean_object* v_b_27_){
_start:
{
size_t v_i_boxed_28_; size_t v_stop_boxed_29_; lean_object* v_res_30_; 
v_i_boxed_28_ = lean_unbox_usize(v_i_25_);
lean_dec(v_i_25_);
v_stop_boxed_29_ = lean_unbox_usize(v_stop_26_);
lean_dec(v_stop_26_);
v_res_30_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg(v_as_24_, v_i_boxed_28_, v_stop_boxed_29_, v_b_27_);
lean_dec_ref(v_as_24_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(uint8_t v_pu_31_, lean_object* v_s_32_, lean_object* v_args_33_){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; uint8_t v___x_36_; 
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = lean_array_get_size(v_args_33_);
v___x_36_ = lean_nat_dec_lt(v___x_34_, v___x_35_);
if (v___x_36_ == 0)
{
return v_s_32_;
}
else
{
size_t v___x_37_; size_t v___x_38_; lean_object* v___x_39_; 
v___x_37_ = ((size_t)0ULL);
v___x_38_ = lean_usize_of_nat(v___x_35_);
v___x_39_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg(v_args_33_, v___x_37_, v___x_38_, v_s_32_);
return v___x_39_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs___boxed(lean_object* v_pu_40_, lean_object* v_s_41_, lean_object* v_args_42_){
_start:
{
uint8_t v_pu_boxed_43_; lean_object* v_res_44_; 
v_pu_boxed_43_ = lean_unbox(v_pu_40_);
v_res_44_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_boxed_43_, v_s_41_, v_args_42_);
lean_dec_ref(v_args_42_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0(uint8_t v_pu_45_, lean_object* v_as_46_, size_t v_i_47_, size_t v_stop_48_, lean_object* v_b_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___redArg(v_as_46_, v_i_47_, v_stop_48_, v_b_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0___boxed(lean_object* v_pu_51_, lean_object* v_as_52_, lean_object* v_i_53_, lean_object* v_stop_54_, lean_object* v_b_55_){
_start:
{
uint8_t v_pu_boxed_56_; size_t v_i_boxed_57_; size_t v_stop_boxed_58_; lean_object* v_res_59_; 
v_pu_boxed_56_ = lean_unbox(v_pu_51_);
v_i_boxed_57_ = lean_unbox_usize(v_i_53_);
lean_dec(v_i_53_);
v_stop_boxed_58_ = lean_unbox_usize(v_stop_54_);
lean_dec(v_stop_54_);
v_res_59_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs_spec__0(v_pu_boxed_56_, v_as_52_, v_i_boxed_57_, v_stop_boxed_58_, v_b_55_);
lean_dec_ref(v_as_52_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue(uint8_t v_pu_60_, lean_object* v_s_61_, lean_object* v_e_62_){
_start:
{
switch(lean_obj_tag(v_e_62_))
{
case 2:
{
lean_object* v_struct_63_; lean_object* v___x_64_; 
v_struct_63_ = lean_ctor_get(v_e_62_, 2);
lean_inc(v_struct_63_);
lean_dec_ref_known(v_e_62_, 3);
v___x_64_ = l_Lean_FVarIdSet_insert(v_s_61_, v_struct_63_);
return v___x_64_;
}
case 3:
{
lean_object* v_args_65_; lean_object* v___x_66_; 
v_args_65_ = lean_ctor_get(v_e_62_, 2);
lean_inc_ref(v_args_65_);
lean_dec_ref_known(v_e_62_, 3);
v___x_66_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_60_, v_s_61_, v_args_65_);
lean_dec_ref(v_args_65_);
return v___x_66_;
}
case 4:
{
lean_object* v_fvarId_67_; lean_object* v_args_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v_fvarId_67_ = lean_ctor_get(v_e_62_, 0);
lean_inc(v_fvarId_67_);
v_args_68_ = lean_ctor_get(v_e_62_, 1);
lean_inc_ref(v_args_68_);
lean_dec_ref_known(v_e_62_, 2);
v___x_69_ = l_Lean_FVarIdSet_insert(v_s_61_, v_fvarId_67_);
v___x_70_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_60_, v___x_69_, v_args_68_);
lean_dec_ref(v_args_68_);
return v___x_70_;
}
case 5:
{
lean_object* v_args_71_; lean_object* v___x_72_; 
v_args_71_ = lean_ctor_get(v_e_62_, 1);
lean_inc_ref(v_args_71_);
lean_dec_ref_known(v_e_62_, 2);
v___x_72_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_60_, v_s_61_, v_args_71_);
lean_dec_ref(v_args_71_);
return v___x_72_;
}
case 6:
{
lean_object* v_var_73_; lean_object* v___x_74_; 
v_var_73_ = lean_ctor_get(v_e_62_, 1);
lean_inc(v_var_73_);
lean_dec_ref_known(v_e_62_, 2);
v___x_74_ = l_Lean_FVarIdSet_insert(v_s_61_, v_var_73_);
return v___x_74_;
}
case 7:
{
lean_object* v_var_75_; lean_object* v___x_76_; 
v_var_75_ = lean_ctor_get(v_e_62_, 1);
lean_inc(v_var_75_);
lean_dec_ref_known(v_e_62_, 2);
v___x_76_ = l_Lean_FVarIdSet_insert(v_s_61_, v_var_75_);
return v___x_76_;
}
case 8:
{
lean_object* v_var_77_; lean_object* v___x_78_; 
v_var_77_ = lean_ctor_get(v_e_62_, 2);
lean_inc(v_var_77_);
lean_dec_ref_known(v_e_62_, 3);
v___x_78_ = l_Lean_FVarIdSet_insert(v_s_61_, v_var_77_);
return v___x_78_;
}
case 9:
{
lean_object* v_args_79_; lean_object* v___x_80_; 
v_args_79_ = lean_ctor_get(v_e_62_, 1);
lean_inc_ref(v_args_79_);
lean_dec_ref_known(v_e_62_, 2);
v___x_80_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_60_, v_s_61_, v_args_79_);
lean_dec_ref(v_args_79_);
return v___x_80_;
}
case 10:
{
lean_object* v_args_81_; lean_object* v___x_82_; 
v_args_81_ = lean_ctor_get(v_e_62_, 1);
lean_inc_ref(v_args_81_);
lean_dec_ref_known(v_e_62_, 2);
v___x_82_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_60_, v_s_61_, v_args_81_);
lean_dec_ref(v_args_81_);
return v___x_82_;
}
case 11:
{
lean_object* v_var_83_; lean_object* v___x_84_; 
v_var_83_ = lean_ctor_get(v_e_62_, 1);
lean_inc(v_var_83_);
lean_dec_ref_known(v_e_62_, 2);
v___x_84_ = l_Lean_FVarIdSet_insert(v_s_61_, v_var_83_);
return v___x_84_;
}
case 12:
{
lean_object* v_var_85_; lean_object* v_args_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v_var_85_ = lean_ctor_get(v_e_62_, 0);
lean_inc(v_var_85_);
v_args_86_ = lean_ctor_get(v_e_62_, 2);
lean_inc_ref(v_args_86_);
lean_dec_ref_known(v_e_62_, 3);
v___x_87_ = l_Lean_FVarIdSet_insert(v_s_61_, v_var_85_);
v___x_88_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArgs(v_pu_60_, v___x_87_, v_args_86_);
lean_dec_ref(v_args_86_);
return v___x_88_;
}
case 13:
{
lean_object* v_fvarId_89_; lean_object* v___x_90_; 
v_fvarId_89_ = lean_ctor_get(v_e_62_, 1);
lean_inc(v_fvarId_89_);
lean_dec_ref_known(v_e_62_, 2);
v___x_90_ = l_Lean_FVarIdSet_insert(v_s_61_, v_fvarId_89_);
return v___x_90_;
}
case 14:
{
lean_object* v_fvarId_91_; lean_object* v___x_92_; 
v_fvarId_91_ = lean_ctor_get(v_e_62_, 0);
lean_inc(v_fvarId_91_);
lean_dec_ref_known(v_e_62_, 1);
v___x_92_ = l_Lean_FVarIdSet_insert(v_s_61_, v_fvarId_91_);
return v___x_92_;
}
case 15:
{
lean_object* v_fvarId_93_; lean_object* v___x_94_; 
v_fvarId_93_ = lean_ctor_get(v_e_62_, 0);
lean_inc(v_fvarId_93_);
lean_dec_ref_known(v_e_62_, 1);
v___x_94_ = l_Lean_FVarIdSet_insert(v_s_61_, v_fvarId_93_);
return v___x_94_;
}
default: 
{
lean_dec(v_e_62_);
return v_s_61_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue___boxed(lean_object* v_pu_95_, lean_object* v_s_96_, lean_object* v_e_97_){
_start:
{
uint8_t v_pu_boxed_98_; lean_object* v_res_99_; 
v_pu_boxed_98_ = lean_unbox(v_pu_95_);
v_res_99_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue(v_pu_boxed_98_, v_s_96_, v_e_97_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___redArg(lean_object* v_arg_100_, lean_object* v_a_101_){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v_tag_107_; 
v___x_103_ = lean_st_ref_take(v_a_101_);
v___x_104_ = lean_box(0);
v___x_105_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(v___x_103_, v_arg_100_);
v___x_106_ = lean_st_ref_put(v_a_101_, v___x_105_);
v_tag_107_ = 0;
struct lean_results_1 _res = {v___x_104_, v_tag_107_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___redArg___boxed(lean_object* v_arg_108_, lean_object* v_a_109_, lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___redArg(v_arg_108_, v_a_109_);
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
lean_dec(v_a_109_);
return v_res_111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM(uint8_t v_pu_112_, lean_object* v_arg_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
v___x_120_ = lean_st_ref_take(v_a_114_);
v___x_121_ = lean_box(0);
v___x_122_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(v___x_120_, v_arg_113_);
v___x_123_ = lean_st_ref_put(v_a_114_, v___x_122_);
v_tag_124_ = 0;
struct lean_results_1 _res = {v___x_121_, v_tag_124_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM___boxed(lean_object* v_pu_125_, lean_object* v_arg_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_){
_start:
{
uint8_t v_pu_boxed_133_; lean_object* v_res_134_; 
v_pu_boxed_133_ = lean_unbox(v_pu_125_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectArgM(v_pu_boxed_133_, v_arg_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v_a_131_);
lean_dec_ref(v_a_130_);
lean_dec(v_a_129_);
lean_dec_ref(v_a_128_);
lean_dec(v_a_127_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___redArg(uint8_t v_pu_135_, lean_object* v_e_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v_tag_143_; 
v___x_139_ = lean_st_ref_take(v_a_137_);
v___x_140_ = lean_box(0);
v___x_141_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue(v_pu_135_, v___x_139_, v_e_136_);
v___x_142_ = lean_st_ref_put(v_a_137_, v___x_141_);
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_140_, v_tag_143_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___redArg___boxed(lean_object* v_pu_144_, lean_object* v_e_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
uint8_t v_pu_boxed_148_; lean_object* v_res_149_; 
v_pu_boxed_148_ = lean_unbox(v_pu_144_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___redArg(v_pu_boxed_148_, v_e_145_, v_a_146_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v_a_146_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM(uint8_t v_pu_150_, lean_object* v_e_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v_tag_162_; 
v___x_158_ = lean_st_ref_take(v_a_152_);
v___x_159_ = lean_box(0);
v___x_160_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue(v_pu_150_, v___x_158_, v_e_151_);
v___x_161_ = lean_st_ref_put(v_a_152_, v___x_160_);
v_tag_162_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_162_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM___boxed(lean_object* v_pu_163_, lean_object* v_e_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_){
_start:
{
uint8_t v_pu_boxed_171_; lean_object* v_res_172_; 
v_pu_boxed_171_ = lean_unbox(v_pu_163_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLetValueM(v_pu_boxed_171_, v_e_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
lean_dec(v_a_165_);
return v_res_172_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___redArg(lean_object* v_fvarId_173_, lean_object* v_a_174_){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v_tag_180_; 
v___x_176_ = lean_st_ref_take(v_a_174_);
v___x_177_ = lean_box(0);
v___x_178_ = l_Lean_FVarIdSet_insert(v___x_176_, v_fvarId_173_);
v___x_179_ = lean_st_ref_put(v_a_174_, v___x_178_);
v_tag_180_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_180_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___redArg___boxed(lean_object* v_fvarId_181_, lean_object* v_a_182_, lean_object* v_a_183_){
_start:
{
lean_object* v_res_184_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___redArg(v_fvarId_181_, v_a_182_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec(v_a_182_);
return v_res_184_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM(lean_object* v_fvarId_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v_tag_196_; 
v___x_192_ = lean_st_ref_take(v_a_186_);
v___x_193_ = lean_box(0);
v___x_194_ = l_Lean_FVarIdSet_insert(v___x_192_, v_fvarId_185_);
v___x_195_ = lean_st_ref_put(v_a_186_, v___x_194_);
v_tag_196_ = 0;
struct lean_results_1 _res = {v___x_193_, v_tag_196_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM___boxed(lean_object* v_fvarId_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectFVarM(v_fvarId_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
return v_res_204_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_LetValue_safeToElim(uint8_t v_pu_205_, lean_object* v_val_206_){
_start:
{
if (v_pu_205_ == 0)
{
uint8_t v___x_207_; 
v___x_207_ = 1;
return v___x_207_;
}
else
{
switch(lean_obj_tag(v_val_206_))
{
case 4:
{
uint8_t v___x_208_; 
v___x_208_ = 0;
return v___x_208_;
}
case 9:
{
lean_object* v_args_209_; lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
v_args_209_ = lean_ctor_get(v_val_206_, 1);
v___x_210_ = lean_array_get_size(v_args_209_);
v___x_211_ = lean_unsigned_to_nat(0u);
v___x_212_ = lean_nat_dec_eq(v___x_210_, v___x_211_);
return v___x_212_;
}
default: 
{
uint8_t v___x_213_; 
v___x_213_ = 1;
return v___x_213_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_LetValue_safeToElim___boxed(lean_object* v_pu_214_, lean_object* v_val_215_){
_start:
{
uint8_t v_pu_boxed_216_; uint8_t v_res_217_; lean_object* v_r_218_; 
v_pu_boxed_216_ = lean_unbox(v_pu_214_);
v_res_217_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_LetValue_safeToElim(v_pu_boxed_216_, v_val_215_);
lean_dec(v_val_215_);
v_r_218_ = lean_box(v_res_217_);
return v_r_218_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(lean_object* v_as_219_, size_t v_i_220_, size_t v_stop_221_, lean_object* v_b_222_, lean_object* v___y_223_){
_start:
{
uint8_t v___x_225_; 
v___x_225_ = lean_usize_dec_eq(v_i_220_, v_stop_221_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; size_t v___x_231_; size_t v___x_232_; 
v___x_226_ = lean_array_uget_borrowed(v_as_219_, v_i_220_);
v___x_227_ = lean_st_ref_take(v___y_223_);
v___x_228_ = lean_box(0);
lean_inc(v___x_226_);
v___x_229_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(v___x_227_, v___x_226_);
v___x_230_ = lean_st_ref_put(v___y_223_, v___x_229_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_add(v_i_220_, v___x_231_);
v_i_220_ = v___x_232_;
v_b_222_ = v___x_228_;
goto _start;
}
else
{
uint8_t v_tag_235_; 
v_tag_235_ = 0;
struct lean_results_1 _res = {v_b_222_, v_tag_235_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg___boxed(lean_object* v_as_236_, lean_object* v_i_237_, lean_object* v_stop_238_, lean_object* v_b_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
size_t v_i_boxed_242_; size_t v_stop_boxed_243_; lean_object* v_res_244_; 
v_i_boxed_242_ = lean_unbox_usize(v_i_237_);
lean_dec(v_i_237_);
v_stop_boxed_243_ = lean_unbox_usize(v_stop_238_);
lean_dec(v_stop_238_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(v_as_236_, v_i_boxed_242_, v_stop_boxed_243_, v_b_239_, v___y_240_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
lean_dec(v___y_240_);
lean_dec_ref(v_as_236_);
return v_res_244_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(lean_object* v_k_245_, lean_object* v_t_246_){
_start:
{
if (!lean_is_scalar(v_t_246_))
{
lean_object* v_k_247_; lean_object* v_l_248_; lean_object* v_r_249_; uint8_t v___x_250_; 
v_k_247_ = lean_ctor_get(v_t_246_, 1);
v_l_248_ = lean_ctor_get(v_t_246_, 3);
v_r_249_ = lean_ctor_get(v_t_246_, 4);
v___x_250_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_245_, v_k_247_);
switch(v___x_250_)
{
case 0:
{
v_t_246_ = v_l_248_;
goto _start;
}
case 1:
{
uint8_t v___x_252_; 
v___x_252_ = 1;
return v___x_252_;
}
case 2:
{
v_t_246_ = v_r_249_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_254_; 
v___x_254_ = 0;
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg___boxed(lean_object* v_k_255_, lean_object* v_t_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_k_255_, v_t_256_);
lean_dec(v_t_256_);
lean_dec(v_k_255_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__3(uint8_t v_pu_259_, lean_object* v_i_260_, lean_object* v_as_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_268_ = lean_array_get_size(v_as_261_);
v___x_269_ = lean_nat_dec_lt(v_i_260_, v___x_268_);
if (v___x_269_ == 0)
{
uint8_t v_tag_270_; 
lean_dec(v_i_260_);
v_tag_270_ = 0;
struct lean_results_1 _res = {v_as_261_, v_tag_270_};
return _res;
}
else
{
lean_object* v_a_271_; lean_object* v___y_273_; 
v_a_271_ = lean_array_fget_borrowed(v_as_261_, v_i_260_);
switch(lean_obj_tag(v_a_271_))
{
case 0:
{
lean_object* v_code_290_; 
v_code_290_ = lean_ctor_get(v_a_271_, 2);
lean_inc_ref(v_code_290_);
v___y_273_ = v_code_290_;
goto v___jp_272_;
}
case 1:
{
lean_object* v_code_291_; 
v_code_291_ = lean_ctor_get(v_a_271_, 1);
lean_inc_ref(v_code_291_);
v___y_273_ = v_code_291_;
goto v___jp_272_;
}
case 2:
{
lean_object* v_code_292_; 
v_code_292_ = lean_ctor_get(v_a_271_, 0);
lean_inc_ref(v_code_292_);
v___y_273_ = v_code_292_;
goto v___jp_272_;
}
default: LEAN_UNREACHABLE();
}
v___jp_272_:
{
lean_object* v___y_274_; uint8_t v___y_275_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_259_, v___y_273_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___x_276_; size_t v___x_277_; size_t v___x_278_; uint8_t v___x_279_; 
lean_inc(v_a_271_);
v___x_276_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_271_, v___y_274_);
v___x_277_ = lean_ptr_addr(v_a_271_);
v___x_278_ = lean_ptr_addr(v___x_276_);
v___x_279_ = lean_usize_dec_eq(v___x_277_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_280_ = lean_unsigned_to_nat(1u);
v___x_281_ = lean_nat_add(v_i_260_, v___x_280_);
v___x_282_ = lean_array_fset(v_as_261_, v_i_260_, v___x_276_);
lean_dec(v_i_260_);
v_i_260_ = v___x_281_;
v_as_261_ = v___x_282_;
goto _start;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; 
lean_dec_ref(v___x_276_);
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_add(v_i_260_, v___x_285_);
lean_dec(v_i_260_);
v_i_260_ = v___x_286_;
goto _start;
}
}
else
{
uint8_t v_tag_289_; 
lean_dec_ref(v_as_261_);
lean_dec(v_i_260_);
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_274_, v_tag_289_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(uint8_t v_pu_293_, lean_object* v_code_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
switch(lean_ptr_tag(v_code_294_))
{
case 0:
{
lean_object* v_decl_301_; lean_object* v_k_302_; lean_object* v___y_303_; uint8_t v___y_304_; 
v_decl_301_ = lean_ctor_get(v_code_294_, 0);
v_k_302_ = lean_ctor_get(v_code_294_, 1);
lean_inc_ref(v_k_302_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_302_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
lean_object* v___x_305_; lean_object* v_fvarId_306_; lean_object* v_value_307_; uint8_t v___x_326_; 
v___x_305_ = lean_st_ref_get(v_a_295_);
v_fvarId_306_ = lean_ctor_get(v_decl_301_, 0);
v_value_307_ = lean_ctor_get(v_decl_301_, 3);
v___x_326_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_fvarId_306_, v___x_305_);
lean_dec(v___x_305_);
if (v___x_326_ == 0)
{
uint8_t v___x_327_; 
v___x_327_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_LetValue_safeToElim(v_pu_293_, v_value_307_);
if (v___x_327_ == 0)
{
goto v___jp_308_;
}
else
{
lean_object* v___y_328_; uint8_t v___y_329_; 
lean_inc_ref(v_decl_301_);
lean_dec_ref_known(v_code_294_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_293_, v_decl_301_, v_a_297_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
lean_dec_ref(v_decl_301_);
if (v___y_329_ == 0)
{
uint8_t v_tag_330_; 
lean_dec(v___y_328_);
v_tag_330_ = 0;
struct lean_results_1 _res = {v___y_303_, v_tag_330_};
return _res;
}
else
{
uint8_t v_tag_331_; 
lean_dec(v___y_303_);
v_tag_331_ = 1;
struct lean_results_1 _res = {v___y_328_, v_tag_331_};
return _res;
}
}
}
else
{
goto v___jp_308_;
}
v___jp_308_:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; size_t v___x_312_; size_t v___x_313_; uint8_t v___x_314_; 
v___x_309_ = lean_st_ref_take(v_a_295_);
lean_inc(v_value_307_);
v___x_310_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsLetValue(v_pu_293_, v___x_309_, v_value_307_);
v___x_311_ = lean_st_ref_put(v_a_295_, v___x_310_);
v___x_312_ = lean_ptr_addr(v_k_302_);
v___x_313_ = lean_ptr_addr(v___y_303_);
v___x_314_ = lean_usize_dec_eq(v___x_312_, v___x_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_322_; 
lean_inc_ref(v_decl_301_);
v_isSharedCheck_322_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_322_ == 0)
{
lean_object* v_unused_323_; lean_object* v_unused_324_; 
v_unused_323_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_323_);
v_unused_324_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_324_);
v___x_316_ = v_code_294_;
v_isShared_317_ = v_isSharedCheck_322_;
goto v_resetjp_315_;
}
else
{
lean_dec(v_code_294_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_322_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_319_; 
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 1, v___y_303_);
v___x_319_ = v___x_316_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_decl_301_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v___y_303_);
v___x_319_ = v_reuseFailAlloc_321_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
uint8_t v_tag_320_; 
v_tag_320_ = 0;
struct lean_results_1 _res = {v___x_319_, v_tag_320_};
return _res;
}
}
}
else
{
uint8_t v_tag_325_; 
lean_dec(v___y_303_);
v_tag_325_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_325_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 2);
struct lean_results_1 _res = {v___y_303_, v___y_304_};
return _res;
}
}
case 1:
{
lean_object* v_decl_332_; lean_object* v_k_333_; lean_object* v___y_334_; uint8_t v___y_335_; 
v_decl_332_ = lean_ctor_get(v_code_294_, 0);
v_k_333_ = lean_ctor_get(v_code_294_, 1);
lean_inc_ref(v_k_333_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_333_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_334_ = _res.v0;
v___y_335_ = _res.v1;
}
if (v___y_335_ == 0)
{
lean_object* v___x_336_; lean_object* v_fvarId_337_; uint8_t v___x_338_; 
v___x_336_ = lean_st_ref_get(v_a_295_);
v_fvarId_337_ = lean_ctor_get(v_decl_332_, 0);
v___x_338_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_fvarId_337_, v___x_336_);
lean_dec(v___x_336_);
if (v___x_338_ == 0)
{
uint8_t v___x_339_; lean_object* v___y_340_; uint8_t v___y_341_; 
lean_inc_ref(v_decl_332_);
lean_dec_ref_known(v_code_294_, 2);
v___x_339_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_293_, v_decl_332_, v___x_339_, v_a_297_);
v___y_340_ = _res.v0;
v___y_341_ = _res.v1;
}
lean_dec_ref(v_decl_332_);
if (v___y_341_ == 0)
{
uint8_t v_tag_342_; 
lean_dec(v___y_340_);
v_tag_342_ = 0;
struct lean_results_1 _res = {v___y_334_, v_tag_342_};
return _res;
}
else
{
uint8_t v_tag_343_; 
lean_dec(v___y_334_);
v_tag_343_ = 1;
struct lean_results_1 _res = {v___y_340_, v_tag_343_};
return _res;
}
}
else
{
lean_object* v___y_344_; uint8_t v___y_345_; 
lean_inc_ref(v_decl_332_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl(v_pu_293_, v_decl_332_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_344_ = _res.v0;
v___y_345_ = _res.v1;
}
if (v___y_345_ == 0)
{
size_t v___x_346_; size_t v___x_347_; uint8_t v___x_348_; 
v___x_346_ = lean_ptr_addr(v_k_333_);
v___x_347_ = lean_ptr_addr(v___y_334_);
v___x_348_ = lean_usize_dec_eq(v___x_346_, v___x_347_);
if (v___x_348_ == 0)
{
lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_356_; 
v_isSharedCheck_356_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_356_ == 0)
{
lean_object* v_unused_357_; lean_object* v_unused_358_; 
v_unused_357_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_357_);
v_unused_358_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_358_);
v___x_350_ = v_code_294_;
v_isShared_351_ = v_isSharedCheck_356_;
goto v_resetjp_349_;
}
else
{
lean_dec(v_code_294_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_356_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v___y_334_);
lean_ctor_set(v___x_350_, 0, v___y_344_);
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v___y_344_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v___y_334_);
v___x_353_ = v_reuseFailAlloc_355_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
uint8_t v_tag_354_; 
v_tag_354_ = 0;
struct lean_results_1 _res = {v___x_353_, v_tag_354_};
return _res;
}
}
}
else
{
size_t v___x_359_; size_t v___x_360_; uint8_t v___x_361_; 
v___x_359_ = lean_ptr_addr(v_decl_332_);
v___x_360_ = lean_ptr_addr(v___y_344_);
v___x_361_ = lean_usize_dec_eq(v___x_359_, v___x_360_);
if (v___x_361_ == 0)
{
lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_369_; 
v_isSharedCheck_369_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_369_ == 0)
{
lean_object* v_unused_370_; lean_object* v_unused_371_; 
v_unused_370_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_370_);
v_unused_371_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_371_);
v___x_363_ = v_code_294_;
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
else
{
lean_dec(v_code_294_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_366_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 1, v___y_334_);
lean_ctor_set(v___x_363_, 0, v___y_344_);
v___x_366_ = v___x_363_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___y_344_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___y_334_);
v___x_366_ = v_reuseFailAlloc_368_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
uint8_t v_tag_367_; 
v_tag_367_ = 0;
struct lean_results_1 _res = {v___x_366_, v_tag_367_};
return _res;
}
}
}
else
{
uint8_t v_tag_372_; 
lean_dec(v___y_344_);
lean_dec(v___y_334_);
v_tag_372_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_372_};
return _res;
}
}
}
else
{
uint8_t v_tag_373_; 
lean_dec(v___y_334_);
lean_dec_ref_known(v_code_294_, 2);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_344_, v_tag_373_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 2);
struct lean_results_1 _res = {v___y_334_, v___y_335_};
return _res;
}
}
case 2:
{
lean_object* v_decl_374_; lean_object* v_k_375_; lean_object* v___y_376_; uint8_t v___y_377_; 
v_decl_374_ = lean_ctor_get(v_code_294_, 0);
v_k_375_ = lean_ctor_get(v_code_294_, 1);
lean_inc_ref(v_k_375_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_375_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_376_ = _res.v0;
v___y_377_ = _res.v1;
}
if (v___y_377_ == 0)
{
lean_object* v___x_378_; lean_object* v_fvarId_379_; uint8_t v___x_380_; 
v___x_378_ = lean_st_ref_get(v_a_295_);
v_fvarId_379_ = lean_ctor_get(v_decl_374_, 0);
v___x_380_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_fvarId_379_, v___x_378_);
lean_dec(v___x_378_);
if (v___x_380_ == 0)
{
uint8_t v___x_381_; lean_object* v___y_382_; uint8_t v___y_383_; 
lean_inc_ref(v_decl_374_);
lean_dec_ref_known(v_code_294_, 2);
v___x_381_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_293_, v_decl_374_, v___x_381_, v_a_297_);
v___y_382_ = _res.v0;
v___y_383_ = _res.v1;
}
lean_dec_ref(v_decl_374_);
if (v___y_383_ == 0)
{
uint8_t v_tag_384_; 
lean_dec(v___y_382_);
v_tag_384_ = 0;
struct lean_results_1 _res = {v___y_376_, v_tag_384_};
return _res;
}
else
{
uint8_t v_tag_385_; 
lean_dec(v___y_376_);
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_382_, v_tag_385_};
return _res;
}
}
else
{
lean_object* v___y_386_; uint8_t v___y_387_; 
lean_inc_ref(v_decl_374_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl(v_pu_293_, v_decl_374_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_386_ = _res.v0;
v___y_387_ = _res.v1;
}
if (v___y_387_ == 0)
{
size_t v___x_388_; size_t v___x_389_; uint8_t v___x_390_; 
v___x_388_ = lean_ptr_addr(v_k_375_);
v___x_389_ = lean_ptr_addr(v___y_376_);
v___x_390_ = lean_usize_dec_eq(v___x_388_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_398_; 
v_isSharedCheck_398_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_399_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_400_);
v___x_392_ = v_code_294_;
v_isShared_393_ = v_isSharedCheck_398_;
goto v_resetjp_391_;
}
else
{
lean_dec(v_code_294_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_398_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_395_; 
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 1, v___y_376_);
lean_ctor_set(v___x_392_, 0, v___y_386_);
v___x_395_ = v___x_392_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___y_386_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v___y_376_);
v___x_395_ = v_reuseFailAlloc_397_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
uint8_t v_tag_396_; 
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
}
else
{
size_t v___x_401_; size_t v___x_402_; uint8_t v___x_403_; 
v___x_401_ = lean_ptr_addr(v_decl_374_);
v___x_402_ = lean_ptr_addr(v___y_386_);
v___x_403_ = lean_usize_dec_eq(v___x_401_, v___x_402_);
if (v___x_403_ == 0)
{
lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_411_; 
v_isSharedCheck_411_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; lean_object* v_unused_413_; 
v_unused_412_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_413_);
v___x_405_ = v_code_294_;
v_isShared_406_ = v_isSharedCheck_411_;
goto v_resetjp_404_;
}
else
{
lean_dec(v_code_294_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_411_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_408_; 
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 1, v___y_376_);
lean_ctor_set(v___x_405_, 0, v___y_386_);
v___x_408_ = v___x_405_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___y_386_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v___y_376_);
v___x_408_ = v_reuseFailAlloc_410_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
uint8_t v_tag_409_; 
v_tag_409_ = 0;
struct lean_results_1 _res = {v___x_408_, v_tag_409_};
return _res;
}
}
}
else
{
uint8_t v_tag_414_; 
lean_dec(v___y_386_);
lean_dec(v___y_376_);
v_tag_414_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_414_};
return _res;
}
}
}
else
{
uint8_t v_tag_415_; 
lean_dec(v___y_376_);
lean_dec_ref_known(v_code_294_, 2);
v_tag_415_ = 1;
struct lean_results_1 _res = {v___y_386_, v_tag_415_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 2);
struct lean_results_1 _res = {v___y_376_, v___y_377_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_416_; lean_object* v_args_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v_fvarId_416_ = lean_ctor_get(v_code_294_, 0);
v_args_417_ = lean_ctor_get(v_code_294_, 1);
v___x_418_ = lean_st_ref_take(v_a_295_);
lean_inc(v_fvarId_416_);
v___x_419_ = l_Lean_FVarIdSet_insert(v___x_418_, v_fvarId_416_);
v___x_420_ = lean_st_ref_put(v_a_295_, v___x_419_);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_array_get_size(v_args_417_);
v___x_423_ = lean_nat_dec_lt(v___x_421_, v___x_422_);
if (v___x_423_ == 0)
{
uint8_t v_tag_424_; 
v_tag_424_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_424_};
return _res;
}
else
{
lean_object* v___x_425_; size_t v___x_426_; size_t v___x_427_; lean_object* v___y_428_; uint8_t v___y_429_; 
v___x_425_ = lean_box(0);
v___x_426_ = ((size_t)0ULL);
v___x_427_ = lean_usize_of_nat(v___x_422_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(v_args_417_, v___x_426_, v___x_427_, v___x_425_, v_a_295_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
if (v___y_429_ == 0)
{
uint8_t v_tag_430_; 
lean_dec(v___y_428_);
v_tag_430_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_430_};
return _res;
}
else
{
uint8_t v_tag_431_; 
lean_dec_ref_known(v_code_294_, 2);
v_tag_431_ = 1;
struct lean_results_1 _res = {v___y_428_, v_tag_431_};
return _res;
}
}
}
case 4:
{
lean_object* v_cases_432_; lean_object* v_typeName_433_; lean_object* v_resultType_434_; lean_object* v_discr_435_; lean_object* v_alts_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_463_; 
v_cases_432_ = lean_ctor_get(v_code_294_, 0);
lean_inc_ref(v_cases_432_);
v_typeName_433_ = lean_ctor_get(v_cases_432_, 0);
v_resultType_434_ = lean_ctor_get(v_cases_432_, 1);
v_discr_435_ = lean_ctor_get(v_cases_432_, 2);
v_alts_436_ = lean_ctor_get(v_cases_432_, 3);
v_isSharedCheck_463_ = !lean_is_exclusive(v_cases_432_);
if (v_isSharedCheck_463_ == 0)
{
v___x_438_ = v_cases_432_;
v_isShared_439_ = v_isSharedCheck_463_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_alts_436_);
lean_inc(v_discr_435_);
lean_inc(v_resultType_434_);
lean_inc(v_typeName_433_);
lean_dec(v_cases_432_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_463_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v___x_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v___x_440_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_436_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__3(v_pu_293_, v___x_440_, v_alts_436_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; size_t v___x_446_; size_t v___x_447_; uint8_t v___x_448_; 
v___x_443_ = lean_st_ref_take(v_a_295_);
lean_inc(v_discr_435_);
v___x_444_ = l_Lean_FVarIdSet_insert(v___x_443_, v_discr_435_);
v___x_445_ = lean_st_ref_put(v_a_295_, v___x_444_);
v___x_446_ = lean_ptr_addr(v_alts_436_);
lean_dec_ref(v_alts_436_);
v___x_447_ = lean_ptr_addr(v___y_441_);
v___x_448_ = lean_usize_dec_eq(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_459_; 
v_isSharedCheck_459_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_459_ == 0)
{
lean_object* v_unused_460_; 
v_unused_460_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_460_);
v___x_450_ = v_code_294_;
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
else
{
lean_dec(v_code_294_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_453_; 
if (v_isShared_439_ == 0)
{
lean_ctor_set(v___x_438_, 3, v___y_441_);
v___x_453_ = v___x_438_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_typeName_433_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_resultType_434_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v_discr_435_);
lean_ctor_set(v_reuseFailAlloc_458_, 3, v___y_441_);
v___x_453_ = v_reuseFailAlloc_458_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
lean_object* v___x_455_; 
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 0, v___x_453_);
v___x_455_ = v___x_450_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_453_);
v___x_455_ = v_reuseFailAlloc_457_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
uint8_t v_tag_456_; 
v_tag_456_ = 0;
struct lean_results_1 _res = {v___x_455_, v_tag_456_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_461_; 
lean_dec(v___y_441_);
lean_del_object(v___x_438_);
lean_dec(v_discr_435_);
lean_dec_ref(v_resultType_434_);
lean_dec(v_typeName_433_);
v_tag_461_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_461_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_del_object(v___x_438_);
lean_dec_ref(v_alts_436_);
lean_dec(v_discr_435_);
lean_dec_ref(v_resultType_434_);
lean_dec(v_typeName_433_);
lean_dec_ref_known(v_code_294_, 1);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_462_};
return _res;
}
}
}
case 5:
{
lean_object* v_fvarId_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v_tag_468_; 
v_fvarId_464_ = lean_ctor_get(v_code_294_, 0);
v___x_465_ = lean_st_ref_take(v_a_295_);
lean_inc(v_fvarId_464_);
v___x_466_ = l_Lean_FVarIdSet_insert(v___x_465_, v_fvarId_464_);
v___x_467_ = lean_st_ref_put(v_a_295_, v___x_466_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_468_};
return _res;
}
case 6:
{
uint8_t v_tag_469_; 
v_tag_469_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_469_};
return _res;
}
case 7:
{
lean_object* v_fvarId_470_; lean_object* v_i_471_; lean_object* v_y_472_; lean_object* v_k_473_; lean_object* v___y_474_; uint8_t v___y_475_; 
v_fvarId_470_ = lean_ctor_get(v_code_294_, 0);
v_i_471_ = lean_ctor_get(v_code_294_, 1);
v_y_472_ = lean_ctor_get(v_code_294_, 2);
v_k_473_ = lean_ctor_get(v_code_294_, 3);
lean_inc_ref(v_k_473_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_473_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
if (v___y_475_ == 0)
{
lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_476_ = lean_st_ref_get(v_a_295_);
v___x_477_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_fvarId_470_, v___x_476_);
lean_dec(v___x_476_);
if (v___x_477_ == 0)
{
uint8_t v_tag_478_; 
lean_dec_ref_known(v_code_294_, 4);
v_tag_478_ = 0;
struct lean_results_1 _res = {v___y_474_, v_tag_478_};
return _res;
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; size_t v___x_482_; size_t v___x_483_; uint8_t v___x_484_; 
v___x_479_ = lean_st_ref_take(v_a_295_);
lean_inc(v_y_472_);
v___x_480_ = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_collectLocalDeclsArg___redArg(v___x_479_, v_y_472_);
v___x_481_ = lean_st_ref_put(v_a_295_, v___x_480_);
v___x_482_ = lean_ptr_addr(v_k_473_);
v___x_483_ = lean_ptr_addr(v___y_474_);
v___x_484_ = lean_usize_dec_eq(v___x_482_, v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_492_; 
lean_inc(v_y_472_);
lean_inc(v_i_471_);
lean_inc(v_fvarId_470_);
v_isSharedCheck_492_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_492_ == 0)
{
lean_object* v_unused_493_; lean_object* v_unused_494_; lean_object* v_unused_495_; lean_object* v_unused_496_; 
v_unused_493_ = lean_ctor_get(v_code_294_, 3);
lean_dec(v_unused_493_);
v_unused_494_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_494_);
v_unused_495_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_495_);
v_unused_496_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_496_);
v___x_486_ = v_code_294_;
v_isShared_487_ = v_isSharedCheck_492_;
goto v_resetjp_485_;
}
else
{
lean_dec(v_code_294_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_492_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_489_; 
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 3, v___y_474_);
v___x_489_ = v___x_486_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_fvarId_470_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_i_471_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_y_472_);
lean_ctor_set(v_reuseFailAlloc_491_, 3, v___y_474_);
v___x_489_ = v_reuseFailAlloc_491_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
uint8_t v_tag_490_; 
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
}
}
else
{
uint8_t v_tag_497_; 
lean_dec(v___y_474_);
v_tag_497_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_497_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 4);
struct lean_results_1 _res = {v___y_474_, v___y_475_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_498_; lean_object* v_i_499_; lean_object* v_y_500_; lean_object* v_k_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v_fvarId_498_ = lean_ctor_get(v_code_294_, 0);
v_i_499_ = lean_ctor_get(v_code_294_, 1);
v_y_500_ = lean_ctor_get(v_code_294_, 2);
v_k_501_ = lean_ctor_get(v_code_294_, 3);
lean_inc_ref(v_k_501_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_501_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_st_ref_get(v_a_295_);
v___x_505_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_fvarId_498_, v___x_504_);
lean_dec(v___x_504_);
if (v___x_505_ == 0)
{
uint8_t v_tag_506_; 
lean_dec_ref_known(v_code_294_, 4);
v_tag_506_ = 0;
struct lean_results_1 _res = {v___y_502_, v_tag_506_};
return _res;
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; size_t v___x_510_; size_t v___x_511_; uint8_t v___x_512_; 
v___x_507_ = lean_st_ref_take(v_a_295_);
lean_inc(v_y_500_);
v___x_508_ = l_Lean_FVarIdSet_insert(v___x_507_, v_y_500_);
v___x_509_ = lean_st_ref_put(v_a_295_, v___x_508_);
v___x_510_ = lean_ptr_addr(v_k_501_);
v___x_511_ = lean_ptr_addr(v___y_502_);
v___x_512_ = lean_usize_dec_eq(v___x_510_, v___x_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_520_; 
lean_inc(v_y_500_);
lean_inc(v_i_499_);
lean_inc(v_fvarId_498_);
v_isSharedCheck_520_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_520_ == 0)
{
lean_object* v_unused_521_; lean_object* v_unused_522_; lean_object* v_unused_523_; lean_object* v_unused_524_; 
v_unused_521_ = lean_ctor_get(v_code_294_, 3);
lean_dec(v_unused_521_);
v_unused_522_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_522_);
v_unused_523_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_523_);
v_unused_524_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_524_);
v___x_514_ = v_code_294_;
v_isShared_515_ = v_isSharedCheck_520_;
goto v_resetjp_513_;
}
else
{
lean_dec(v_code_294_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_520_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 3, v___y_502_);
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_fvarId_498_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_i_499_);
lean_ctor_set(v_reuseFailAlloc_519_, 2, v_y_500_);
lean_ctor_set(v_reuseFailAlloc_519_, 3, v___y_502_);
v___x_517_ = v_reuseFailAlloc_519_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
uint8_t v_tag_518_; 
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_517_, v_tag_518_};
return _res;
}
}
}
else
{
uint8_t v_tag_525_; 
lean_dec(v___y_502_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_525_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 4);
struct lean_results_1 _res = {v___y_502_, v___y_503_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_526_; lean_object* v_i_527_; lean_object* v_offset_528_; lean_object* v_y_529_; lean_object* v_ty_530_; lean_object* v_k_531_; lean_object* v___y_532_; uint8_t v___y_533_; 
v_fvarId_526_ = lean_ctor_get(v_code_294_, 0);
v_i_527_ = lean_ctor_get(v_code_294_, 1);
v_offset_528_ = lean_ctor_get(v_code_294_, 2);
v_y_529_ = lean_ctor_get(v_code_294_, 3);
v_ty_530_ = lean_ctor_get(v_code_294_, 4);
v_k_531_ = lean_ctor_get(v_code_294_, 5);
lean_inc_ref(v_k_531_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_531_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_532_ = _res.v0;
v___y_533_ = _res.v1;
}
if (v___y_533_ == 0)
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = lean_st_ref_get(v_a_295_);
v___x_535_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_fvarId_526_, v___x_534_);
lean_dec(v___x_534_);
if (v___x_535_ == 0)
{
uint8_t v_tag_536_; 
lean_dec_ref_known(v_code_294_, 6);
v_tag_536_ = 0;
struct lean_results_1 _res = {v___y_532_, v_tag_536_};
return _res;
}
else
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; size_t v___x_540_; size_t v___x_541_; uint8_t v___x_542_; 
v___x_537_ = lean_st_ref_take(v_a_295_);
lean_inc(v_y_529_);
v___x_538_ = l_Lean_FVarIdSet_insert(v___x_537_, v_y_529_);
v___x_539_ = lean_st_ref_put(v_a_295_, v___x_538_);
v___x_540_ = lean_ptr_addr(v_k_531_);
v___x_541_ = lean_ptr_addr(v___y_532_);
v___x_542_ = lean_usize_dec_eq(v___x_540_, v___x_541_);
if (v___x_542_ == 0)
{
lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_550_; 
lean_inc_ref(v_ty_530_);
lean_inc(v_y_529_);
lean_inc(v_offset_528_);
lean_inc(v_i_527_);
lean_inc(v_fvarId_526_);
v_isSharedCheck_550_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_550_ == 0)
{
lean_object* v_unused_551_; lean_object* v_unused_552_; lean_object* v_unused_553_; lean_object* v_unused_554_; lean_object* v_unused_555_; lean_object* v_unused_556_; 
v_unused_551_ = lean_ctor_get(v_code_294_, 5);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_code_294_, 4);
lean_dec(v_unused_552_);
v_unused_553_ = lean_ctor_get(v_code_294_, 3);
lean_dec(v_unused_553_);
v_unused_554_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_554_);
v_unused_555_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_555_);
v_unused_556_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_556_);
v___x_544_ = v_code_294_;
v_isShared_545_ = v_isSharedCheck_550_;
goto v_resetjp_543_;
}
else
{
lean_dec(v_code_294_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_550_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 5, v___y_532_);
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_fvarId_526_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_i_527_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_offset_528_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v_y_529_);
lean_ctor_set(v_reuseFailAlloc_549_, 4, v_ty_530_);
lean_ctor_set(v_reuseFailAlloc_549_, 5, v___y_532_);
v___x_547_ = v_reuseFailAlloc_549_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
uint8_t v_tag_548_; 
v_tag_548_ = 0;
struct lean_results_1 _res = {v___x_547_, v_tag_548_};
return _res;
}
}
}
else
{
uint8_t v_tag_557_; 
lean_dec(v___y_532_);
v_tag_557_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_557_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 6);
struct lean_results_1 _res = {v___y_532_, v___y_533_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_558_; lean_object* v_cidx_559_; lean_object* v_k_560_; lean_object* v___y_561_; uint8_t v___y_562_; 
v_fvarId_558_ = lean_ctor_get(v_code_294_, 0);
v_cidx_559_ = lean_ctor_get(v_code_294_, 1);
v_k_560_ = lean_ctor_get(v_code_294_, 2);
lean_inc_ref(v_k_560_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_560_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; size_t v___x_566_; size_t v___x_567_; uint8_t v___x_568_; 
v___x_563_ = lean_st_ref_take(v_a_295_);
lean_inc(v_fvarId_558_);
v___x_564_ = l_Lean_FVarIdSet_insert(v___x_563_, v_fvarId_558_);
v___x_565_ = lean_st_ref_put(v_a_295_, v___x_564_);
v___x_566_ = lean_ptr_addr(v_k_560_);
v___x_567_ = lean_ptr_addr(v___y_561_);
v___x_568_ = lean_usize_dec_eq(v___x_566_, v___x_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_576_; 
lean_inc(v_cidx_559_);
lean_inc(v_fvarId_558_);
v_isSharedCheck_576_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_576_ == 0)
{
lean_object* v_unused_577_; lean_object* v_unused_578_; lean_object* v_unused_579_; 
v_unused_577_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_578_);
v_unused_579_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_579_);
v___x_570_ = v_code_294_;
v_isShared_571_ = v_isSharedCheck_576_;
goto v_resetjp_569_;
}
else
{
lean_dec(v_code_294_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_576_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_573_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 2, v___y_561_);
v___x_573_ = v___x_570_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_fvarId_558_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v_cidx_559_);
lean_ctor_set(v_reuseFailAlloc_575_, 2, v___y_561_);
v___x_573_ = v_reuseFailAlloc_575_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
uint8_t v_tag_574_; 
v_tag_574_ = 0;
struct lean_results_1 _res = {v___x_573_, v_tag_574_};
return _res;
}
}
}
else
{
uint8_t v_tag_580_; 
lean_dec(v___y_561_);
v_tag_580_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_580_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_294_, 3);
struct lean_results_1 _res = {v___y_561_, v___y_562_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_581_; lean_object* v_n_582_; uint8_t v_check_583_; uint8_t v_persistent_584_; lean_object* v_k_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
v_fvarId_581_ = lean_ctor_get(v_code_294_, 0);
v_n_582_ = lean_ctor_get(v_code_294_, 1);
v_check_583_ = lean_ctor_get_uint8(v_code_294_, sizeof(void*)*3);
v_persistent_584_ = lean_ctor_get_uint8(v_code_294_, sizeof(void*)*3 + 1);
v_k_585_ = lean_ctor_get(v_code_294_, 2);
lean_inc_ref(v_k_585_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_585_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; size_t v___x_591_; size_t v___x_592_; uint8_t v___x_593_; 
v___x_588_ = lean_st_ref_take(v_a_295_);
lean_inc(v_fvarId_581_);
v___x_589_ = l_Lean_FVarIdSet_insert(v___x_588_, v_fvarId_581_);
v___x_590_ = lean_st_ref_put(v_a_295_, v___x_589_);
v___x_591_ = lean_ptr_addr(v_k_585_);
v___x_592_ = lean_ptr_addr(v___y_586_);
v___x_593_ = lean_usize_dec_eq(v___x_591_, v___x_592_);
if (v___x_593_ == 0)
{
lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_601_; 
lean_inc(v_n_582_);
lean_inc(v_fvarId_581_);
v_isSharedCheck_601_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_601_ == 0)
{
lean_object* v_unused_602_; lean_object* v_unused_603_; lean_object* v_unused_604_; 
v_unused_602_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_602_);
v_unused_603_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_603_);
v_unused_604_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_604_);
v___x_595_ = v_code_294_;
v_isShared_596_ = v_isSharedCheck_601_;
goto v_resetjp_594_;
}
else
{
lean_dec(v_code_294_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_601_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_598_; 
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 2, v___y_586_);
v___x_598_ = v___x_595_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_fvarId_581_);
lean_ctor_set(v_reuseFailAlloc_600_, 1, v_n_582_);
lean_ctor_set(v_reuseFailAlloc_600_, 2, v___y_586_);
lean_ctor_set_uint8(v_reuseFailAlloc_600_, sizeof(void*)*3, v_check_583_);
lean_ctor_set_uint8(v_reuseFailAlloc_600_, sizeof(void*)*3 + 1, v_persistent_584_);
v___x_598_ = v_reuseFailAlloc_600_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
uint8_t v_tag_599_; 
v_tag_599_ = 0;
struct lean_results_1 _res = {v___x_598_, v_tag_599_};
return _res;
}
}
}
else
{
uint8_t v_tag_605_; 
lean_dec(v___y_586_);
v_tag_605_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_605_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_294_, 3);
struct lean_results_1 _res = {v___y_586_, v___y_587_};
return _res;
}
}
case 12:
{
lean_object* v_fvarId_606_; lean_object* v_n_607_; uint8_t v_check_608_; uint8_t v_persistent_609_; lean_object* v_objs_x3f_610_; lean_object* v_k_611_; lean_object* v___y_612_; uint8_t v___y_613_; 
v_fvarId_606_ = lean_ctor_get(v_code_294_, 0);
v_n_607_ = lean_ctor_get(v_code_294_, 1);
v_check_608_ = lean_ctor_get_uint8(v_code_294_, sizeof(void*)*4);
v_persistent_609_ = lean_ctor_get_uint8(v_code_294_, sizeof(void*)*4 + 1);
v_objs_x3f_610_ = lean_ctor_get(v_code_294_, 2);
v_k_611_ = lean_ctor_get(v_code_294_, 3);
lean_inc_ref(v_k_611_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_611_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
if (v___y_613_ == 0)
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; size_t v___x_617_; size_t v___x_618_; uint8_t v___x_619_; 
v___x_614_ = lean_st_ref_take(v_a_295_);
lean_inc(v_fvarId_606_);
v___x_615_ = l_Lean_FVarIdSet_insert(v___x_614_, v_fvarId_606_);
v___x_616_ = lean_st_ref_put(v_a_295_, v___x_615_);
v___x_617_ = lean_ptr_addr(v_k_611_);
v___x_618_ = lean_ptr_addr(v___y_612_);
v___x_619_ = lean_usize_dec_eq(v___x_617_, v___x_618_);
if (v___x_619_ == 0)
{
lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_627_; 
lean_inc(v_objs_x3f_610_);
lean_inc(v_n_607_);
lean_inc(v_fvarId_606_);
v_isSharedCheck_627_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_627_ == 0)
{
lean_object* v_unused_628_; lean_object* v_unused_629_; lean_object* v_unused_630_; lean_object* v_unused_631_; 
v_unused_628_ = lean_ctor_get(v_code_294_, 3);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_629_);
v_unused_630_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_630_);
v_unused_631_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_631_);
v___x_621_ = v_code_294_;
v_isShared_622_ = v_isSharedCheck_627_;
goto v_resetjp_620_;
}
else
{
lean_dec(v_code_294_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_627_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
lean_object* v___x_624_; 
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 3, v___y_612_);
v___x_624_ = v___x_621_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_fvarId_606_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_n_607_);
lean_ctor_set(v_reuseFailAlloc_626_, 2, v_objs_x3f_610_);
lean_ctor_set(v_reuseFailAlloc_626_, 3, v___y_612_);
lean_ctor_set_uint8(v_reuseFailAlloc_626_, sizeof(void*)*4, v_check_608_);
lean_ctor_set_uint8(v_reuseFailAlloc_626_, sizeof(void*)*4 + 1, v_persistent_609_);
v___x_624_ = v_reuseFailAlloc_626_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
uint8_t v_tag_625_; 
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
}
}
else
{
uint8_t v_tag_632_; 
lean_dec(v___y_612_);
v_tag_632_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_632_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_294_, 4);
struct lean_results_1 _res = {v___y_612_, v___y_613_};
return _res;
}
}
case 13:
{
lean_object* v_fvarId_633_; lean_object* v_k_634_; lean_object* v___y_635_; uint8_t v___y_636_; 
v_fvarId_633_ = lean_ctor_get(v_code_294_, 0);
v_k_634_ = lean_ctor_get(v_code_294_, 1);
lean_inc_ref(v_k_634_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_634_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; size_t v___x_640_; size_t v___x_641_; uint8_t v___x_642_; 
v___x_637_ = lean_st_ref_take(v_a_295_);
lean_inc(v_fvarId_633_);
v___x_638_ = l_Lean_FVarIdSet_insert(v___x_637_, v_fvarId_633_);
v___x_639_ = lean_st_ref_put(v_a_295_, v___x_638_);
v___x_640_ = lean_ptr_addr(v_k_634_);
v___x_641_ = lean_ptr_addr(v___y_635_);
v___x_642_ = lean_usize_dec_eq(v___x_640_, v___x_641_);
if (v___x_642_ == 0)
{
lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_650_; 
lean_inc(v_fvarId_633_);
v_isSharedCheck_650_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_650_ == 0)
{
lean_object* v_unused_651_; lean_object* v_unused_652_; 
v_unused_651_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_651_);
v_unused_652_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_652_);
v___x_644_ = v_code_294_;
v_isShared_645_ = v_isSharedCheck_650_;
goto v_resetjp_643_;
}
else
{
lean_dec(v_code_294_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_650_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_647_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v___y_635_);
v___x_647_ = v___x_644_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_fvarId_633_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v___y_635_);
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
uint8_t v_tag_653_; 
lean_dec(v___y_635_);
v_tag_653_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_653_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_294_, 2);
struct lean_results_1 _res = {v___y_635_, v___y_636_};
return _res;
}
}
case 14:
{
lean_object* v_results_654_; lean_object* v_fn_655_; lean_object* v_args_656_; lean_object* v_k_657_; lean_object* v___y_658_; uint8_t v___y_659_; 
v_results_654_ = lean_ctor_get(v_code_294_, 0);
v_fn_655_ = lean_ctor_get(v_code_294_, 1);
v_args_656_ = lean_ctor_get(v_code_294_, 2);
v_k_657_ = lean_ctor_get(v_code_294_, 3);
lean_inc_ref(v_k_657_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_293_, v_k_657_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_658_ = _res.v0;
v___y_659_ = _res.v1;
}
if (v___y_659_ == 0)
{
lean_object* v___x_677_; lean_object* v___x_678_; uint8_t v___x_679_; 
v___x_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = lean_array_get_size(v_args_656_);
v___x_679_ = lean_nat_dec_lt(v___x_677_, v___x_678_);
if (v___x_679_ == 0)
{
goto v___jp_660_;
}
else
{
lean_object* v___x_680_; size_t v___x_681_; size_t v___x_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v___x_680_ = lean_box(0);
v___x_681_ = ((size_t)0ULL);
v___x_682_ = lean_usize_of_nat(v___x_678_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(v_args_656_, v___x_681_, v___x_682_, v___x_680_, v_a_295_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
lean_dec(v___y_683_);
goto v___jp_660_;
}
else
{
uint8_t v_tag_685_; 
lean_dec(v___y_658_);
lean_dec_ref_known(v_code_294_, 4);
v_tag_685_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_685_};
return _res;
}
}
v___jp_660_:
{
size_t v___x_661_; size_t v___x_662_; uint8_t v___x_663_; 
v___x_661_ = lean_ptr_addr(v_k_657_);
v___x_662_ = lean_ptr_addr(v___y_658_);
v___x_663_ = lean_usize_dec_eq(v___x_661_, v___x_662_);
if (v___x_663_ == 0)
{
lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_671_; 
lean_inc_ref(v_args_656_);
lean_inc(v_fn_655_);
lean_inc_ref(v_results_654_);
v_isSharedCheck_671_ = !lean_is_exclusive(v_code_294_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; lean_object* v_unused_673_; lean_object* v_unused_674_; lean_object* v_unused_675_; 
v_unused_672_ = lean_ctor_get(v_code_294_, 3);
lean_dec(v_unused_672_);
v_unused_673_ = lean_ctor_get(v_code_294_, 2);
lean_dec(v_unused_673_);
v_unused_674_ = lean_ctor_get(v_code_294_, 1);
lean_dec(v_unused_674_);
v_unused_675_ = lean_ctor_get(v_code_294_, 0);
lean_dec(v_unused_675_);
v___x_665_ = v_code_294_;
v_isShared_666_ = v_isSharedCheck_671_;
goto v_resetjp_664_;
}
else
{
lean_dec(v_code_294_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_671_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_668_; 
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 3, v___y_658_);
v___x_668_ = v___x_665_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_results_654_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_fn_655_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v_args_656_);
lean_ctor_set(v_reuseFailAlloc_670_, 3, v___y_658_);
v___x_668_ = v_reuseFailAlloc_670_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
uint8_t v_tag_669_; 
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
}
else
{
uint8_t v_tag_676_; 
lean_dec(v___y_658_);
v_tag_676_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_676_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_294_, 4);
struct lean_results_1 _res = {v___y_658_, v___y_659_};
return _res;
}
}
case 15:
{
lean_object* v_args_686_; lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v_args_686_ = lean_ctor_get(v_code_294_, 0);
v___x_687_ = lean_unsigned_to_nat(0u);
v___x_688_ = lean_array_get_size(v_args_686_);
v___x_689_ = lean_nat_dec_lt(v___x_687_, v___x_688_);
if (v___x_689_ == 0)
{
uint8_t v_tag_690_; 
v_tag_690_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_690_};
return _res;
}
else
{
lean_object* v___x_691_; size_t v___x_692_; size_t v___x_693_; lean_object* v___y_694_; uint8_t v___y_695_; 
v___x_691_ = lean_box(0);
v___x_692_ = ((size_t)0ULL);
v___x_693_ = lean_usize_of_nat(v___x_688_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(v_args_686_, v___x_692_, v___x_693_, v___x_691_, v_a_295_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
uint8_t v_tag_696_; 
lean_dec(v___y_694_);
v_tag_696_ = 0;
struct lean_results_1 _res = {v_code_294_, v_tag_696_};
return _res;
}
else
{
uint8_t v_tag_697_; 
lean_dec_ref_known(v_code_294_, 1);
v_tag_697_ = 1;
struct lean_results_1 _res = {v___y_694_, v_tag_697_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl(uint8_t v_pu_698_, lean_object* v_funDecl_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
lean_object* v_params_706_; lean_object* v_type_707_; lean_object* v_value_708_; lean_object* v___y_709_; uint8_t v___y_710_; 
v_params_706_ = lean_ctor_get(v_funDecl_699_, 2);
lean_inc_ref(v_params_706_);
v_type_707_ = lean_ctor_get(v_funDecl_699_, 3);
lean_inc_ref(v_type_707_);
v_value_708_ = lean_ctor_get(v_funDecl_699_, 4);
lean_inc_ref(v_value_708_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_698_, v_value_708_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_698_, v_funDecl_699_, v_type_707_, v_params_706_, v___y_709_, v_a_702_);
}
else
{
uint8_t v_tag_713_; 
lean_dec_ref(v_type_707_);
lean_dec_ref(v_params_706_);
lean_dec_ref(v_funDecl_699_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_713_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl___boxed(lean_object* v_pu_714_, lean_object* v_funDecl_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_){
_start:
{
uint8_t v_pu_boxed_722_; lean_object* v_res_723_; 
v_pu_boxed_722_ = lean_unbox(v_pu_714_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_visitFunDecl(v_pu_boxed_722_, v_funDecl_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_);
v_res_723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_723_, 0, _res.v0);
}
lean_dec(v_a_720_);
lean_dec_ref(v_a_719_);
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__3___boxed(lean_object* v_pu_724_, lean_object* v_i_725_, lean_object* v_as_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_){
_start:
{
uint8_t v_pu_boxed_733_; lean_object* v_res_734_; 
v_pu_boxed_733_ = lean_unbox(v_pu_724_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__3(v_pu_boxed_733_, v_i_725_, v_as_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v___y_731_);
lean_dec_ref(v___y_730_);
lean_dec(v___y_729_);
lean_dec_ref(v___y_728_);
lean_dec(v___y_727_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead___boxed(lean_object* v_pu_735_, lean_object* v_code_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
uint8_t v_pu_boxed_743_; lean_object* v_res_744_; 
v_pu_boxed_743_ = lean_unbox(v_pu_735_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_boxed_743_, v_code_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_);
v_res_744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_744_, 0, _res.v0);
}
lean_dec(v_a_741_);
lean_dec_ref(v_a_740_);
lean_dec(v_a_739_);
lean_dec_ref(v_a_738_);
lean_dec(v_a_737_);
return v_res_744_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1(lean_object* v_00_u03b2_745_, lean_object* v_k_746_, lean_object* v_t_747_){
_start:
{
uint8_t v___x_748_; 
v___x_748_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___redArg(v_k_746_, v_t_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1___boxed(lean_object* v_00_u03b2_749_, lean_object* v_k_750_, lean_object* v_t_751_){
_start:
{
uint8_t v_res_752_; lean_object* v_r_753_; 
v_res_752_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__1(v_00_u03b2_749_, v_k_750_, v_t_751_);
lean_dec(v_t_751_);
lean_dec(v_k_750_);
v_r_753_ = lean_box(v_res_752_);
return v_r_753_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2(uint8_t v_pu_754_, lean_object* v_as_755_, size_t v_i_756_, size_t v_stop_757_, lean_object* v_b_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___redArg(v_as_755_, v_i_756_, v_stop_757_, v_b_758_, v___y_759_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2___boxed(lean_object* v_pu_767_, lean_object* v_as_768_, lean_object* v_i_769_, lean_object* v_stop_770_, lean_object* v_b_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
uint8_t v_pu_boxed_778_; size_t v_i_boxed_779_; size_t v_stop_boxed_780_; lean_object* v_res_781_; 
v_pu_boxed_778_ = lean_unbox(v_pu_767_);
v_i_boxed_779_ = lean_unbox_usize(v_i_769_);
lean_dec(v_i_769_);
v_stop_boxed_780_ = lean_unbox_usize(v_stop_770_);
lean_dec(v_stop_770_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead_spec__2(v_pu_boxed_778_, v_as_768_, v_i_boxed_779_, v_stop_boxed_780_, v_b_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v_res_781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_781_, 0, _res.v0);
}
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
lean_dec(v___y_772_);
lean_dec_ref(v_as_768_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg(lean_object* v_f_782_, lean_object* v_v_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
if (lean_ptr_tag(v_v_783_) == 0)
{
lean_object* v_code_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_801_; 
v_code_789_ = lean_ctor_get(v_v_783_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v_v_783_);
if (v_isSharedCheck_801_ == 0)
{
v___x_791_ = v_v_783_;
v_isShared_792_ = v_isSharedCheck_801_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_code_789_);
lean_dec(v_v_783_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_801_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v___x_793_; 
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
lean_inc(v___y_785_);
lean_inc_ref(v___y_784_);
v___x_793_ = lean_apply_6(v_f_782_, v_code_789_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, lean_box(0));
if (lean_ptr_tag(v___x_793_) == 0)
{
lean_object* v_a_794_; lean_object* v___x_796_; 
v_a_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc(v_a_794_);
lean_dec_ref_known(v___x_793_, 1);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 0, v_a_794_);
v___x_796_ = v___x_791_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v_a_794_);
v___x_796_ = v_reuseFailAlloc_798_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
uint8_t v_tag_797_; 
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
}
else
{
lean_object* v_a_799_; uint8_t v_tag_800_; 
lean_del_object(v___x_791_);
v_a_799_ = lean_ctor_get(v___x_793_, 0);
lean_inc(v_a_799_);
lean_dec_ref_known(v___x_793_, 1);
v_tag_800_ = 1;
struct lean_results_1 _res = {v_a_799_, v_tag_800_};
return _res;
}
}
}
else
{
uint8_t v_tag_802_; 
lean_dec_ref(v_f_782_);
v_tag_802_ = 0;
struct lean_results_1 _res = {v_v_783_, v_tag_802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg___boxed(lean_object* v_f_803_, lean_object* v_v_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
lean_object* v_res_810_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg(v_f_803_, v_v_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
v_res_810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_810_, 0, _res.v0);
}
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
return v_res_810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0(uint8_t v_pu_811_, lean_object* v_f_812_, lean_object* v_v_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg(v_f_812_, v_v_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___boxed(lean_object* v_pu_821_, lean_object* v_f_822_, lean_object* v_v_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
uint8_t v_pu_boxed_829_; lean_object* v_res_830_; 
v_pu_boxed_829_ = lean_unbox(v_pu_821_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0(v_pu_boxed_829_, v_f_822_, v_v_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
v_res_830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_830_, 0, _res.v0);
}
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadVars___lam__0(lean_object* v___x_831_, uint8_t v_pu_832_, lean_object* v_code_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v___x_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
v___x_839_ = lean_st_mk_ref(v___x_831_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_Code_elimDead(v_pu_832_, v_code_833_, v___x_839_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
lean_object* v___x_842_; uint8_t v_tag_843_; 
v___x_842_ = lean_st_ref_get(v___x_839_);
lean_dec(v___x_839_);
lean_dec(v___x_842_);
v_tag_843_ = 0;
struct lean_results_1 _res = {v___y_840_, v_tag_843_};
return _res;
}
else
{
lean_dec(v___x_839_);
struct lean_results_1 _res = {v___y_840_, v___y_841_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadVars___lam__0___boxed(lean_object* v___x_844_, lean_object* v_pu_845_, lean_object* v_code_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
uint8_t v_pu_boxed_852_; lean_object* v_res_853_; 
v_pu_boxed_852_ = lean_unbox(v_pu_845_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadVars___lam__0(v___x_844_, v_pu_boxed_852_, v_code_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
return v_res_853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadVars(uint8_t v_pu_854_, lean_object* v_decl_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_){
_start:
{
lean_object* v_toSignature_861_; lean_object* v_value_862_; uint8_t v_recursive_863_; lean_object* v_inlineAttr_x3f_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_878_; 
v_toSignature_861_ = lean_ctor_get(v_decl_855_, 0);
v_value_862_ = lean_ctor_get(v_decl_855_, 1);
v_recursive_863_ = lean_ctor_get_uint8(v_decl_855_, sizeof(void*)*3);
v_inlineAttr_x3f_864_ = lean_ctor_get(v_decl_855_, 2);
v_isSharedCheck_878_ = !lean_is_exclusive(v_decl_855_);
if (v_isSharedCheck_878_ == 0)
{
v___x_866_ = v_decl_855_;
v_isShared_867_ = v_isSharedCheck_878_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_inlineAttr_x3f_864_);
lean_inc(v_value_862_);
lean_inc(v_toSignature_861_);
lean_dec(v_decl_855_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_878_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___f_870_; lean_object* v___y_871_; uint8_t v___y_872_; 
v___x_868_ = lean_box(1);
v___x_869_ = lean_box(v_pu_854_);
v___f_870_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_elimDeadVars___lam__0___boxed), 8, 2);
lean_closure_set(v___f_870_, 0, v___x_868_);
lean_closure_set(v___f_870_, 1, v___x_869_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_elimDeadVars_spec__0___redArg(v___f_870_, v_value_862_, v_a_856_, v_a_857_, v_a_858_, v_a_859_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
if (v___y_872_ == 0)
{
lean_object* v___x_874_; 
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 1, v___y_871_);
v___x_874_ = v___x_866_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_toSignature_861_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___y_871_);
lean_ctor_set(v_reuseFailAlloc_876_, 2, v_inlineAttr_x3f_864_);
lean_ctor_set_uint8(v_reuseFailAlloc_876_, sizeof(void*)*3, v_recursive_863_);
v___x_874_ = v_reuseFailAlloc_876_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
uint8_t v_tag_875_; 
v_tag_875_ = 0;
struct lean_results_1 _res = {v___x_874_, v_tag_875_};
return _res;
}
}
else
{
uint8_t v_tag_877_; 
lean_del_object(v___x_866_);
lean_dec(v_inlineAttr_x3f_864_);
lean_dec_ref(v_toSignature_861_);
v_tag_877_ = 1;
struct lean_results_1 _res = {v___y_871_, v_tag_877_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadVars___boxed(lean_object* v_pu_879_, lean_object* v_decl_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_){
_start:
{
uint8_t v_pu_boxed_886_; lean_object* v_res_887_; 
v_pu_boxed_886_ = lean_unbox(v_pu_879_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadVars(v_pu_boxed_886_, v_decl_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v_a_884_);
lean_dec_ref(v_a_883_);
lean_dec(v_a_882_);
lean_dec_ref(v_a_881_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_elimDeadVars(uint8_t v_phase_891_, lean_object* v_occurrence_892_){
_start:
{
lean_object* v___x_893_; uint8_t v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_893_ = ((lean_object*)(l_Lean_Compiler_LCNF_elimDeadVars___closed__1));
v___x_894_ = l_Lean_Compiler_LCNF_Phase_toPurity(v_phase_891_);
v___x_895_ = lean_box(v___x_894_);
v___x_896_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_elimDeadVars___boxed), 7, 1);
lean_closure_set(v___x_896_, 0, v___x_895_);
v___x_897_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_893_, v_phase_891_, v___x_896_, v_occurrence_892_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_elimDeadVars___boxed(lean_object* v_phase_898_, lean_object* v_occurrence_899_){
_start:
{
uint8_t v_phase_boxed_900_; lean_object* v_res_901_; 
v_phase_boxed_900_ = lean_unbox(v_phase_898_);
v_res_901_ = l_Lean_Compiler_LCNF_elimDeadVars(v_phase_boxed_900_, v_occurrence_899_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_972_; uint8_t v___x_973_; lean_object* v___x_974_; 
v___x_972_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_));
v___x_973_ = 1;
v___x_974_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_972_, v___x_973_, v___x_974_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2____boxed(lean_object* v_a_977_){
_start:
{
lean_object* v_res_978_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2_();
v_res_978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_978_, 0, _res.v0);
}
return v_res_978_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ElimDead_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDead_792928910____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ElimDead(builtin);
}
#ifdef __cplusplus
}
#endif
