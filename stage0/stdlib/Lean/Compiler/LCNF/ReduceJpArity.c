// Lean compiler output
// Module: Lean.Compiler.LCNF.ReduceJpArity
// Imports: public import Lean.Compiler.LCNF.InferType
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
lean_object* l_Lean_Compiler_LCNF_Code_collectUsed(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_collectType(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkForallParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_instInhabitedPass;
lean_object* l_Lean_Compiler_LCNF_Phase_withPurityCheck___redArg(lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__0_value),((lean_object*)&l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__1_value;
static const lean_array_object l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ReduceJpArity_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ReduceJpArity_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Decl_reduceJpArity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_ReduceJpArity_reduce___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceJpArity___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceJpArity___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceJpArity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceJpArity___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "reduceJpArity"};
static const lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 159, 49, 195, 174, 35, 168, 118)}};
static const lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Decl_reduceJpArity___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity___boxed(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 194, 75, 24, 236, 214, 183, 95)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ReduceJpArity"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(206, 30, 138, 61, 117, 158, 32, 171)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(247, 202, 243, 145, 134, 14, 156, 223)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(138, 71, 137, 153, 8, 216, 125, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(88, 239, 35, 247, 68, 251, 253, 157)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 2, 183, 133, 65, 4, 212, 40)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(104, 156, 123, 97, 186, 125, 28, 79)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(25, 186, 51, 177, 148, 122, 241, 48)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(252, 180, 182, 41, 102, 220, 202, 70)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 168, 162, 217, 66, 73, 237, 35)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(111, 53, 57, 59, 209, 159, 92, 167)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(120, 96, 72, 119, 107, 230, 50, 70)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)(((size_t)(563472653) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(212, 196, 129, 99, 150, 27, 32, 210)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(155, 57, 146, 186, 53, 90, 0, 223)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 247, 77, 12, 224, 72, 150, 173)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(14, 155, 198, 21, 80, 165, 91, 81)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg(lean_object* v_t_1_, lean_object* v_k_2_){
_start:
{
if (!lean_is_scalar(v_t_1_))
{
lean_object* v_k_3_; lean_object* v_v_4_; lean_object* v_l_5_; lean_object* v_r_6_; uint8_t v___x_7_; 
v_k_3_ = lean_ctor_get(v_t_1_, 1);
v_v_4_ = lean_ctor_get(v_t_1_, 2);
v_l_5_ = lean_ctor_get(v_t_1_, 3);
v_r_6_ = lean_ctor_get(v_t_1_, 4);
v___x_7_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2_, v_k_3_);
switch(v___x_7_)
{
case 0:
{
v_t_1_ = v_l_5_;
goto _start;
}
case 1:
{
lean_object* v___x_9_; 
lean_inc(v_v_4_);
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_v_4_);
return v___x_9_;
}
case 2:
{
v_t_1_ = v_r_6_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_11_; 
v___x_11_ = lean_box(0);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg___boxed(lean_object* v_t_12_, lean_object* v_k_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg(v_t_12_, v_k_13_);
lean_dec(v_k_13_);
lean_dec(v_t_12_);
return v_res_14_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg(lean_object* v_as_15_, size_t v_sz_16_, size_t v_i_17_, lean_object* v_b_18_){
_start:
{
lean_object* v_a_21_; uint8_t v___x_26_; 
v___x_26_ = lean_usize_dec_lt(v_i_17_, v_sz_16_);
if (v___x_26_ == 0)
{
uint8_t v_tag_27_; 
v_tag_27_ = 0;
struct lean_results_1 _res = {v_b_18_, v_tag_27_};
return _res;
}
else
{
lean_object* v_snd_28_; lean_object* v_fst_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_63_; 
v_snd_28_ = lean_ctor_get(v_b_18_, 1);
v_fst_29_ = lean_ctor_get(v_b_18_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v_b_18_);
if (v_isSharedCheck_63_ == 0)
{
v___x_31_ = v_b_18_;
v_isShared_32_ = v_isSharedCheck_63_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_snd_28_);
lean_inc(v_fst_29_);
lean_dec(v_b_18_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_63_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v_array_33_; lean_object* v_start_34_; lean_object* v_stop_35_; uint8_t v___x_36_; 
v_array_33_ = lean_ctor_get(v_snd_28_, 0);
v_start_34_ = lean_ctor_get(v_snd_28_, 1);
v_stop_35_ = lean_ctor_get(v_snd_28_, 2);
v___x_36_ = lean_nat_dec_lt(v_start_34_, v_stop_35_);
if (v___x_36_ == 0)
{
lean_object* v___x_38_; 
if (v_isShared_32_ == 0)
{
v___x_38_ = v___x_31_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_fst_29_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v_snd_28_);
v___x_38_ = v_reuseFailAlloc_40_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
uint8_t v_tag_39_; 
v_tag_39_ = 0;
struct lean_results_1 _res = {v___x_38_, v_tag_39_};
return _res;
}
}
else
{
lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_59_; 
lean_inc(v_stop_35_);
lean_inc(v_start_34_);
lean_inc_ref(v_array_33_);
v_isSharedCheck_59_ = !lean_is_exclusive(v_snd_28_);
if (v_isSharedCheck_59_ == 0)
{
lean_object* v_unused_60_; lean_object* v_unused_61_; lean_object* v_unused_62_; 
v_unused_60_ = lean_ctor_get(v_snd_28_, 2);
lean_dec(v_unused_60_);
v_unused_61_ = lean_ctor_get(v_snd_28_, 1);
lean_dec(v_unused_61_);
v_unused_62_ = lean_ctor_get(v_snd_28_, 0);
lean_dec(v_unused_62_);
v___x_42_ = v_snd_28_;
v_isShared_43_ = v_isSharedCheck_59_;
goto v_resetjp_41_;
}
else
{
lean_dec(v_snd_28_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_59_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v_a_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_49_; 
v_a_44_ = lean_array_uget_borrowed(v_as_15_, v_i_17_);
v___x_45_ = lean_array_fget(v_array_33_, v_start_34_);
v___x_46_ = lean_unsigned_to_nat(1u);
v___x_47_ = lean_nat_add(v_start_34_, v___x_46_);
lean_dec(v_start_34_);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 1, v___x_47_);
v___x_49_ = v___x_42_;
goto v_reusejp_48_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v_array_33_);
lean_ctor_set(v_reuseFailAlloc_58_, 1, v___x_47_);
lean_ctor_set(v_reuseFailAlloc_58_, 2, v_stop_35_);
v___x_49_ = v_reuseFailAlloc_58_;
goto v_reusejp_48_;
}
v_reusejp_48_:
{
uint8_t v___x_50_; 
v___x_50_ = lean_unbox(v_a_44_);
if (v___x_50_ == 0)
{
lean_object* v___x_52_; 
lean_dec(v___x_45_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 1, v___x_49_);
v___x_52_ = v___x_31_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_fst_29_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v___x_49_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
v_a_21_ = v___x_52_;
goto v___jp_20_;
}
}
else
{
lean_object* v___x_54_; lean_object* v___x_56_; 
v___x_54_ = lean_array_push(v_fst_29_, v___x_45_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 1, v___x_49_);
lean_ctor_set(v___x_31_, 0, v___x_54_);
v___x_56_ = v___x_31_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v___x_54_);
lean_ctor_set(v_reuseFailAlloc_57_, 1, v___x_49_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
v_a_21_ = v___x_56_;
goto v___jp_20_;
}
}
}
}
}
}
}
v___jp_20_:
{
size_t v___x_22_; size_t v___x_23_; 
v___x_22_ = ((size_t)1ULL);
v___x_23_ = lean_usize_add(v_i_17_, v___x_22_);
v_i_17_ = v___x_23_;
v_b_18_ = v_a_21_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg___boxed(lean_object* v_as_64_, lean_object* v_sz_65_, lean_object* v_i_66_, lean_object* v_b_67_, lean_object* v___y_68_){
_start:
{
size_t v_sz_boxed_69_; size_t v_i_boxed_70_; lean_object* v_res_71_; 
v_sz_boxed_69_ = lean_unbox_usize(v_sz_65_);
lean_dec(v_sz_65_);
v_i_boxed_70_ = lean_unbox_usize(v_i_66_);
lean_dec(v_i_66_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg(v_as_64_, v_sz_boxed_69_, v_i_boxed_70_, v_b_67_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec_ref(v_as_64_);
return v_res_71_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg(lean_object* v_a_72_, lean_object* v_x_73_){
_start:
{
if (!lean_is_scalar(v_x_73_))
{
lean_object* v_key_75_; lean_object* v_tail_76_; uint8_t v___x_77_; 
v_key_75_ = lean_ctor_get(v_x_73_, 0);
v_tail_76_ = lean_ctor_get(v_x_73_, 2);
v___x_77_ = l_Lean_instBEqFVarId_beq(v_key_75_, v_a_72_);
if (v___x_77_ == 0)
{
v_x_73_ = v_tail_76_;
goto _start;
}
else
{
return v___x_77_;
}
}
else
{
uint8_t v___x_74_; 
v___x_74_ = 0;
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg___boxed(lean_object* v_a_79_, lean_object* v_x_80_){
_start:
{
uint8_t v_res_81_; lean_object* v_r_82_; 
v_res_81_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg(v_a_79_, v_x_80_);
lean_dec(v_x_80_);
lean_dec(v_a_79_);
v_r_82_ = lean_box(v_res_81_);
return v_r_82_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg(lean_object* v_m_83_, lean_object* v_a_84_){
_start:
{
lean_object* v_buckets_85_; lean_object* v___x_86_; uint64_t v___x_87_; uint64_t v___x_88_; uint64_t v___x_89_; uint64_t v_fold_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v___x_93_; size_t v___x_94_; size_t v___x_95_; size_t v___x_96_; size_t v___x_97_; size_t v___x_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v_buckets_85_ = lean_ctor_get(v_m_83_, 1);
v___x_86_ = lean_array_get_size(v_buckets_85_);
v___x_87_ = l_Lean_instHashableFVarId_hash(v_a_84_);
v___x_88_ = 32ULL;
v___x_89_ = lean_uint64_shift_right(v___x_87_, v___x_88_);
v_fold_90_ = lean_uint64_xor(v___x_87_, v___x_89_);
v___x_91_ = 16ULL;
v___x_92_ = lean_uint64_shift_right(v_fold_90_, v___x_91_);
v___x_93_ = lean_uint64_xor(v_fold_90_, v___x_92_);
v___x_94_ = lean_uint64_to_usize(v___x_93_);
v___x_95_ = lean_usize_of_nat(v___x_86_);
v___x_96_ = ((size_t)1ULL);
v___x_97_ = lean_usize_sub(v___x_95_, v___x_96_);
v___x_98_ = lean_usize_land(v___x_94_, v___x_97_);
v___x_99_ = lean_array_uget_borrowed(v_buckets_85_, v___x_98_);
v___x_100_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg(v_a_84_, v___x_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg___boxed(lean_object* v_m_101_, lean_object* v_a_102_){
_start:
{
uint8_t v_res_103_; lean_object* v_r_104_; 
v_res_103_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg(v_m_101_, v_a_102_);
lean_dec(v_a_102_);
lean_dec_ref(v_m_101_);
v_r_104_ = lean_box(v_res_103_);
return v_r_104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg(lean_object* v_as_105_, size_t v_sz_106_, size_t v_i_107_, lean_object* v_b_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_a_112_; uint8_t v___x_117_; 
v___x_117_ = lean_usize_dec_lt(v_i_107_, v_sz_106_);
if (v___x_117_ == 0)
{
uint8_t v_tag_118_; 
v_tag_118_ = 0;
struct lean_results_1 _res = {v_b_108_, v_tag_118_};
return _res;
}
else
{
lean_object* v_snd_119_; lean_object* v_fst_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_156_; 
v_snd_119_ = lean_ctor_get(v_b_108_, 1);
v_fst_120_ = lean_ctor_get(v_b_108_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v_b_108_);
if (v_isSharedCheck_156_ == 0)
{
v___x_122_ = v_b_108_;
v_isShared_123_ = v_isSharedCheck_156_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_snd_119_);
lean_inc(v_fst_120_);
lean_dec(v_b_108_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_156_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v_fst_124_; lean_object* v_snd_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_155_; 
v_fst_124_ = lean_ctor_get(v_snd_119_, 0);
v_snd_125_ = lean_ctor_get(v_snd_119_, 1);
v_isSharedCheck_155_ = !lean_is_exclusive(v_snd_119_);
if (v_isSharedCheck_155_ == 0)
{
v___x_127_ = v_snd_119_;
v_isShared_128_ = v_isSharedCheck_155_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_snd_125_);
lean_inc(v_fst_124_);
lean_dec(v_snd_119_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_155_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v_a_129_; lean_object* v_fvarId_130_; lean_object* v_type_131_; uint8_t v___x_132_; 
v_a_129_ = lean_array_uget_borrowed(v_as_105_, v_i_107_);
v_fvarId_130_ = lean_ctor_get(v_a_129_, 0);
v_type_131_ = lean_ctor_get(v_a_129_, 2);
v___x_132_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg(v_fst_120_, v_fvarId_130_);
if (v___x_132_ == 0)
{
uint8_t v___x_133_; lean_object* v___y_134_; uint8_t v___y_135_; 
v___x_133_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParam___redArg(v___x_133_, v_a_129_, v___y_109_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
if (v___y_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_139_; 
lean_dec(v___y_134_);
v___x_136_ = lean_box(v___x_132_);
v___x_137_ = lean_array_push(v_fst_124_, v___x_136_);
if (v_isShared_128_ == 0)
{
lean_ctor_set(v___x_127_, 0, v___x_137_);
v___x_139_ = v___x_127_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v___x_137_);
lean_ctor_set(v_reuseFailAlloc_143_, 1, v_snd_125_);
v___x_139_ = v_reuseFailAlloc_143_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
lean_object* v___x_141_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_139_);
v___x_141_ = v___x_122_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_fst_120_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v___x_139_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
v_a_112_ = v___x_141_;
goto v___jp_111_;
}
}
}
else
{
uint8_t v_tag_144_; 
lean_del_object(v___x_127_);
lean_dec(v_snd_125_);
lean_dec(v_fst_124_);
lean_del_object(v___x_122_);
lean_dec(v_fst_120_);
v_tag_144_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_144_};
return _res;
}
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; 
lean_inc_ref(v_type_131_);
v___x_145_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_collectType(v_type_131_, v_fst_120_);
v___x_146_ = lean_box(v___x_132_);
v___x_147_ = lean_array_push(v_fst_124_, v___x_146_);
lean_inc(v_a_129_);
v___x_148_ = lean_array_push(v_snd_125_, v_a_129_);
if (v_isShared_128_ == 0)
{
lean_ctor_set(v___x_127_, 1, v___x_148_);
lean_ctor_set(v___x_127_, 0, v___x_147_);
v___x_150_ = v___x_127_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___x_148_);
v___x_150_ = v_reuseFailAlloc_154_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_object* v___x_152_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_150_);
lean_ctor_set(v___x_122_, 0, v___x_145_);
v___x_152_ = v___x_122_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v___x_150_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
v_a_112_ = v___x_152_;
goto v___jp_111_;
}
}
}
}
}
}
v___jp_111_:
{
size_t v___x_113_; size_t v___x_114_; 
v___x_113_ = ((size_t)1ULL);
v___x_114_ = lean_usize_add(v_i_107_, v___x_113_);
v_i_107_ = v___x_114_;
v_b_108_ = v_a_112_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg___boxed(lean_object* v_as_157_, lean_object* v_sz_158_, lean_object* v_i_159_, lean_object* v_b_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
size_t v_sz_boxed_163_; size_t v_i_boxed_164_; lean_object* v_res_165_; 
v_sz_boxed_163_ = lean_unbox_usize(v_sz_158_);
lean_dec(v_sz_158_);
v_i_boxed_164_ = lean_unbox_usize(v_i_159_);
lean_dec(v_i_159_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg(v_as_157_, v_sz_boxed_163_, v_i_boxed_164_, v_b_160_, v___y_161_);
v_res_165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_165_, 0, _res.v0);
}
lean_dec(v___y_161_);
lean_dec_ref(v_as_157_);
return v_res_165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ReduceJpArity_reduce(lean_object* v_code_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
switch(lean_ptr_tag(v_code_172_))
{
case 0:
{
lean_object* v_decl_179_; lean_object* v_k_180_; lean_object* v___y_181_; uint8_t v___y_182_; 
v_decl_179_ = lean_ctor_get(v_code_172_, 0);
v_k_180_ = lean_ctor_get(v_code_172_, 1);
lean_inc_ref(v_k_180_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_k_180_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_181_ = _res.v0;
v___y_182_ = _res.v1;
}
if (v___y_182_ == 0)
{
size_t v___x_183_; size_t v___x_184_; uint8_t v___x_185_; 
v___x_183_ = lean_ptr_addr(v_k_180_);
v___x_184_ = lean_ptr_addr(v___y_181_);
v___x_185_ = lean_usize_dec_eq(v___x_183_, v___x_184_);
if (v___x_185_ == 0)
{
lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_193_; 
lean_inc_ref(v_decl_179_);
v_isSharedCheck_193_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_193_ == 0)
{
lean_object* v_unused_194_; lean_object* v_unused_195_; 
v_unused_194_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_194_);
v_unused_195_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_195_);
v___x_187_ = v_code_172_;
v_isShared_188_ = v_isSharedCheck_193_;
goto v_resetjp_186_;
}
else
{
lean_dec(v_code_172_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_193_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___y_181_);
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_decl_179_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v___y_181_);
v___x_190_ = v_reuseFailAlloc_192_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
uint8_t v_tag_191_; 
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
}
}
else
{
size_t v___x_196_; size_t v___x_197_; uint8_t v___x_198_; 
v___x_196_ = lean_ptr_addr(v_decl_179_);
v___x_197_ = lean_ptr_addr(v_decl_179_);
v___x_198_ = lean_usize_dec_eq(v___x_196_, v___x_197_);
if (v___x_198_ == 0)
{
lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_206_; 
lean_inc_ref(v_decl_179_);
v_isSharedCheck_206_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_206_ == 0)
{
lean_object* v_unused_207_; lean_object* v_unused_208_; 
v_unused_207_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_208_);
v___x_200_ = v_code_172_;
v_isShared_201_ = v_isSharedCheck_206_;
goto v_resetjp_199_;
}
else
{
lean_dec(v_code_172_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_206_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 1, v___y_181_);
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_decl_179_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___y_181_);
v___x_203_ = v_reuseFailAlloc_205_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
uint8_t v_tag_204_; 
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
}
}
else
{
uint8_t v_tag_209_; 
lean_dec(v___y_181_);
v_tag_209_ = 0;
struct lean_results_1 _res = {v_code_172_, v_tag_209_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_172_, 2);
struct lean_results_1 _res = {v___y_181_, v___y_182_};
return _res;
}
}
case 1:
{
lean_object* v_decl_210_; lean_object* v_k_211_; lean_object* v_params_212_; lean_object* v_type_213_; lean_object* v_value_214_; uint8_t v___x_215_; lean_object* v___y_216_; uint8_t v___y_217_; 
v_decl_210_ = lean_ctor_get(v_code_172_, 0);
v_k_211_ = lean_ctor_get(v_code_172_, 1);
v_params_212_ = lean_ctor_get(v_decl_210_, 2);
v_type_213_ = lean_ctor_get(v_decl_210_, 3);
v_value_214_ = lean_ctor_get(v_decl_210_, 4);
v___x_215_ = 0;
lean_inc_ref(v_value_214_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_value_214_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
if (v___y_217_ == 0)
{
lean_object* v___y_218_; uint8_t v___y_219_; 
lean_inc_ref(v_params_212_);
lean_inc_ref(v_type_213_);
lean_inc_ref(v_decl_210_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_215_, v_decl_210_, v_type_213_, v_params_212_, v___y_216_, v_a_175_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
lean_object* v___y_220_; uint8_t v___y_221_; 
lean_inc_ref(v_k_211_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_k_211_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
size_t v___x_222_; size_t v___x_223_; uint8_t v___x_224_; 
v___x_222_ = lean_ptr_addr(v_k_211_);
v___x_223_ = lean_ptr_addr(v___y_220_);
v___x_224_ = lean_usize_dec_eq(v___x_222_, v___x_223_);
if (v___x_224_ == 0)
{
lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_232_; 
v_isSharedCheck_232_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_232_ == 0)
{
lean_object* v_unused_233_; lean_object* v_unused_234_; 
v_unused_233_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_233_);
v_unused_234_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_234_);
v___x_226_ = v_code_172_;
v_isShared_227_ = v_isSharedCheck_232_;
goto v_resetjp_225_;
}
else
{
lean_dec(v_code_172_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_232_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_229_; 
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 1, v___y_220_);
lean_ctor_set(v___x_226_, 0, v___y_218_);
v___x_229_ = v___x_226_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___y_218_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v___y_220_);
v___x_229_ = v_reuseFailAlloc_231_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
uint8_t v_tag_230_; 
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
}
}
else
{
size_t v___x_235_; size_t v___x_236_; uint8_t v___x_237_; 
v___x_235_ = lean_ptr_addr(v_decl_210_);
v___x_236_ = lean_ptr_addr(v___y_218_);
v___x_237_ = lean_usize_dec_eq(v___x_235_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_245_; 
v_isSharedCheck_245_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_245_ == 0)
{
lean_object* v_unused_246_; lean_object* v_unused_247_; 
v_unused_246_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_246_);
v_unused_247_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_247_);
v___x_239_ = v_code_172_;
v_isShared_240_ = v_isSharedCheck_245_;
goto v_resetjp_238_;
}
else
{
lean_dec(v_code_172_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_245_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_242_; 
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 1, v___y_220_);
lean_ctor_set(v___x_239_, 0, v___y_218_);
v___x_242_ = v___x_239_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___y_218_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v___y_220_);
v___x_242_ = v_reuseFailAlloc_244_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
uint8_t v_tag_243_; 
v_tag_243_ = 0;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
}
}
else
{
uint8_t v_tag_248_; 
lean_dec(v___y_220_);
lean_dec(v___y_218_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v_code_172_, v_tag_248_};
return _res;
}
}
}
else
{
lean_dec(v___y_218_);
lean_dec_ref_known(v_code_172_, 2);
struct lean_results_1 _res = {v___y_220_, v___y_221_};
return _res;
}
}
else
{
uint8_t v_tag_249_; 
lean_dec_ref_known(v_code_172_, 2);
v_tag_249_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_249_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_172_, 2);
struct lean_results_1 _res = {v___y_216_, v___y_217_};
return _res;
}
}
case 2:
{
lean_object* v_decl_250_; lean_object* v_k_251_; lean_object* v_params_252_; lean_object* v_type_253_; lean_object* v_value_254_; lean_object* v___x_255_; uint8_t v___x_256_; lean_object* v___y_257_; uint8_t v___y_258_; 
v_decl_250_ = lean_ctor_get(v_code_172_, 0);
v_k_251_ = lean_ctor_get(v_code_172_, 1);
v_params_252_ = lean_ctor_get(v_decl_250_, 2);
v_type_253_ = lean_ctor_get(v_decl_250_, 3);
v_value_254_ = lean_ctor_get(v_decl_250_, 4);
v___x_255_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_256_ = 0;
lean_inc_ref(v_value_254_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_value_254_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_257_ = _res.v0;
v___y_258_ = _res.v1;
}
if (v___y_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; size_t v_sz_263_; size_t v___x_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
lean_inc(v___y_257_);
v___x_259_ = l_Lean_Compiler_LCNF_Code_collectUsed(v___x_256_, v___y_257_, v___x_255_);
lean_inc_ref(v_params_252_);
v___x_260_ = l_Array_reverse___redArg(v_params_252_);
v___x_261_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__1));
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_259_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
v_sz_263_ = lean_array_size(v___x_260_);
v___x_264_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg(v___x_260_, v_sz_263_, v___x_264_, v___x_262_, v_a_175_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
lean_dec_ref(v___x_260_);
if (v___y_266_ == 0)
{
lean_object* v_snd_267_; lean_object* v_fst_268_; lean_object* v_snd_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v_snd_267_ = lean_ctor_get(v___y_265_, 1);
lean_inc(v_snd_267_);
lean_dec(v___y_265_);
v_fst_268_ = lean_ctor_get(v_snd_267_, 0);
lean_inc(v_fst_268_);
v_snd_269_ = lean_ctor_get(v_snd_267_, 1);
lean_inc(v_snd_269_);
lean_dec(v_snd_267_);
v___x_270_ = l_Array_reverse___redArg(v_snd_269_);
v___x_271_ = lean_array_get_size(v___x_270_);
v___x_272_ = lean_array_get_size(v_params_252_);
v___x_273_ = lean_nat_dec_eq(v___x_271_, v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_295_; 
lean_inc_ref(v_k_251_);
lean_inc_ref(v_decl_250_);
v_isSharedCheck_295_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_295_ == 0)
{
lean_object* v_unused_296_; lean_object* v_unused_297_; 
v_unused_296_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_297_);
v___x_275_ = v_code_172_;
v_isShared_276_ = v_isSharedCheck_295_;
goto v_resetjp_274_;
}
else
{
lean_dec(v_code_172_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_295_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; lean_object* v___y_278_; uint8_t v___y_279_; 
v___x_277_ = l_Array_reverse___redArg(v_fst_268_);
lean_inc(v___y_257_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v___x_256_, v___y_257_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
if (v___y_279_ == 0)
{
lean_object* v___y_280_; uint8_t v___y_281_; 
lean_inc_ref(v___x_270_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkForallParams(v___x_256_, v___x_270_, v___y_278_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
lean_dec(v___y_278_);
if (v___y_281_ == 0)
{
lean_object* v___y_282_; uint8_t v___y_283_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_256_, v_decl_250_, v___y_280_, v___x_270_, v___y_257_, v_a_175_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
lean_object* v_fvarId_284_; lean_object* v___x_285_; lean_object* v___y_286_; uint8_t v___y_287_; 
v_fvarId_284_ = lean_ctor_get(v___y_282_, 0);
lean_inc(v_a_173_);
lean_inc(v_fvarId_284_);
v___x_285_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_284_, v___x_277_, v_a_173_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_k_251_, v___x_285_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
lean_dec(v___x_285_);
if (v___y_287_ == 0)
{
lean_object* v___x_289_; 
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 1, v___y_286_);
lean_ctor_set(v___x_275_, 0, v___y_282_);
v___x_289_ = v___x_275_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___y_282_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v___y_286_);
v___x_289_ = v_reuseFailAlloc_291_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
uint8_t v_tag_290_; 
v_tag_290_ = 0;
struct lean_results_1 _res = {v___x_289_, v_tag_290_};
return _res;
}
}
else
{
lean_dec(v___y_282_);
lean_del_object(v___x_275_);
struct lean_results_1 _res = {v___y_286_, v___y_287_};
return _res;
}
}
else
{
uint8_t v_tag_292_; 
lean_dec_ref(v___x_277_);
lean_del_object(v___x_275_);
lean_dec_ref(v_k_251_);
v_tag_292_ = 1;
struct lean_results_1 _res = {v___y_282_, v_tag_292_};
return _res;
}
}
else
{
uint8_t v_tag_293_; 
lean_dec_ref(v___x_277_);
lean_del_object(v___x_275_);
lean_dec_ref(v___x_270_);
lean_dec(v___y_257_);
lean_dec_ref(v_k_251_);
lean_dec_ref(v_decl_250_);
v_tag_293_ = 1;
struct lean_results_1 _res = {v___y_280_, v_tag_293_};
return _res;
}
}
else
{
uint8_t v_tag_294_; 
lean_dec_ref(v___x_277_);
lean_del_object(v___x_275_);
lean_dec_ref(v___x_270_);
lean_dec(v___y_257_);
lean_dec_ref(v_k_251_);
lean_dec_ref(v_decl_250_);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___y_278_, v_tag_294_};
return _res;
}
}
}
else
{
lean_object* v___y_298_; uint8_t v___y_299_; 
lean_dec_ref(v___x_270_);
lean_dec(v_fst_268_);
lean_inc_ref(v_params_252_);
lean_inc_ref(v_type_253_);
lean_inc_ref(v_decl_250_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_256_, v_decl_250_, v_type_253_, v_params_252_, v___y_257_, v_a_175_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
lean_object* v___y_300_; uint8_t v___y_301_; 
lean_inc_ref(v_k_251_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_k_251_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
size_t v___x_302_; size_t v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_ptr_addr(v_k_251_);
v___x_303_ = lean_ptr_addr(v___y_300_);
v___x_304_ = lean_usize_dec_eq(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_312_; 
v_isSharedCheck_312_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_312_ == 0)
{
lean_object* v_unused_313_; lean_object* v_unused_314_; 
v_unused_313_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_313_);
v_unused_314_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_314_);
v___x_306_ = v_code_172_;
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
else
{
lean_dec(v_code_172_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_309_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 1, v___y_300_);
lean_ctor_set(v___x_306_, 0, v___y_298_);
v___x_309_ = v___x_306_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___y_298_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v___y_300_);
v___x_309_ = v_reuseFailAlloc_311_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
uint8_t v_tag_310_; 
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
}
}
else
{
size_t v___x_315_; size_t v___x_316_; uint8_t v___x_317_; 
v___x_315_ = lean_ptr_addr(v_decl_250_);
v___x_316_ = lean_ptr_addr(v___y_298_);
v___x_317_ = lean_usize_dec_eq(v___x_315_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_325_; 
v_isSharedCheck_325_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; lean_object* v_unused_327_; 
v_unused_326_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_326_);
v_unused_327_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_327_);
v___x_319_ = v_code_172_;
v_isShared_320_ = v_isSharedCheck_325_;
goto v_resetjp_318_;
}
else
{
lean_dec(v_code_172_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_325_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_322_; 
if (v_isShared_320_ == 0)
{
lean_ctor_set(v___x_319_, 1, v___y_300_);
lean_ctor_set(v___x_319_, 0, v___y_298_);
v___x_322_ = v___x_319_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___y_298_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v___y_300_);
v___x_322_ = v_reuseFailAlloc_324_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
uint8_t v_tag_323_; 
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
}
else
{
uint8_t v_tag_328_; 
lean_dec(v___y_300_);
lean_dec(v___y_298_);
v_tag_328_ = 0;
struct lean_results_1 _res = {v_code_172_, v_tag_328_};
return _res;
}
}
}
else
{
lean_dec(v___y_298_);
lean_dec_ref_known(v_code_172_, 2);
struct lean_results_1 _res = {v___y_300_, v___y_301_};
return _res;
}
}
else
{
uint8_t v_tag_329_; 
lean_dec_ref_known(v_code_172_, 2);
v_tag_329_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_329_};
return _res;
}
}
}
else
{
uint8_t v_tag_330_; 
lean_dec(v___y_257_);
lean_dec_ref_known(v_code_172_, 2);
v_tag_330_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_330_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_172_, 2);
struct lean_results_1 _res = {v___y_257_, v___y_258_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_331_; lean_object* v_args_332_; lean_object* v___x_333_; 
v_fvarId_331_ = lean_ctor_get(v_code_172_, 0);
v_args_332_ = lean_ctor_get(v_code_172_, 1);
v___x_333_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg(v_a_173_, v_fvarId_331_);
if (lean_obj_tag(v___x_333_) == 1)
{
lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_353_; 
lean_inc_ref(v_args_332_);
lean_inc(v_fvarId_331_);
v_isSharedCheck_353_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_353_ == 0)
{
lean_object* v_unused_354_; lean_object* v_unused_355_; 
v_unused_354_ = lean_ctor_get(v_code_172_, 1);
lean_dec(v_unused_354_);
v_unused_355_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_355_);
v___x_335_ = v_code_172_;
v_isShared_336_ = v_isSharedCheck_353_;
goto v_resetjp_334_;
}
else
{
lean_dec(v_code_172_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_353_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v_val_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; size_t v_sz_343_; size_t v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v_val_337_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_val_337_);
lean_dec_ref_known(v___x_333_, 1);
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceJpArity_reduce___closed__2));
v___x_340_ = lean_array_get_size(v_args_332_);
v___x_341_ = l_Array_toSubarray___redArg(v_args_332_, v___x_338_, v___x_340_);
v___x_342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_342_, 0, v___x_339_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
v_sz_343_ = lean_array_size(v_val_337_);
v___x_344_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg(v_val_337_, v_sz_343_, v___x_344_, v___x_342_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
lean_dec(v_val_337_);
if (v___y_346_ == 0)
{
lean_object* v_fst_347_; lean_object* v___x_349_; 
v_fst_347_ = lean_ctor_get(v___y_345_, 0);
lean_inc(v_fst_347_);
lean_dec(v___y_345_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 1, v_fst_347_);
v___x_349_ = v___x_335_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v_fvarId_331_);
lean_ctor_set(v_reuseFailAlloc_351_, 1, v_fst_347_);
v___x_349_ = v_reuseFailAlloc_351_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
uint8_t v_tag_350_; 
v_tag_350_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_350_};
return _res;
}
}
else
{
uint8_t v_tag_352_; 
lean_del_object(v___x_335_);
lean_dec(v_fvarId_331_);
v_tag_352_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_352_};
return _res;
}
}
}
else
{
uint8_t v_tag_356_; 
lean_dec(v___x_333_);
v_tag_356_ = 0;
struct lean_results_1 _res = {v_code_172_, v_tag_356_};
return _res;
}
}
case 4:
{
lean_object* v_cases_357_; lean_object* v_typeName_358_; lean_object* v_resultType_359_; lean_object* v_discr_360_; lean_object* v_alts_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_385_; 
v_cases_357_ = lean_ctor_get(v_code_172_, 0);
lean_inc_ref(v_cases_357_);
v_typeName_358_ = lean_ctor_get(v_cases_357_, 0);
v_resultType_359_ = lean_ctor_get(v_cases_357_, 1);
v_discr_360_ = lean_ctor_get(v_cases_357_, 2);
v_alts_361_ = lean_ctor_get(v_cases_357_, 3);
v_isSharedCheck_385_ = !lean_is_exclusive(v_cases_357_);
if (v_isSharedCheck_385_ == 0)
{
v___x_363_ = v_cases_357_;
v_isShared_364_ = v_isSharedCheck_385_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_alts_361_);
lean_inc(v_discr_360_);
lean_inc(v_resultType_359_);
lean_inc(v_typeName_358_);
lean_dec(v_cases_357_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_385_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_365_; lean_object* v___y_366_; uint8_t v___y_367_; 
v___x_365_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_361_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__4(v___x_365_, v_alts_361_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v___y_366_ = _res.v0;
v___y_367_ = _res.v1;
}
if (v___y_367_ == 0)
{
size_t v___x_368_; size_t v___x_369_; uint8_t v___x_370_; 
v___x_368_ = lean_ptr_addr(v_alts_361_);
lean_dec_ref(v_alts_361_);
v___x_369_ = lean_ptr_addr(v___y_366_);
v___x_370_ = lean_usize_dec_eq(v___x_368_, v___x_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_381_; 
v_isSharedCheck_381_ = !lean_is_exclusive(v_code_172_);
if (v_isSharedCheck_381_ == 0)
{
lean_object* v_unused_382_; 
v_unused_382_ = lean_ctor_get(v_code_172_, 0);
lean_dec(v_unused_382_);
v___x_372_ = v_code_172_;
v_isShared_373_ = v_isSharedCheck_381_;
goto v_resetjp_371_;
}
else
{
lean_dec(v_code_172_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_381_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_375_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 3, v___y_366_);
v___x_375_ = v___x_363_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_typeName_358_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_resultType_359_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_discr_360_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v___y_366_);
v___x_375_ = v_reuseFailAlloc_380_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_377_; 
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v___x_375_);
v___x_377_ = v___x_372_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_379_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
uint8_t v_tag_378_; 
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_383_; 
lean_dec(v___y_366_);
lean_del_object(v___x_363_);
lean_dec(v_discr_360_);
lean_dec_ref(v_resultType_359_);
lean_dec(v_typeName_358_);
v_tag_383_ = 0;
struct lean_results_1 _res = {v_code_172_, v_tag_383_};
return _res;
}
}
else
{
uint8_t v_tag_384_; 
lean_del_object(v___x_363_);
lean_dec_ref(v_alts_361_);
lean_dec(v_discr_360_);
lean_dec_ref(v_resultType_359_);
lean_dec(v_typeName_358_);
lean_dec_ref_known(v_code_172_, 1);
v_tag_384_ = 1;
struct lean_results_1 _res = {v___y_366_, v_tag_384_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_386_; 
v_tag_386_ = 0;
struct lean_results_1 _res = {v_code_172_, v_tag_386_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__4(lean_object* v_i_387_, lean_object* v_as_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_395_ = lean_array_get_size(v_as_388_);
v___x_396_ = lean_nat_dec_lt(v_i_387_, v___x_395_);
if (v___x_396_ == 0)
{
uint8_t v_tag_397_; 
lean_dec(v_i_387_);
v_tag_397_ = 0;
struct lean_results_1 _res = {v_as_388_, v_tag_397_};
return _res;
}
else
{
lean_object* v_a_398_; lean_object* v___y_400_; 
v_a_398_ = lean_array_fget_borrowed(v_as_388_, v_i_387_);
switch(lean_obj_tag(v_a_398_))
{
case 0:
{
lean_object* v_code_417_; 
v_code_417_ = lean_ctor_get(v_a_398_, 2);
lean_inc_ref(v_code_417_);
v___y_400_ = v_code_417_;
goto v___jp_399_;
}
case 1:
{
lean_object* v_code_418_; 
v_code_418_ = lean_ctor_get(v_a_398_, 1);
lean_inc_ref(v_code_418_);
v___y_400_ = v_code_418_;
goto v___jp_399_;
}
case 2:
{
lean_object* v_code_419_; 
v_code_419_ = lean_ctor_get(v_a_398_, 0);
lean_inc_ref(v_code_419_);
v___y_400_ = v_code_419_;
goto v___jp_399_;
}
default: LEAN_UNREACHABLE();
}
v___jp_399_:
{
lean_object* v___y_401_; uint8_t v___y_402_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v___y_400_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
lean_object* v___x_403_; size_t v___x_404_; size_t v___x_405_; uint8_t v___x_406_; 
lean_inc(v_a_398_);
v___x_403_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_398_, v___y_401_);
v___x_404_ = lean_ptr_addr(v_a_398_);
v___x_405_ = lean_ptr_addr(v___x_403_);
v___x_406_ = lean_usize_dec_eq(v___x_404_, v___x_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = lean_unsigned_to_nat(1u);
v___x_408_ = lean_nat_add(v_i_387_, v___x_407_);
v___x_409_ = lean_array_fset(v_as_388_, v_i_387_, v___x_403_);
lean_dec(v_i_387_);
v_i_387_ = v___x_408_;
v_as_388_ = v___x_409_;
goto _start;
}
else
{
lean_object* v___x_412_; lean_object* v___x_413_; 
lean_dec_ref(v___x_403_);
v___x_412_ = lean_unsigned_to_nat(1u);
v___x_413_ = lean_nat_add(v_i_387_, v___x_412_);
lean_dec(v_i_387_);
v_i_387_ = v___x_413_;
goto _start;
}
}
else
{
uint8_t v_tag_416_; 
lean_dec_ref(v_as_388_);
lean_dec(v_i_387_);
v_tag_416_ = 1;
struct lean_results_1 _res = {v___y_401_, v_tag_416_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__4___boxed(lean_object* v_i_420_, lean_object* v_as_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v_res_428_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__4(v_i_420_, v_as_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
v_res_428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_428_, 0, _res.v0);
}
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
lean_dec(v___y_422_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ReduceJpArity_reduce___boxed(lean_object* v_code_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceJpArity_reduce(v_code_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
return v_res_436_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0(lean_object* v_00_u03b2_437_, lean_object* v_m_438_, lean_object* v_a_439_){
_start:
{
uint8_t v___x_440_; 
v___x_440_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___redArg(v_m_438_, v_a_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0___boxed(lean_object* v_00_u03b2_441_, lean_object* v_m_442_, lean_object* v_a_443_){
_start:
{
uint8_t v_res_444_; lean_object* v_r_445_; 
v_res_444_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0(v_00_u03b2_441_, v_m_442_, v_a_443_);
lean_dec(v_a_443_);
lean_dec_ref(v_m_442_);
v_r_445_ = lean_box(v_res_444_);
return v_r_445_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1(lean_object* v_as_446_, size_t v_sz_447_, size_t v_i_448_, lean_object* v_b_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___redArg(v_as_446_, v_sz_447_, v_i_448_, v_b_449_, v___y_452_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1___boxed(lean_object* v_as_458_, lean_object* v_sz_459_, lean_object* v_i_460_, lean_object* v_b_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
size_t v_sz_boxed_468_; size_t v_i_boxed_469_; lean_object* v_res_470_; 
v_sz_boxed_468_ = lean_unbox_usize(v_sz_459_);
lean_dec(v_sz_459_);
v_i_boxed_469_ = lean_unbox_usize(v_i_460_);
lean_dec(v_i_460_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__1(v_as_458_, v_sz_boxed_468_, v_i_boxed_469_, v_b_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_);
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec_ref(v_as_458_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2(lean_object* v_00_u03b4_471_, lean_object* v_t_472_, lean_object* v_k_473_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___redArg(v_t_472_, v_k_473_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2___boxed(lean_object* v_00_u03b4_475_, lean_object* v_t_476_, lean_object* v_k_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__2(v_00_u03b4_475_, v_t_476_, v_k_477_);
lean_dec(v_k_477_);
lean_dec(v_t_476_);
return v_res_478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3(lean_object* v_as_479_, size_t v_sz_480_, size_t v_i_481_, lean_object* v_b_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___redArg(v_as_479_, v_sz_480_, v_i_481_, v_b_482_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3___boxed(lean_object* v_as_491_, lean_object* v_sz_492_, lean_object* v_i_493_, lean_object* v_b_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
size_t v_sz_boxed_501_; size_t v_i_boxed_502_; lean_object* v_res_503_; 
v_sz_boxed_501_ = lean_unbox_usize(v_sz_492_);
lean_dec(v_sz_492_);
v_i_boxed_502_ = lean_unbox_usize(v_i_493_);
lean_dec(v_i_493_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__3(v_as_491_, v_sz_boxed_501_, v_i_boxed_502_, v_b_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v___y_495_);
lean_dec_ref(v_as_491_);
return v_res_503_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0(lean_object* v_00_u03b2_504_, lean_object* v_a_505_, lean_object* v_x_506_){
_start:
{
uint8_t v___x_507_; 
v___x_507_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___redArg(v_a_505_, v_x_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0___boxed(lean_object* v_00_u03b2_508_, lean_object* v_a_509_, lean_object* v_x_510_){
_start:
{
uint8_t v_res_511_; lean_object* v_r_512_; 
v_res_511_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_ReduceJpArity_reduce_spec__0_spec__0(v_00_u03b2_508_, v_a_509_, v_x_510_);
lean_dec(v_x_510_);
lean_dec(v_a_509_);
v_r_512_ = lean_box(v_res_511_);
return v_r_512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg(lean_object* v_f_513_, lean_object* v_v_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
if (lean_ptr_tag(v_v_514_) == 0)
{
lean_object* v_code_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_533_; 
v_code_521_ = lean_ctor_get(v_v_514_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v_v_514_);
if (v_isSharedCheck_533_ == 0)
{
v___x_523_ = v_v_514_;
v_isShared_524_ = v_isSharedCheck_533_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_code_521_);
lean_dec(v_v_514_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_533_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_525_; 
lean_inc(v___y_519_);
lean_inc_ref(v___y_518_);
lean_inc(v___y_517_);
lean_inc_ref(v___y_516_);
lean_inc(v___y_515_);
v___x_525_ = lean_apply_7(v_f_513_, v_code_521_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, lean_box(0));
if (lean_ptr_tag(v___x_525_) == 0)
{
lean_object* v_a_526_; lean_object* v___x_528_; 
v_a_526_ = lean_ctor_get(v___x_525_, 0);
lean_inc(v_a_526_);
lean_dec_ref_known(v___x_525_, 1);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 0, v_a_526_);
v___x_528_ = v___x_523_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_526_);
v___x_528_ = v_reuseFailAlloc_530_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
uint8_t v_tag_529_; 
v_tag_529_ = 0;
struct lean_results_1 _res = {v___x_528_, v_tag_529_};
return _res;
}
}
else
{
lean_object* v_a_531_; uint8_t v_tag_532_; 
lean_del_object(v___x_523_);
v_a_531_ = lean_ctor_get(v___x_525_, 0);
lean_inc(v_a_531_);
lean_dec_ref_known(v___x_525_, 1);
v_tag_532_ = 1;
struct lean_results_1 _res = {v_a_531_, v_tag_532_};
return _res;
}
}
}
else
{
uint8_t v_tag_534_; 
lean_dec_ref(v_f_513_);
v_tag_534_ = 0;
struct lean_results_1 _res = {v_v_514_, v_tag_534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg___boxed(lean_object* v_f_535_, lean_object* v_v_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg(v_f_535_, v_v_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0(uint8_t v_pu_544_, lean_object* v_f_545_, lean_object* v_v_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg(v_f_545_, v_v_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___boxed(lean_object* v_pu_555_, lean_object* v_f_556_, lean_object* v_v_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
uint8_t v_pu_boxed_564_; lean_object* v_res_565_; 
v_pu_boxed_564_ = lean_unbox(v_pu_555_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0(v_pu_boxed_564_, v_f_556_, v_v_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v_res_565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_565_, 0, _res.v0);
}
lean_dec(v___y_562_);
lean_dec_ref(v___y_561_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
return v_res_565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceJpArity(lean_object* v_decl_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_){
_start:
{
lean_object* v_toSignature_573_; lean_object* v_value_574_; uint8_t v_recursive_575_; lean_object* v_inlineAttr_x3f_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_589_; 
v_toSignature_573_ = lean_ctor_get(v_decl_567_, 0);
v_value_574_ = lean_ctor_get(v_decl_567_, 1);
v_recursive_575_ = lean_ctor_get_uint8(v_decl_567_, sizeof(void*)*3);
v_inlineAttr_x3f_576_ = lean_ctor_get(v_decl_567_, 2);
v_isSharedCheck_589_ = !lean_is_exclusive(v_decl_567_);
if (v_isSharedCheck_589_ == 0)
{
v___x_578_ = v_decl_567_;
v_isShared_579_ = v_isSharedCheck_589_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_inlineAttr_x3f_576_);
lean_inc(v_value_574_);
lean_inc(v_toSignature_573_);
lean_dec(v_decl_567_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_589_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___y_582_; uint8_t v___y_583_; 
v___x_580_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceJpArity___closed__0));
v___x_581_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceJpArity_spec__0___redArg(v___x_580_, v_value_574_, v___x_581_, v_a_568_, v_a_569_, v_a_570_, v_a_571_);
v___y_582_ = _res.v0;
v___y_583_ = _res.v1;
}
if (v___y_583_ == 0)
{
lean_object* v___x_585_; 
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 1, v___y_582_);
v___x_585_ = v___x_578_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_toSignature_573_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v___y_582_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_inlineAttr_x3f_576_);
lean_ctor_set_uint8(v_reuseFailAlloc_587_, sizeof(void*)*3, v_recursive_575_);
v___x_585_ = v_reuseFailAlloc_587_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
uint8_t v_tag_586_; 
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
}
else
{
uint8_t v_tag_588_; 
lean_del_object(v___x_578_);
lean_dec(v_inlineAttr_x3f_576_);
lean_dec_ref(v_toSignature_573_);
v_tag_588_ = 1;
struct lean_results_1 _res = {v___y_582_, v_tag_588_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceJpArity___boxed(lean_object* v_decl_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceJpArity(v_decl_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0(uint8_t v_phase_601_, lean_object* v_h_602_){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_603_ = ((lean_object*)(l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__1));
v___x_604_ = ((lean_object*)(l_Lean_Compiler_LCNF_reduceJpArity___lam__0___closed__2));
v___x_605_ = lean_unsigned_to_nat(0u);
v___x_606_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_603_, v_phase_601_, v___x_604_, v___x_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity___lam__0___boxed(lean_object* v_phase_607_, lean_object* v_h_608_){
_start:
{
uint8_t v_phase_boxed_609_; lean_object* v_res_610_; 
v_phase_boxed_609_ = lean_unbox(v_phase_607_);
v_res_610_ = l_Lean_Compiler_LCNF_reduceJpArity___lam__0(v_phase_boxed_609_, v_h_608_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity(uint8_t v_phase_611_){
_start:
{
lean_object* v___x_612_; lean_object* v___f_613_; lean_object* v___x_614_; uint8_t v___x_615_; lean_object* v___x_616_; 
v___x_612_ = lean_box(v_phase_611_);
v___f_613_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_reduceJpArity___lam__0___boxed), 2, 1);
lean_closure_set(v___f_613_, 0, v___x_612_);
v___x_614_ = l_Lean_Compiler_LCNF_instInhabitedPass;
v___x_615_ = 0;
v___x_616_ = l_Lean_Compiler_LCNF_Phase_withPurityCheck___redArg(v___x_614_, v_phase_611_, v___x_615_, v___f_613_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceJpArity___boxed(lean_object* v_phase_617_){
_start:
{
uint8_t v_phase_boxed_618_; lean_object* v_res_619_; 
v_phase_boxed_618_ = lean_unbox(v_phase_617_);
v_res_619_ = l_Lean_Compiler_LCNF_reduceJpArity(v_phase_boxed_618_);
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_690_; uint8_t v___x_691_; lean_object* v___x_692_; 
v___x_690_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_));
v___x_691_ = 1;
v___x_692_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_690_, v___x_691_, v___x_692_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2____boxed(lean_object* v_a_695_){
_start:
{
lean_object* v_res_696_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2_();
v_res_696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_696_, 0, _res.v0);
}
return v_res_696_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ReduceJpArity(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ReduceJpArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceJpArity_563472653____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ReduceJpArity(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ReduceJpArity(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ReduceJpArity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ReduceJpArity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ReduceJpArity(builtin);
}
#ifdef __cplusplus
}
#endif
