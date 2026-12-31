// Lean compiler output
// Module: Lean.DeprecatedModule
// Imports: public import Lean.Compiler.ModPkgExt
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerModuleEnvExtension___redArg(lean_object*, lean_object*);
lean_object* l_Lean_ModuleEnvExtension_getStateByIdx_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lean_instInhabitedModuleData_default;
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedDeprecatedModuleEntry_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedDeprecatedModuleEntry_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedDeprecatedModuleEntry_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedDeprecatedModuleEntry_default = (const lean_object*)&l_Lean_instInhabitedDeprecatedModuleEntry_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedDeprecatedModuleEntry = (const lean_object*)&l_Lean_instInhabitedDeprecatedModuleEntry_default___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(227, 99, 57, 49, 46, 156, 253, 187)}};
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(63, 185, 113, 121, 126, 234, 80, 96)}};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__4_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "if true, generate warnings when importing deprecated modules"};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__4_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__4_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__5_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__4_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__5_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__5_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__6_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__6_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__6_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__6_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(219, 182, 224, 198, 198, 122, 225, 30)}};
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(46, 222, 165, 126, 146, 126, 79, 254)}};
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(102, 206, 7, 61, 37, 149, 52, 137)}};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_linter_deprecated_module;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "deprecatedModuleExt"};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__6_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__1_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(112, 167, 11, 228, 166, 253, 145, 197)}};
static const lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_deprecatedModuleExt;
LEAN_EXPORT lean_object* l_Lean_Environment_getDeprecatedModuleByIdx_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_getDeprecatedModuleByIdx_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_setDeprecatedModule___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_setDeprecatedModule(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "import "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Init"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 102, 12, 179, 200, 220, 30, 26)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_formatDeprecatedModuleWarning___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\n`"};
static const lean_object* l_Lean_formatDeprecatedModuleWarning___closed__0 = (const lean_object*)&l_Lean_formatDeprecatedModuleWarning___closed__0_value;
static const lean_string_object l_Lean_formatDeprecatedModuleWarning___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "` has been deprecated: please replace this import by\n\n"};
static const lean_object* l_Lean_formatDeprecatedModuleWarning___closed__1 = (const lean_object*)&l_Lean_formatDeprecatedModuleWarning___closed__1_value;
static const lean_string_object l_Lean_formatDeprecatedModuleWarning___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_formatDeprecatedModuleWarning___closed__2 = (const lean_object*)&l_Lean_formatDeprecatedModuleWarning___closed__2_value;
static const lean_array_object l_Lean_formatDeprecatedModuleWarning___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_formatDeprecatedModuleWarning___closed__3 = (const lean_object*)&l_Lean_formatDeprecatedModuleWarning___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_formatDeprecatedModuleWarning(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_formatDeprecatedModuleWarning___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0(lean_object* v_name_5_, lean_object* v_decl_6_, lean_object* v_ref_7_){
_start:
{
lean_object* v_defValue_9_; lean_object* v_descr_10_; lean_object* v_deprecation_x3f_11_; lean_object* v___x_12_; uint8_t v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v_defValue_9_ = lean_ctor_get(v_decl_6_, 0);
v_descr_10_ = lean_ctor_get(v_decl_6_, 1);
v_deprecation_x3f_11_ = lean_ctor_get(v_decl_6_, 2);
v___x_12_ = lean_alloc_ctor(1, 0, 1);
v___x_13_ = lean_unbox(v_defValue_9_);
lean_ctor_set_uint8(v___x_12_, 0, v___x_13_);
lean_inc(v_deprecation_x3f_11_);
lean_inc_ref(v_descr_10_);
lean_inc_n(v_name_5_, 2);
v___x_14_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_14_, 0, v_name_5_);
lean_ctor_set(v___x_14_, 1, v_ref_7_);
lean_ctor_set(v___x_14_, 2, v___x_12_);
lean_ctor_set(v___x_14_, 3, v_descr_10_);
lean_ctor_set(v___x_14_, 4, v_deprecation_x3f_11_);
v___x_15_ = lean_register_option(v_name_5_, v___x_14_);
if (lean_ptr_tag(v___x_15_) == 0)
{
lean_object* v___x_16_; uint8_t v_tag_17_; 
lean_dec_ref_known(v___x_15_, 1);
lean_inc(v_defValue_9_);
v___x_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_16_, 0, v_name_5_);
lean_ctor_set(v___x_16_, 1, v_defValue_9_);
v_tag_17_ = 0;
struct lean_results_1 _res = {v___x_16_, v_tag_17_};
return _res;
}
else
{
lean_object* v_a_18_; uint8_t v_tag_19_; 
lean_dec(v_name_5_);
v_a_18_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_18_);
lean_dec_ref_known(v___x_15_, 1);
v_tag_19_ = 1;
struct lean_results_1 _res = {v_a_18_, v_tag_19_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_20_, lean_object* v_decl_21_, lean_object* v_ref_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0(v_name_20_, v_decl_21_, v_ref_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec_ref(v_decl_21_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_45_ = ((lean_object*)(l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__3_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_));
v___x_46_ = ((lean_object*)(l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__5_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_));
v___x_47_ = ((lean_object*)(l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__7_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0(v___x_45_, v___x_46_, v___x_47_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4____boxed(lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_();
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_(lean_object* v___x_52_){
_start:
{
uint8_t v_tag_54_; 
v_tag_54_ = 0;
struct lean_results_1 _res = {v___x_52_, v_tag_54_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(lean_object* v___x_55_, lean_object* v___y_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_(v___x_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_65_; lean_object* v___x_66_; 
v___f_65_ = ((lean_object*)(l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_));
v___x_66_ = ((lean_object*)(l___private_Lean_DeprecatedModule_0__Lean_initFn___closed__2_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_));
return l_Lean_registerModuleEnvExtension___redArg(v___f_65_, v___x_66_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_();
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_getDeprecatedModuleByIdx_x3f(lean_object* v_env_71_, lean_object* v_idx_72_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_73_ = lean_box(0);
v___x_74_ = l_Lean_deprecatedModuleExt;
v___x_75_ = l_Lean_ModuleEnvExtension_getStateByIdx_x3f___redArg(v___x_73_, v___x_74_, v_env_71_, v_idx_72_);
if (!lean_is_scalar(v___x_75_))
{
lean_object* v_val_76_; 
v_val_76_ = lean_ctor_get(v___x_75_, 0);
lean_inc(v_val_76_);
lean_dec_ref_known(v___x_75_, 1);
return v_val_76_;
}
else
{
return v___x_73_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_getDeprecatedModuleByIdx_x3f___boxed(lean_object* v_env_77_, lean_object* v_idx_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_Lean_Environment_getDeprecatedModuleByIdx_x3f(v_env_77_, v_idx_78_);
lean_dec(v_idx_78_);
lean_dec_ref(v_env_77_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_setDeprecatedModule___lam__0(lean_object* v_entry_80_, lean_object* v_ps_81_){
_start:
{
lean_object* v_importedEntries_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_89_; 
v_importedEntries_82_ = lean_ctor_get(v_ps_81_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v_ps_81_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v_ps_81_, 1);
lean_dec(v_unused_90_);
v___x_84_ = v_ps_81_;
v_isShared_85_ = v_isSharedCheck_89_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_importedEntries_82_);
lean_dec(v_ps_81_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_89_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
lean_object* v___x_87_; 
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 1, v_entry_80_);
v___x_87_ = v___x_84_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_importedEntries_82_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_entry_80_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
return v___x_87_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_setDeprecatedModule(lean_object* v_entry_91_, lean_object* v_env_92_){
_start:
{
lean_object* v___x_93_; lean_object* v_toEnvExtension_94_; lean_object* v_asyncMode_95_; uint8_t v_logWrites_96_; lean_object* v___f_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_93_ = l_Lean_deprecatedModuleExt;
v_toEnvExtension_94_ = lean_ctor_get(v___x_93_, 0);
v_asyncMode_95_ = lean_ctor_get(v_toEnvExtension_94_, 2);
v_logWrites_96_ = lean_ctor_get_uint8(v_toEnvExtension_94_, sizeof(void*)*6);
v___f_97_ = lean_alloc_closure((void*)(l_Lean_Environment_setDeprecatedModule___lam__0), 2, 1);
lean_closure_set(v___f_97_, 0, v_entry_91_);
v___x_98_ = lean_box(0);
v___x_99_ = 1;
if (v_logWrites_96_ == 0)
{
lean_object* v___x_100_; 
lean_inc_ref(v_toEnvExtension_94_);
v___x_100_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_94_, v_env_92_, v___f_97_, v_asyncMode_95_, v___x_98_, v___x_99_);
return v___x_100_;
}
else
{
lean_object* v___x_101_; lean_object* v___x_102_; 
lean_inc_ref_n(v_toEnvExtension_94_, 2);
v___x_101_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_94_, v_env_92_);
lean_dec_ref(v_env_92_);
v___x_102_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_94_, v___x_101_, v___f_97_, v_asyncMode_95_, v___x_98_, v___x_99_);
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0(lean_object* v_as_105_, size_t v_i_106_, size_t v_stop_107_, lean_object* v_b_108_){
_start:
{
uint8_t v___x_109_; 
v___x_109_ = lean_usize_dec_eq(v_i_106_, v_stop_107_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; lean_object* v_module_111_; lean_object* v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; size_t v___x_119_; size_t v___x_120_; 
v___x_110_ = lean_array_uget_borrowed(v_as_105_, v_i_106_);
v_module_111_ = lean_ctor_get(v___x_110_, 0);
v___x_112_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__0));
v___x_113_ = 1;
lean_inc(v_module_111_);
v___x_114_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_111_, v___x_113_);
v___x_115_ = lean_string_append(v___x_112_, v___x_114_);
lean_dec_ref(v___x_114_);
v___x_116_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___closed__1));
v___x_117_ = lean_string_append(v___x_115_, v___x_116_);
v___x_118_ = lean_string_append(v_b_108_, v___x_117_);
lean_dec_ref(v___x_117_);
v___x_119_ = ((size_t)1ULL);
v___x_120_ = lean_usize_add(v_i_106_, v___x_119_);
v_i_106_ = v___x_120_;
v_b_108_ = v___x_118_;
goto _start;
}
else
{
return v_b_108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___boxed(lean_object* v_as_122_, lean_object* v_i_123_, lean_object* v_stop_124_, lean_object* v_b_125_){
_start:
{
size_t v_i_boxed_126_; size_t v_stop_boxed_127_; lean_object* v_res_128_; 
v_i_boxed_126_ = lean_unbox_usize(v_i_123_);
lean_dec(v_i_123_);
v_stop_boxed_127_ = lean_unbox_usize(v_stop_124_);
lean_dec(v_stop_124_);
v_res_128_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0(v_as_122_, v_i_boxed_126_, v_stop_boxed_127_, v_b_125_);
lean_dec_ref(v_as_122_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1(lean_object* v_as_132_, size_t v_i_133_, size_t v_stop_134_, lean_object* v_b_135_){
_start:
{
lean_object* v___y_137_; uint8_t v___x_141_; 
v___x_141_ = lean_usize_dec_eq(v_i_133_, v_stop_134_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v_module_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_142_ = lean_array_uget_borrowed(v_as_132_, v_i_133_);
v_module_143_ = lean_ctor_get(v___x_142_, 0);
v___x_144_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___closed__1));
v___x_145_ = lean_name_eq(v_module_143_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; 
lean_inc(v___x_142_);
v___x_146_ = lean_array_push(v_b_135_, v___x_142_);
v___y_137_ = v___x_146_;
goto v___jp_136_;
}
else
{
v___y_137_ = v_b_135_;
goto v___jp_136_;
}
}
else
{
return v_b_135_;
}
v___jp_136_:
{
size_t v___x_138_; size_t v___x_139_; 
v___x_138_ = ((size_t)1ULL);
v___x_139_ = lean_usize_add(v_i_133_, v___x_138_);
v_i_133_ = v___x_139_;
v_b_135_ = v___y_137_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___boxed(lean_object* v_as_147_, lean_object* v_i_148_, lean_object* v_stop_149_, lean_object* v_b_150_){
_start:
{
size_t v_i_boxed_151_; size_t v_stop_boxed_152_; lean_object* v_res_153_; 
v_i_boxed_151_ = lean_unbox_usize(v_i_148_);
lean_dec(v_i_148_);
v_stop_boxed_152_ = lean_unbox_usize(v_stop_149_);
lean_dec(v_stop_149_);
v_res_153_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1(v_as_147_, v_i_boxed_151_, v_stop_boxed_152_, v_b_150_);
lean_dec_ref(v_as_147_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_formatDeprecatedModuleWarning(lean_object* v_env_159_, lean_object* v_idx_160_, lean_object* v_modName_161_, lean_object* v_entry_162_){
_start:
{
lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v___y_177_; lean_object* v_message_x3f_184_; lean_object* v___x_185_; lean_object* v___y_187_; 
v_message_x3f_184_ = lean_ctor_get(v_entry_162_, 0);
lean_inc(v_message_x3f_184_);
lean_dec_ref(v_entry_162_);
v___x_185_ = l_Lean_instInhabitedModuleData_default;
if (!lean_is_scalar(v_message_x3f_184_))
{
lean_object* v_val_200_; 
v_val_200_ = lean_ctor_get(v_message_x3f_184_, 0);
lean_inc(v_val_200_);
lean_dec_ref_known(v_message_x3f_184_, 1);
v___y_187_ = v_val_200_;
goto v___jp_186_;
}
else
{
lean_object* v___x_199_; 
v___x_199_ = ((lean_object*)(l_Lean_formatDeprecatedModuleWarning___closed__2));
v___y_187_ = v___x_199_;
goto v___jp_186_;
}
v___jp_163_:
{
lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_166_ = ((lean_object*)(l_Lean_formatDeprecatedModuleWarning___closed__0));
v___x_167_ = lean_string_append(v___y_164_, v___x_166_);
v___x_168_ = 1;
v___x_169_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_modName_161_, v___x_168_);
v___x_170_ = lean_string_append(v___x_167_, v___x_169_);
lean_dec_ref(v___x_169_);
v___x_171_ = ((lean_object*)(l_Lean_formatDeprecatedModuleWarning___closed__1));
v___x_172_ = lean_string_append(v___x_170_, v___x_171_);
v___x_173_ = lean_string_append(v___x_172_, v___y_165_);
lean_dec_ref(v___y_165_);
return v___x_173_;
}
v___jp_174_:
{
lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_178_ = ((lean_object*)(l_Lean_formatDeprecatedModuleWarning___closed__2));
v___x_179_ = lean_array_get_size(v___y_177_);
v___x_180_ = lean_nat_dec_lt(v___y_175_, v___x_179_);
if (v___x_180_ == 0)
{
lean_dec_ref(v___y_177_);
v___y_164_ = v___y_176_;
v___y_165_ = v___x_178_;
goto v___jp_163_;
}
else
{
size_t v___x_181_; size_t v___x_182_; lean_object* v___x_183_; 
v___x_181_ = ((size_t)0ULL);
v___x_182_ = lean_usize_of_nat(v___x_179_);
v___x_183_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0(v___y_177_, v___x_181_, v___x_182_, v___x_178_);
lean_dec_ref(v___y_177_);
v___y_164_ = v___y_176_;
v___y_165_ = v___x_183_;
goto v___jp_163_;
}
}
v___jp_186_:
{
lean_object* v___x_188_; lean_object* v_moduleData_189_; lean_object* v___x_190_; lean_object* v_imports_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_188_ = l_Lean_Environment_header(v_env_159_);
v_moduleData_189_ = lean_ctor_get(v___x_188_, 7);
lean_inc_ref(v_moduleData_189_);
lean_dec_ref(v___x_188_);
v___x_190_ = lean_array_get(v___x_185_, v_moduleData_189_, v_idx_160_);
lean_dec_ref(v_moduleData_189_);
v_imports_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc_ref(v_imports_191_);
lean_dec(v___x_190_);
v___x_192_ = lean_unsigned_to_nat(0u);
v___x_193_ = lean_array_get_size(v_imports_191_);
v___x_194_ = ((lean_object*)(l_Lean_formatDeprecatedModuleWarning___closed__3));
v___x_195_ = lean_nat_dec_lt(v___x_192_, v___x_193_);
if (v___x_195_ == 0)
{
lean_dec_ref(v_imports_191_);
v___y_175_ = v___x_192_;
v___y_176_ = v___y_187_;
v___y_177_ = v___x_194_;
goto v___jp_174_;
}
else
{
size_t v___x_196_; size_t v___x_197_; lean_object* v___x_198_; 
v___x_196_ = ((size_t)0ULL);
v___x_197_ = lean_usize_of_nat(v___x_193_);
v___x_198_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1(v_imports_191_, v___x_196_, v___x_197_, v___x_194_);
lean_dec_ref(v_imports_191_);
v___y_175_ = v___x_192_;
v___y_176_ = v___y_187_;
v___y_177_ = v___x_198_;
goto v___jp_174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_formatDeprecatedModuleWarning___boxed(lean_object* v_env_201_, lean_object* v_idx_202_, lean_object* v_modName_203_, lean_object* v_entry_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Lean_formatDeprecatedModuleWarning(v_env_201_, v_idx_202_, v_modName_203_, v_entry_204_);
lean_dec(v_idx_202_);
lean_dec_ref(v_env_201_);
return v_res_205_;
}
}
lean_object* runtime_initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DeprecatedModule(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_linter_deprecated_module = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_linter_deprecated_module);
lean_dec_ref(res);
res = l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_deprecatedModuleExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_deprecatedModuleExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DeprecatedModule(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DeprecatedModule(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DeprecatedModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DeprecatedModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DeprecatedModule(builtin);
}
#ifdef __cplusplus
}
#endif
