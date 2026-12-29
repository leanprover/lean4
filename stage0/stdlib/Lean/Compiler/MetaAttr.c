// Lean compiler output
// Module: Lean.Compiler.MetaAttr
// Imports: public import Lean.EnvExtension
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_quickLt___boxed(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_array_mk(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_ConstantInfo_isCtor(lean_object*);
lean_object* l_Lean_mkTagDeclarationExtension(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_TagDeclarationExtension_isTagged(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TagDeclarationExtension_tag(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "MetaAttr"};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 82, 98, 20, 235, 174, 156, 157)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(26, 118, 206, 146, 141, 20, 36, 51)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(187, 221, 14, 170, 191, 134, 253, 17)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "metaExt"};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(204, 2, 121, 18, 238, 241, 123, 158)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__12_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__12_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__12_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_metaExt;
LEAN_EXPORT lean_object* l_Lean_markMeta(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isMarkedMeta___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_quickLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_insert, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declMetaExt"};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(99, 84, 56, 43, 91, 46, 76, 198)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt;
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_isDeclMeta___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isDeclMeta___closed__0;
static lean_once_cell_t l_Lean_isDeclMeta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isDeclMeta___closed__1;
static lean_once_cell_t l_Lean_isDeclMeta___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isDeclMeta___closed__2;
static const lean_string_object l_Lean_isDeclMeta___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_boxed"};
static const lean_object* l_Lean_isDeclMeta___closed__3 = (const lean_object*)&l_Lean_isDeclMeta___closed__3_value;
LEAN_EXPORT uint8_t l_Lean_isDeclMeta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isDeclMeta___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDeclMeta___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDeclMeta(lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__0_value;
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__3 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__4 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__4_value;
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__5 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__5_value;
static const lean_closure_object l_panic___at___00Lean_getIRPhases_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getIRPhases_spec__0___closed__6 = (const lean_object*)&l_panic___at___00Lean_getIRPhases_spec__0___closed__6_value;
LEAN_EXPORT uint8_t l_panic___at___00Lean_getIRPhases_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getIRPhases_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_getIRPhases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_getIRPhases___closed__0 = (const lean_object*)&l_Lean_getIRPhases___closed__0_value;
static const lean_string_object l_Lean_getIRPhases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_getIRPhases___closed__1 = (const lean_object*)&l_Lean_getIRPhases___closed__1_value;
static const lean_string_object l_Lean_getIRPhases___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_getIRPhases___closed__2 = (const lean_object*)&l_Lean_getIRPhases___closed__2_value;
static lean_once_cell_t l_Lean_getIRPhases___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getIRPhases___closed__3;
LEAN_EXPORT uint8_t l_Lean_getIRPhases(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getIRPhases___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v___x_32_; lean_object* v___x_33_; 
v___x_30_ = ((lean_object*)(l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_));
v___x_31_ = ((lean_object*)(l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__12_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_));
v___x_32_ = 0;
v___x_33_ = l_Lean_mkTagDeclarationExtension(v___x_30_, v___x_31_, v___x_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2____boxed(lean_object* v_a_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_();
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_markMeta(lean_object* v_env_36_, lean_object* v_declName_37_){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = l___private_Lean_Compiler_MetaAttr_0__Lean_metaExt;
v___x_39_ = l_Lean_TagDeclarationExtension_tag(v___x_38_, v_env_36_, v_declName_37_);
return v___x_39_;
}
}
LEAN_EXPORT uint8_t l_Lean_isMarkedMeta(lean_object* v_env_40_, lean_object* v_declName_41_, lean_object* v_modIdx_x3f_42_){
_start:
{
lean_object* v___x_43_; lean_object* v_toEnvExtension_44_; lean_object* v_asyncMode_45_; uint8_t v___x_46_; 
v___x_43_ = l___private_Lean_Compiler_MetaAttr_0__Lean_metaExt;
v_toEnvExtension_44_ = lean_ctor_get(v___x_43_, 0);
v_asyncMode_45_ = lean_ctor_get(v_toEnvExtension_44_, 2);
v___x_46_ = l_Lean_TagDeclarationExtension_isTagged(v___x_43_, v_env_40_, v_declName_41_, v_asyncMode_45_, v_modIdx_x3f_42_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_isMarkedMeta___boxed(lean_object* v_env_47_, lean_object* v_declName_48_, lean_object* v_modIdx_x3f_49_){
_start:
{
uint8_t v_res_50_; lean_object* v_r_51_; 
v_res_50_ = l_Lean_isMarkedMeta(v_env_47_, v_declName_48_, v_modIdx_x3f_49_);
lean_dec(v_modIdx_x3f_49_);
lean_dec_ref(v_env_47_);
v_r_51_ = lean_box(v_res_50_);
return v_r_51_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object* v_x_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_NameSet_empty;
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object* v_x_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(v_x_54_);
lean_dec_ref(v_x_54_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object* v_es_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = lean_array_mk(v_es_56_);
return v___x_57_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object* v_x1_58_, lean_object* v_x2_59_){
_start:
{
uint8_t v___x_60_; 
v___x_60_ = l_Lean_NameSet_contains(v_x1_58_, v_x2_59_);
if (v___x_60_ == 0)
{
uint8_t v___x_61_; 
v___x_61_ = 1;
return v___x_61_;
}
else
{
uint8_t v___x_62_; 
v___x_62_ = 0;
return v___x_62_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object* v_x1_63_, lean_object* v_x2_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(v_x1_63_, v_x2_64_);
lean_dec(v_x2_64_);
lean_dec(v_x1_63_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg(lean_object* v_as_67_, size_t v_lo_68_, size_t v_hi_69_, size_t v_i_70_, size_t v_k_71_){
_start:
{
lean_object* v___y_73_; uint8_t v___x_85_; 
v___x_85_ = lean_usize_dec_lt(v_k_71_, v_hi_69_);
if (v___x_85_ == 0)
{
uint8_t v___x_86_; 
v___x_86_ = lean_usize_dec_eq(v_lo_68_, v_hi_69_);
if (v___x_86_ == 0)
{
lean_object* v_as_87_; uint8_t v___x_88_; 
v_as_87_ = lean_array_uswap(v_as_67_, v_i_70_, v_hi_69_);
v___x_88_ = lean_usize_dec_le(v_hi_69_, v_i_70_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; size_t v___x_90_; size_t v___x_91_; 
v___x_89_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg(v_as_87_, v_lo_68_, v_i_70_, v_lo_68_, v_lo_68_);
v___x_90_ = ((size_t)1ULL);
v___x_91_ = lean_usize_add(v_i_70_, v___x_90_);
v_as_67_ = v___x_89_;
v_lo_68_ = v___x_91_;
v_i_70_ = v___x_91_;
v_k_71_ = v___x_91_;
goto _start;
}
else
{
return v_as_87_;
}
}
else
{
return v_as_67_;
}
}
else
{
uint8_t v___x_93_; 
v___x_93_ = lean_usize_dec_eq(v_k_71_, v_lo_68_);
if (v___x_93_ == 0)
{
v___y_73_ = v_as_67_;
goto v___jp_72_;
}
else
{
size_t v___x_94_; size_t v___x_95_; size_t v___x_96_; size_t v_mid_97_; lean_object* v___y_99_; lean_object* v___y_105_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_94_ = lean_usize_sub(v_hi_69_, v_lo_68_);
v___x_95_ = ((size_t)1ULL);
v___x_96_ = lean_usize_shift_right(v___x_94_, v___x_95_);
v_mid_97_ = lean_usize_add(v_lo_68_, v___x_96_);
v___x_110_ = lean_array_uget_borrowed(v_as_67_, v_mid_97_);
v___x_111_ = lean_array_uget_borrowed(v_as_67_, v_lo_68_);
v___x_112_ = l_Lean_Name_quickLt(v___x_110_, v___x_111_);
if (v___x_112_ == 0)
{
v___y_105_ = v_as_67_;
goto v___jp_104_;
}
else
{
lean_object* v___x_113_; 
v___x_113_ = lean_array_uswap(v_as_67_, v_lo_68_, v_mid_97_);
v___y_105_ = v___x_113_;
goto v___jp_104_;
}
v___jp_98_:
{
lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_100_ = lean_array_uget_borrowed(v___y_99_, v_mid_97_);
v___x_101_ = lean_array_uget_borrowed(v___y_99_, v_hi_69_);
v___x_102_ = l_Lean_Name_quickLt(v___x_100_, v___x_101_);
if (v___x_102_ == 0)
{
v___y_73_ = v___y_99_;
goto v___jp_72_;
}
else
{
lean_object* v___x_103_; 
v___x_103_ = lean_array_uswap(v___y_99_, v_mid_97_, v_hi_69_);
v___y_73_ = v___x_103_;
goto v___jp_72_;
}
}
v___jp_104_:
{
lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_106_ = lean_array_uget_borrowed(v___y_105_, v_hi_69_);
v___x_107_ = lean_array_uget_borrowed(v___y_105_, v_lo_68_);
v___x_108_ = l_Lean_Name_quickLt(v___x_106_, v___x_107_);
if (v___x_108_ == 0)
{
v___y_99_ = v___y_105_;
goto v___jp_98_;
}
else
{
lean_object* v___x_109_; 
v___x_109_ = lean_array_uswap(v___y_105_, v_lo_68_, v_hi_69_);
v___y_99_ = v___x_109_;
goto v___jp_98_;
}
}
}
}
v___jp_72_:
{
lean_object* v___x_74_; lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_74_ = lean_array_uget_borrowed(v___y_73_, v_k_71_);
v___x_75_ = lean_array_uget_borrowed(v___y_73_, v_hi_69_);
v___x_76_ = l_Lean_Name_quickLt(v___x_74_, v___x_75_);
if (v___x_76_ == 0)
{
size_t v___x_77_; size_t v___x_78_; 
v___x_77_ = ((size_t)1ULL);
v___x_78_ = lean_usize_add(v_k_71_, v___x_77_);
v_as_67_ = v___y_73_;
v_k_71_ = v___x_78_;
goto _start;
}
else
{
lean_object* v___x_80_; size_t v___x_81_; size_t v___x_82_; size_t v___x_83_; 
v___x_80_ = lean_array_uswap(v___y_73_, v_i_70_, v_k_71_);
v___x_81_ = ((size_t)1ULL);
v___x_82_ = lean_usize_add(v_i_70_, v___x_81_);
v___x_83_ = lean_usize_add(v_k_71_, v___x_81_);
v_as_67_ = v___x_80_;
v_i_70_ = v___x_82_;
v_k_71_ = v___x_83_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_as_114_, lean_object* v_lo_115_, lean_object* v_hi_116_, lean_object* v_i_117_, lean_object* v_k_118_){
_start:
{
size_t v_lo_boxed_119_; size_t v_hi_boxed_120_; size_t v_i_boxed_121_; size_t v_k_boxed_122_; lean_object* v_res_123_; 
v_lo_boxed_119_ = lean_unbox_usize(v_lo_115_);
lean_dec(v_lo_115_);
v_hi_boxed_120_ = lean_unbox_usize(v_hi_116_);
lean_dec(v_hi_116_);
v_i_boxed_121_ = lean_unbox_usize(v_i_117_);
lean_dec(v_i_117_);
v_k_boxed_122_ = lean_unbox_usize(v_k_118_);
lean_dec(v_k_118_);
v_res_123_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg(v_as_114_, v_lo_boxed_119_, v_hi_boxed_120_, v_i_boxed_121_, v_k_boxed_122_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__0(lean_object* v_x_124_, lean_object* v_x_125_){
_start:
{
if (!lean_is_scalar(v_x_125_))
{
lean_object* v_head_126_; lean_object* v_tail_127_; lean_object* v___x_128_; 
v_head_126_ = lean_ctor_get(v_x_125_, 0);
lean_inc(v_head_126_);
v_tail_127_ = lean_ctor_get(v_x_125_, 1);
lean_inc(v_tail_127_);
lean_dec_ref_known(v_x_125_, 2);
v___x_128_ = lean_array_push(v_x_124_, v_head_126_);
v_x_124_ = v___x_128_;
v_x_125_ = v_tail_127_;
goto _start;
}
else
{
return v_x_124_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(lean_object* v___x_131_, lean_object* v_env_132_, lean_object* v_s_133_, lean_object* v_entries_134_){
_start:
{
lean_object* v___x_135_; lean_object* v_decls_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_135_ = lean_mk_empty_array_with_capacity(v___x_131_);
lean_inc_ref(v___x_135_);
v_decls_136_ = l_List_foldl___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__0(v___x_135_, v_entries_134_);
v___x_137_ = lean_array_get_size(v_decls_136_);
v___x_138_ = lean_nat_dec_eq(v___x_137_, v___x_131_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___y_141_; lean_object* v___y_142_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___y_155_; uint8_t v___x_157_; 
v___x_139_ = ((lean_object*)(l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_));
v___x_152_ = lean_unsigned_to_nat(1u);
v___x_153_ = lean_nat_sub(v___x_137_, v___x_152_);
v___x_157_ = lean_nat_dec_le(v___x_131_, v___x_153_);
if (v___x_157_ == 0)
{
lean_dec(v___x_131_);
lean_inc(v___x_153_);
v___y_155_ = v___x_153_;
goto v___jp_154_;
}
else
{
v___y_155_ = v___x_131_;
goto v___jp_154_;
}
v___jp_140_:
{
size_t v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_143_ = lean_usize_of_nat(v___x_137_);
v___x_144_ = lean_usize_to_nat(v___x_143_);
v___x_145_ = lean_nat_dec_eq(v___x_144_, v___x_137_);
lean_dec(v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_139_, v___x_137_, v_decls_136_, v___y_141_, v___y_142_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_142_);
lean_inc_ref(v___x_135_);
v___x_147_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_147_, 0, v___x_135_);
lean_ctor_set(v___x_147_, 1, v___x_135_);
lean_ctor_set(v___x_147_, 2, v___x_146_);
return v___x_147_;
}
else
{
size_t v_lo_148_; size_t v_hi_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v_lo_148_ = lean_usize_of_nat(v___y_141_);
lean_dec(v___y_141_);
v_hi_149_ = lean_usize_of_nat(v___y_142_);
lean_dec(v___y_142_);
v___x_150_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg(v_decls_136_, v_lo_148_, v_hi_149_, v_lo_148_, v_lo_148_);
lean_inc_ref(v___x_135_);
v___x_151_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_151_, 0, v___x_135_);
lean_ctor_set(v___x_151_, 1, v___x_135_);
lean_ctor_set(v___x_151_, 2, v___x_150_);
return v___x_151_;
}
}
v___jp_154_:
{
uint8_t v___x_156_; 
v___x_156_ = lean_nat_dec_le(v___y_155_, v___x_153_);
if (v___x_156_ == 0)
{
lean_dec(v___x_153_);
lean_inc(v___y_155_);
v___y_141_ = v___y_155_;
v___y_142_ = v___y_155_;
goto v___jp_140_;
}
else
{
v___y_141_ = v___y_155_;
v___y_142_ = v___x_153_;
goto v___jp_140_;
}
}
}
else
{
lean_object* v___x_158_; 
lean_dec(v___x_131_);
lean_inc_ref(v___x_135_);
v___x_158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_158_, 0, v___x_135_);
lean_ctor_set(v___x_158_, 1, v___x_135_);
lean_ctor_set(v___x_158_, 2, v_decls_136_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object* v___x_159_, lean_object* v_env_160_, lean_object* v_s_161_, lean_object* v_entries_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(v___x_159_, v_env_160_, v_s_161_, v_entries_162_);
lean_dec(v_s_161_);
lean_dec_ref(v_env_160_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = ((lean_object*)(l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_));
v___x_192_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed(lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_();
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1(lean_object* v_n_195_, lean_object* v_as_196_, size_t v_lo_197_, size_t v_hi_198_, size_t v_i_199_, size_t v_k_200_, lean_object* v_hli_201_, lean_object* v_hik_202_, lean_object* v_hkh_203_, lean_object* v_hhn_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___redArg(v_as_196_, v_lo_197_, v_hi_198_, v_i_199_, v_k_200_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1___boxed(lean_object* v_n_206_, lean_object* v_as_207_, lean_object* v_lo_208_, lean_object* v_hi_209_, lean_object* v_i_210_, lean_object* v_k_211_, lean_object* v_hli_212_, lean_object* v_hik_213_, lean_object* v_hkh_214_, lean_object* v_hhn_215_){
_start:
{
size_t v_lo_boxed_216_; size_t v_hi_boxed_217_; size_t v_i_boxed_218_; size_t v_k_boxed_219_; lean_object* v_res_220_; 
v_lo_boxed_216_ = lean_unbox_usize(v_lo_208_);
lean_dec(v_lo_208_);
v_hi_boxed_217_ = lean_unbox_usize(v_hi_209_);
lean_dec(v_hi_209_);
v_i_boxed_218_ = lean_unbox_usize(v_i_210_);
lean_dec(v_i_210_);
v_k_boxed_219_ = lean_unbox_usize(v_k_211_);
lean_dec(v_k_211_);
v_res_220_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2__spec__1(v_n_206_, v_as_207_, v_lo_boxed_216_, v_hi_boxed_217_, v_i_boxed_218_, v_k_boxed_219_, v_hli_212_, v_hik_213_, v_hkh_214_, v_hhn_215_);
lean_dec(v_n_206_);
return v_res_220_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg(lean_object* v___y_221_, lean_object* v_as_222_, lean_object* v_k_223_, lean_object* v_x_224_, lean_object* v_x_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v_m_228_; lean_object* v_a_229_; uint8_t v___x_230_; 
v___x_226_ = lean_nat_add(v_x_224_, v_x_225_);
v___x_227_ = lean_unsigned_to_nat(1u);
v_m_228_ = lean_nat_shiftr(v___x_226_, v___x_227_);
lean_dec(v___x_226_);
v_a_229_ = lean_array_fget_borrowed(v_as_222_, v_m_228_);
v___x_230_ = l_Lean_Name_quickLt(v_a_229_, v_k_223_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; uint8_t v___x_232_; 
lean_dec(v_x_225_);
v___x_231_ = lean_unsigned_to_nat(0u);
v___x_232_ = l_Lean_Name_quickLt(v_k_223_, v_a_229_);
if (v___x_232_ == 0)
{
uint8_t v___x_233_; 
lean_dec(v_m_228_);
lean_dec(v_x_224_);
v___x_233_ = lean_nat_dec_le(v___x_231_, v___y_221_);
return v___x_233_;
}
else
{
uint8_t v___x_234_; 
v___x_234_ = lean_nat_dec_eq(v_m_228_, v___x_231_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; uint8_t v___x_236_; 
v___x_235_ = lean_nat_sub(v_m_228_, v___x_227_);
lean_dec(v_m_228_);
v___x_236_ = lean_nat_dec_lt(v___x_235_, v_x_224_);
if (v___x_236_ == 0)
{
v_x_225_ = v___x_235_;
goto _start;
}
else
{
lean_dec(v___x_235_);
lean_dec(v_x_224_);
return v___x_234_;
}
}
else
{
lean_dec(v_m_228_);
lean_dec(v_x_224_);
return v___x_230_;
}
}
}
else
{
uint8_t v___x_238_; 
lean_dec(v_x_224_);
v___x_238_ = lean_nat_dec_lt(v_m_228_, v_x_225_);
if (v___x_238_ == 0)
{
lean_dec(v_m_228_);
lean_dec(v_x_225_);
return v___x_238_;
}
else
{
lean_object* v___x_239_; 
v___x_239_ = lean_nat_add(v_m_228_, v___x_227_);
lean_dec(v_m_228_);
v_x_224_ = v___x_239_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg___boxed(lean_object* v___y_241_, lean_object* v_as_242_, lean_object* v_k_243_, lean_object* v_x_244_, lean_object* v_x_245_){
_start:
{
uint8_t v_res_246_; lean_object* v_r_247_; 
v_res_246_ = l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg(v___y_241_, v_as_242_, v_k_243_, v_x_244_, v_x_245_);
lean_dec(v_k_243_);
lean_dec_ref(v_as_242_);
lean_dec(v___y_241_);
v_r_247_ = lean_box(v_res_246_);
return v_r_247_;
}
}
static lean_object* _init_l_Lean_isDeclMeta___closed__0(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_box(1);
v___x_249_ = lean_thunk_pure(v___x_248_);
return v___x_249_;
}
}
static lean_object* _init_l_Lean_isDeclMeta___closed__1(void){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_250_ = lean_obj_once(&l_Lean_isDeclMeta___closed__0, &l_Lean_isDeclMeta___closed__0_once, _init_l_Lean_isDeclMeta___closed__0);
v___x_251_ = lean_box(0);
v___x_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v___x_250_);
return v___x_252_;
}
}
static lean_object* _init_l_Lean_isDeclMeta___closed__2(void){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = lean_obj_once(&l_Lean_isDeclMeta___closed__1, &l_Lean_isDeclMeta___closed__1_once, _init_l_Lean_isDeclMeta___closed__1);
v___x_254_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_253_);
return v___x_254_;
}
}
LEAN_EXPORT uint8_t l_Lean_isDeclMeta(lean_object* v_env_256_, lean_object* v_declName_257_){
_start:
{
lean_object* v___x_258_; uint8_t v_isModule_259_; 
v___x_258_ = l_Lean_Environment_header(v_env_256_);
v_isModule_259_ = lean_ctor_get_uint8(v___x_258_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_258_);
if (v_isModule_259_ == 0)
{
uint8_t v___x_260_; 
v___x_260_ = 1;
return v___x_260_;
}
else
{
lean_object* v___x_261_; uint8_t v___x_262_; lean_object* v___y_264_; lean_object* v___y_276_; 
v___x_261_ = lean_obj_once(&l_Lean_isDeclMeta___closed__1, &l_Lean_isDeclMeta___closed__1_once, _init_l_Lean_isDeclMeta___closed__1);
v___x_262_ = 0;
if (lean_obj_tag(v_declName_257_) == 1)
{
lean_object* v_pre_289_; lean_object* v_str_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v_pre_289_ = lean_ctor_get(v_declName_257_, 0);
v_str_290_ = lean_ctor_get(v_declName_257_, 1);
v___x_291_ = ((lean_object*)(l_Lean_isDeclMeta___closed__3));
v___x_292_ = lean_string_dec_eq(v_str_290_, v___x_291_);
if (v___x_292_ == 0)
{
v___y_276_ = v_declName_257_;
goto v___jp_275_;
}
else
{
v___y_276_ = v_pre_289_;
goto v___jp_275_;
}
}
else
{
v___y_276_ = v_declName_257_;
goto v___jp_275_;
}
v___jp_263_:
{
lean_object* v___x_265_; lean_object* v_toEnvExtension_266_; lean_object* v_asyncMode_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v_state_271_; lean_object* v_snd_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v___x_265_ = l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt;
v_toEnvExtension_266_ = lean_ctor_get(v___x_265_, 0);
v_asyncMode_267_ = lean_ctor_get(v_toEnvExtension_266_, 2);
v___x_268_ = lean_box(0);
v___x_269_ = lean_obj_once(&l_Lean_isDeclMeta___closed__2, &l_Lean_isDeclMeta___closed__2_once, _init_l_Lean_isDeclMeta___closed__2);
v___x_270_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_269_, v_toEnvExtension_266_, v_env_256_, v_asyncMode_267_, v___x_268_, v___x_262_);
v_state_271_ = lean_ctor_get(v___x_270_, 1);
lean_inc(v_state_271_);
lean_dec(v___x_270_);
v_snd_272_ = lean_ctor_get(v_state_271_, 1);
lean_inc(v_snd_272_);
lean_dec(v_state_271_);
v___x_273_ = lean_thunk_get_own(v_snd_272_);
lean_dec(v_snd_272_);
v___x_274_ = l_Lean_NameSet_contains(v___x_273_, v___y_264_);
lean_dec(v___x_273_);
return v___x_274_;
}
v___jp_275_:
{
lean_object* v___x_277_; 
v___x_277_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_256_, v_declName_257_);
if (!lean_is_scalar(v___x_277_))
{
lean_object* v_val_278_; lean_object* v___x_279_; uint8_t v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
v_val_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_val_278_);
lean_dec_ref_known(v___x_277_, 1);
v___x_279_ = l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt;
v___x_280_ = 0;
v___x_281_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_261_, v___x_279_, v_env_256_, v_val_278_, v___x_280_);
lean_dec(v_val_278_);
v___x_282_ = lean_unsigned_to_nat(0u);
v___x_283_ = lean_array_get_size(v___x_281_);
v___x_284_ = lean_nat_dec_lt(v___x_282_, v___x_283_);
if (v___x_284_ == 0)
{
lean_dec_ref(v___x_281_);
v___y_264_ = v___y_276_;
goto v___jp_263_;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_sub(v___x_283_, v___x_285_);
v___x_287_ = lean_nat_dec_le(v___x_282_, v___x_286_);
if (v___x_287_ == 0)
{
lean_dec(v___x_286_);
lean_dec_ref(v___x_281_);
v___y_264_ = v___y_276_;
goto v___jp_263_;
}
else
{
uint8_t v___x_288_; 
lean_inc(v___x_286_);
v___x_288_ = l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg(v___x_286_, v___x_281_, v___y_276_, v___x_282_, v___x_286_);
lean_dec_ref(v___x_281_);
lean_dec(v___x_286_);
if (v___x_288_ == 0)
{
v___y_264_ = v___y_276_;
goto v___jp_263_;
}
else
{
return v_isModule_259_;
}
}
}
}
else
{
v___y_264_ = v___y_276_;
goto v___jp_263_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isDeclMeta___boxed(lean_object* v_env_293_, lean_object* v_declName_294_){
_start:
{
uint8_t v_res_295_; lean_object* v_r_296_; 
v_res_295_ = l_Lean_isDeclMeta(v_env_293_, v_declName_294_);
lean_dec(v_declName_294_);
lean_dec_ref(v_env_293_);
v_r_296_ = lean_box(v_res_295_);
return v_r_296_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0(lean_object* v___y_297_, lean_object* v_as_298_, lean_object* v_k_299_, lean_object* v_x_300_, lean_object* v_x_301_, lean_object* v_x_302_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___redArg(v___y_297_, v_as_298_, v_k_299_, v_x_300_, v_x_301_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0___boxed(lean_object* v___y_304_, lean_object* v_as_305_, lean_object* v_k_306_, lean_object* v_x_307_, lean_object* v_x_308_, lean_object* v_x_309_){
_start:
{
uint8_t v_res_310_; lean_object* v_r_311_; 
v_res_310_ = l_Array_binSearchAux___at___00Lean_isDeclMeta_spec__0(v___y_304_, v_as_305_, v_k_306_, v_x_307_, v_x_308_, v_x_309_);
lean_dec(v_k_306_);
lean_dec_ref(v_as_305_);
lean_dec(v___y_304_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDeclMeta___lam__0(lean_object* v_addEntryFn_312_, lean_object* v_declName_313_, lean_object* v_s_314_){
_start:
{
lean_object* v_importedEntries_315_; lean_object* v_state_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_324_; 
v_importedEntries_315_ = lean_ctor_get(v_s_314_, 0);
v_state_316_ = lean_ctor_get(v_s_314_, 1);
v_isSharedCheck_324_ = !lean_is_exclusive(v_s_314_);
if (v_isSharedCheck_324_ == 0)
{
v___x_318_ = v_s_314_;
v_isShared_319_ = v_isSharedCheck_324_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_state_316_);
lean_inc(v_importedEntries_315_);
lean_dec(v_s_314_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_324_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v_state_320_; lean_object* v___x_322_; 
v_state_320_ = lean_apply_2(v_addEntryFn_312_, v_state_316_, v_declName_313_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_state_320_);
v___x_322_ = v___x_318_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_importedEntries_315_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_state_320_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setDeclMeta(lean_object* v_env_325_, lean_object* v_declName_326_){
_start:
{
uint8_t v___x_327_; 
v___x_327_ = l_Lean_isDeclMeta(v_env_325_, v_declName_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v_toEnvExtension_329_; lean_object* v_addEntryFn_330_; lean_object* v_asyncMode_331_; uint8_t v_logWrites_332_; lean_object* v___f_333_; lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_328_ = l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt;
v_toEnvExtension_329_ = lean_ctor_get(v___x_328_, 0);
v_addEntryFn_330_ = lean_ctor_get(v___x_328_, 3);
v_asyncMode_331_ = lean_ctor_get(v_toEnvExtension_329_, 2);
v_logWrites_332_ = lean_ctor_get_uint8(v_toEnvExtension_329_, sizeof(void*)*6);
lean_inc(v_addEntryFn_330_);
v___f_333_ = lean_alloc_closure((void*)(l_Lean_setDeclMeta___lam__0), 3, 2);
lean_closure_set(v___f_333_, 0, v_addEntryFn_330_);
lean_closure_set(v___f_333_, 1, v_declName_326_);
v___x_334_ = lean_box(0);
v___x_335_ = 1;
if (v_logWrites_332_ == 0)
{
lean_object* v___x_336_; 
lean_inc_ref(v_toEnvExtension_329_);
v___x_336_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_329_, v_env_325_, v___f_333_, v_asyncMode_331_, v___x_334_, v___x_335_);
return v___x_336_;
}
else
{
lean_object* v___x_337_; lean_object* v___x_338_; 
lean_inc_ref_n(v_toEnvExtension_329_, 2);
v___x_337_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_329_, v_env_325_);
lean_dec_ref(v_env_325_);
v___x_338_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_329_, v___x_337_, v___f_333_, v_asyncMode_331_, v___x_334_, v___x_335_);
return v___x_338_;
}
}
else
{
lean_dec(v_declName_326_);
return v_env_325_;
}
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_getIRPhases_spec__0(lean_object* v_msg_346_){
_start:
{
lean_object* v___f_347_; lean_object* v___f_348_; lean_object* v___f_349_; lean_object* v___f_350_; lean_object* v___f_351_; lean_object* v___f_352_; lean_object* v___f_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___f_347_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__0));
v___f_348_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__1));
v___f_349_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__2));
v___f_350_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__3));
v___f_351_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__4));
v___f_352_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__5));
v___f_353_ = ((lean_object*)(l_panic___at___00Lean_getIRPhases_spec__0___closed__6));
v___x_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_354_, 0, v___f_347_);
lean_ctor_set(v___x_354_, 1, v___f_348_);
v___x_355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___f_349_);
lean_ctor_set(v___x_355_, 2, v___f_350_);
lean_ctor_set(v___x_355_, 3, v___f_351_);
lean_ctor_set(v___x_355_, 4, v___f_352_);
v___x_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v___f_353_);
v___x_357_ = 0;
v___x_358_ = lean_box(v___x_357_);
v___x_359_ = l_instInhabitedOfMonad___redArg(v___x_356_, v___x_358_);
v___x_360_ = lean_panic_fn_borrowed(v___x_359_, v_msg_346_);
lean_dec(v___x_359_);
v___x_361_ = lean_unbox(v___x_360_);
lean_dec(v___x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getIRPhases_spec__0___boxed(lean_object* v_msg_362_){
_start:
{
uint8_t v_res_363_; lean_object* v_r_364_; 
v_res_363_ = l_panic___at___00Lean_getIRPhases_spec__0(v_msg_362_);
v_r_364_ = lean_box(v_res_363_);
return v_r_364_;
}
}
static lean_object* _init_l_Lean_getIRPhases___closed__3(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_368_ = ((lean_object*)(l_Lean_getIRPhases___closed__2));
v___x_369_ = lean_unsigned_to_nat(14u);
v___x_370_ = lean_unsigned_to_nat(22u);
v___x_371_ = ((lean_object*)(l_Lean_getIRPhases___closed__1));
v___x_372_ = ((lean_object*)(l_Lean_getIRPhases___closed__0));
v___x_373_ = l_mkPanicMessageWithDecl(v___x_372_, v___x_371_, v___x_370_, v___x_369_, v___x_368_);
return v___x_373_;
}
}
LEAN_EXPORT uint8_t l_Lean_getIRPhases(lean_object* v_env_374_, lean_object* v_declName_375_, lean_object* v_modIdx_x3f_376_){
_start:
{
lean_object* v___x_377_; uint8_t v_isModule_378_; 
v___x_377_ = l_Lean_Environment_header(v_env_374_);
v_isModule_378_ = lean_ctor_get_uint8(v___x_377_, sizeof(void*)*8 + 4);
if (v_isModule_378_ == 0)
{
uint8_t v___x_379_; 
lean_dec_ref(v___x_377_);
lean_dec(v_declName_375_);
v___x_379_ = 2;
return v___x_379_;
}
else
{
if (!lean_is_scalar(v_modIdx_x3f_376_))
{
lean_object* v_modules_389_; lean_object* v_val_390_; uint8_t v___x_391_; 
v_modules_389_ = lean_ctor_get(v___x_377_, 3);
lean_inc_ref(v_modules_389_);
lean_dec_ref(v___x_377_);
v_val_390_ = lean_ctor_get(v_modIdx_x3f_376_, 0);
v___x_391_ = l_Lean_isMarkedMeta(v_env_374_, v_declName_375_, v_modIdx_x3f_376_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = lean_array_get_size(v_modules_389_);
v___x_393_ = lean_nat_dec_lt(v_val_390_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; uint8_t v___x_395_; 
lean_dec_ref(v_modules_389_);
v___x_394_ = lean_obj_once(&l_Lean_getIRPhases___closed__3, &l_Lean_getIRPhases___closed__3_once, _init_l_Lean_getIRPhases___closed__3);
v___x_395_ = l_panic___at___00Lean_getIRPhases_spec__0(v___x_394_);
return v___x_395_;
}
else
{
lean_object* v___x_396_; uint8_t v_irPhases_397_; 
v___x_396_ = lean_array_fget(v_modules_389_, v_val_390_);
lean_dec_ref(v_modules_389_);
v_irPhases_397_ = lean_ctor_get_uint8(v___x_396_, sizeof(void*)*1);
lean_dec(v___x_396_);
return v_irPhases_397_;
}
}
else
{
uint8_t v___x_398_; 
lean_dec_ref(v_modules_389_);
v___x_398_ = 1;
return v___x_398_;
}
}
else
{
uint8_t v___x_380_; lean_object* v___x_381_; 
lean_dec_ref(v___x_377_);
v___x_380_ = 0;
v___x_381_ = l_Lean_Environment_find_x3f(v_env_374_, v_declName_375_, v___x_380_);
if (!lean_is_scalar(v___x_381_))
{
lean_object* v_val_383_; uint8_t v___x_384_; 
v_val_383_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_val_383_);
lean_dec_ref_known(v___x_381_, 1);
v___x_384_ = l_Lean_ConstantInfo_isCtor(v_val_383_);
lean_dec(v_val_383_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = l_Lean_isMarkedMeta(v_env_374_, v_declName_375_, v_modIdx_x3f_376_);
if (v___x_385_ == 0)
{
uint8_t v___x_386_; 
v___x_386_ = 0;
return v___x_386_;
}
else
{
uint8_t v___x_387_; 
v___x_387_ = 1;
return v___x_387_;
}
}
else
{
uint8_t v___x_388_; 
lean_dec(v_declName_375_);
v___x_388_ = 2;
return v___x_388_;
}
}
else
{
uint8_t v___x_382_; 
lean_dec(v_declName_375_);
v___x_382_ = 2;
return v___x_382_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getIRPhases___boxed(lean_object* v_env_399_, lean_object* v_declName_400_, lean_object* v_modIdx_x3f_401_){
_start:
{
uint8_t v_res_402_; lean_object* v_r_403_; 
v_res_402_ = l_Lean_getIRPhases(v_env_399_, v_declName_400_, v_modIdx_x3f_401_);
lean_dec(v_modIdx_x3f_401_);
lean_dec_ref(v_env_399_);
v_r_403_ = lean_box(v_res_402_);
return v_r_403_;
}
}
lean_object* runtime_initialize_Lean_EnvExtension(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_MetaAttr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_EnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_246726276____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Compiler_MetaAttr_0__Lean_metaExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Compiler_MetaAttr_0__Lean_metaExt);
lean_dec_ref(res);
res = l___private_Lean_Compiler_MetaAttr_0__Lean_initFn_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_MetaAttr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_EnvExtension(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_MetaAttr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_EnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_MetaAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_MetaAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_MetaAttr(builtin);
}
#ifdef __cplusplus
}
#endif
