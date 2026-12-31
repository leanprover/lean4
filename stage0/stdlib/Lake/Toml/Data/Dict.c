// Lean compiler output
// Module: Lake.Toml.Data.Dict
// Imports: public import Lean.Data.NameMap.Basic import Init.Data.Nat.Fold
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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
static const lean_array_object l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__0 = (const lean_object*)&l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__0_value;
static const lean_ctor_object l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__1 = (const lean_object*)&l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default___redArg();
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lake_Toml_instInhabitedRBDict_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_instInhabitedRBDict_default___closed__0;
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict___redArg();
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Toml_RBDict_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Toml_RBDict_empty___redArg___closed__0 = (const lean_object*)&l_Lake_Toml_RBDict_empty___redArg___closed__0_value;
static const lean_ctor_object l_Lake_Toml_RBDict_empty___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Toml_RBDict_empty___redArg___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_Toml_RBDict_empty___redArg___closed__1 = (const lean_object*)&l_Lake_Toml_RBDict_empty___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty___redArg();
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lake_Toml_RBDict_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_RBDict_empty___closed__0;
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_ofArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_ofArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instBEqOfProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instBEqOfProd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_keys___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_keys(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_keys___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_values___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_values(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_values___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_Toml_RBDict_findIdx_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findIdx_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_Toml_RBDict_findIdx_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_find_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_push___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_push(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instHAppendArrayProd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instHAppendArrayProd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instAppend___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instAppend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__0 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__0_value;
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__1 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__1_value;
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__2 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__2_value;
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__3 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__3_value;
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__4 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__4_value;
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__5 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__5_value;
static const lean_closure_object l_Lake_Toml_RBDict_map___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__6 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__6_value;
static const lean_ctor_object l_Lake_Toml_RBDict_map___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__0_value),((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__1_value)}};
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__7 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__7_value;
static const lean_ctor_object l_Lake_Toml_RBDict_map___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__7_value),((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__2_value),((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__3_value),((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__4_value),((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__5_value)}};
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__8 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__8_value;
static const lean_ctor_object l_Lake_Toml_RBDict_map___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__8_value),((lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__6_value)}};
static const lean_object* l_Lake_Toml_RBDict_map___redArg___closed__9 = (const lean_object*)&l_Lake_Toml_RBDict_map___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filterMap___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filterMap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filterMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default___redArg(){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = ((lean_object*)(l_Lake_Toml_instInhabitedRBDict_default___redArg___closed__1));
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default___redArg___boxed(lean_object* v___dummy_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lake_Toml_instInhabitedRBDict_default___redArg();
return v_res_9_;
}
}
static lean_object* _init_l_Lake_Toml_instInhabitedRBDict_default___closed__0(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = l_Lake_Toml_instInhabitedRBDict_default___redArg();
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default(lean_object* v_00_u03b1_11_, lean_object* v_00_u03b2_12_, lean_object* v_cmp_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_obj_once(&l_Lake_Toml_instInhabitedRBDict_default___closed__0, &l_Lake_Toml_instInhabitedRBDict_default___closed__0_once, _init_l_Lake_Toml_instInhabitedRBDict_default___closed__0);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict_default___boxed(lean_object* v_00_u03b1_15_, lean_object* v_00_u03b2_16_, lean_object* v_cmp_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lake_Toml_instInhabitedRBDict_default(v_00_u03b1_15_, v_00_u03b2_16_, v_cmp_17_);
lean_dec_ref(v_cmp_17_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict___redArg(){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_obj_once(&l_Lake_Toml_instInhabitedRBDict_default___closed__0, &l_Lake_Toml_instInhabitedRBDict_default___closed__0_once, _init_l_Lake_Toml_instInhabitedRBDict_default___closed__0);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict___redArg___boxed(lean_object* v___dummy_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lake_Toml_instInhabitedRBDict___redArg();
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict(lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = lean_obj_once(&l_Lake_Toml_instInhabitedRBDict_default___closed__0, &l_Lake_Toml_instInhabitedRBDict_default___closed__0_once, _init_l_Lake_Toml_instInhabitedRBDict_default___closed__0);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedRBDict___boxed(lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lake_Toml_instInhabitedRBDict(v_a_27_, v_a_28_, v_a_29_);
lean_dec_ref(v_a_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty___redArg(){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = ((lean_object*)(l_Lake_Toml_RBDict_empty___redArg___closed__1));
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty___redArg___boxed(lean_object* v___dummy_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lake_Toml_RBDict_empty___redArg();
return v_res_39_;
}
}
static lean_object* _init_l_Lake_Toml_RBDict_empty___closed__0(void){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lake_Toml_RBDict_empty___redArg();
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty(lean_object* v_00_u03b1_41_, lean_object* v_00_u03b2_42_, lean_object* v_cmp_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_empty___boxed(lean_object* v_00_u03b1_45_, lean_object* v_00_u03b2_46_, lean_object* v_cmp_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Lake_Toml_RBDict_empty(v_00_u03b1_45_, v_00_u03b2_46_, v_cmp_47_);
lean_dec_ref(v_cmp_47_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection___redArg___boxed(lean_object* v___dummy_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Lake_Toml_RBDict_instEmptyCollection___redArg();
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection(lean_object* v_00_u03b1_53_, lean_object* v_00_u03b2_54_, lean_object* v_cmp_55_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instEmptyCollection___boxed(lean_object* v_00_u03b1_57_, lean_object* v_00_u03b2_58_, lean_object* v_cmp_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_Lake_Toml_RBDict_instEmptyCollection(v_00_u03b1_57_, v_00_u03b2_58_, v_cmp_59_);
lean_dec_ref(v_cmp_59_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty___redArg(lean_object* v_capacity_61_){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_mk_empty_array_with_capacity(v_capacity_61_);
v___x_63_ = lean_box(1);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_62_);
lean_ctor_set(v___x_64_, 1, v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty___redArg___boxed(lean_object* v_capacity_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lake_Toml_RBDict_mkEmpty___redArg(v_capacity_65_);
lean_dec(v_capacity_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty(lean_object* v_00_u03b1_67_, lean_object* v_00_u03b2_68_, lean_object* v_cmp_69_, lean_object* v_capacity_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lake_Toml_RBDict_mkEmpty___redArg(v_capacity_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_mkEmpty___boxed(lean_object* v_00_u03b1_72_, lean_object* v_00_u03b2_73_, lean_object* v_cmp_74_, lean_object* v_capacity_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lake_Toml_RBDict_mkEmpty(v_00_u03b1_72_, v_00_u03b2_73_, v_cmp_74_, v_capacity_75_);
lean_dec(v_capacity_75_);
lean_dec_ref(v_cmp_74_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(lean_object* v_cmp_77_, lean_object* v_k_78_, lean_object* v_v_79_, lean_object* v_t_80_){
_start:
{
if (!lean_is_scalar(v_t_80_))
{
lean_object* v_size_81_; lean_object* v_k_82_; lean_object* v_v_83_; lean_object* v_l_84_; lean_object* v_r_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_348_; 
v_size_81_ = lean_ctor_get(v_t_80_, 0);
v_k_82_ = lean_ctor_get(v_t_80_, 1);
v_v_83_ = lean_ctor_get(v_t_80_, 2);
v_l_84_ = lean_ctor_get(v_t_80_, 3);
v_r_85_ = lean_ctor_get(v_t_80_, 4);
v_isSharedCheck_348_ = !lean_is_exclusive(v_t_80_);
if (v_isSharedCheck_348_ == 0)
{
v___x_87_ = v_t_80_;
v_isShared_88_ = v_isSharedCheck_348_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_r_85_);
lean_inc(v_l_84_);
lean_inc(v_v_83_);
lean_inc(v_k_82_);
lean_inc(v_size_81_);
lean_dec(v_t_80_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_348_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_89_; uint8_t v___x_90_; 
lean_inc_ref(v_cmp_77_);
lean_inc(v_k_82_);
lean_inc(v_k_78_);
v___x_89_ = lean_apply_2(v_cmp_77_, v_k_78_, v_k_82_);
v___x_90_ = lean_unbox(v___x_89_);
switch(v___x_90_)
{
case 0:
{
lean_object* v_impl_91_; lean_object* v___x_92_; 
lean_dec(v_size_81_);
v_impl_91_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(v_cmp_77_, v_k_78_, v_v_79_, v_l_84_);
v___x_92_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_85_))
{
lean_object* v_size_93_; lean_object* v_size_94_; lean_object* v_k_95_; lean_object* v_v_96_; lean_object* v_l_97_; lean_object* v_r_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; 
v_size_93_ = lean_ctor_get(v_r_85_, 0);
v_size_94_ = lean_ctor_get(v_impl_91_, 0);
v_k_95_ = lean_ctor_get(v_impl_91_, 1);
v_v_96_ = lean_ctor_get(v_impl_91_, 2);
v_l_97_ = lean_ctor_get(v_impl_91_, 3);
v_r_98_ = lean_ctor_get(v_impl_91_, 4);
lean_inc(v_r_98_);
v___x_99_ = lean_unsigned_to_nat(3u);
v___x_100_ = lean_nat_mul(v___x_99_, v_size_93_);
v___x_101_ = lean_nat_dec_lt(v___x_100_, v_size_94_);
lean_dec(v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_105_; 
lean_dec(v_r_98_);
v___x_102_ = lean_nat_add(v___x_92_, v_size_94_);
v___x_103_ = lean_nat_add(v___x_102_, v_size_93_);
lean_dec(v___x_102_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 3, v_impl_91_);
lean_ctor_set(v___x_87_, 0, v___x_103_);
v___x_105_ = v___x_87_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_103_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_106_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_106_, 3, v_impl_91_);
lean_ctor_set(v_reuseFailAlloc_106_, 4, v_r_85_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
else
{
lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_163_; 
lean_inc(v_l_97_);
lean_inc(v_v_96_);
lean_inc(v_k_95_);
lean_inc(v_size_94_);
v_isSharedCheck_163_ = !lean_is_exclusive(v_impl_91_);
if (v_isSharedCheck_163_ == 0)
{
lean_object* v_unused_164_; lean_object* v_unused_165_; lean_object* v_unused_166_; lean_object* v_unused_167_; lean_object* v_unused_168_; 
v_unused_164_ = lean_ctor_get(v_impl_91_, 4);
lean_dec(v_unused_164_);
v_unused_165_ = lean_ctor_get(v_impl_91_, 3);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_impl_91_, 2);
lean_dec(v_unused_166_);
v_unused_167_ = lean_ctor_get(v_impl_91_, 1);
lean_dec(v_unused_167_);
v_unused_168_ = lean_ctor_get(v_impl_91_, 0);
lean_dec(v_unused_168_);
v___x_108_ = v_impl_91_;
v_isShared_109_ = v_isSharedCheck_163_;
goto v_resetjp_107_;
}
else
{
lean_dec(v_impl_91_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_163_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v_size_110_; lean_object* v_size_111_; lean_object* v_k_112_; lean_object* v_v_113_; lean_object* v_l_114_; lean_object* v_r_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v_size_110_ = lean_ctor_get(v_l_97_, 0);
v_size_111_ = lean_ctor_get(v_r_98_, 0);
v_k_112_ = lean_ctor_get(v_r_98_, 1);
v_v_113_ = lean_ctor_get(v_r_98_, 2);
v_l_114_ = lean_ctor_get(v_r_98_, 3);
v_r_115_ = lean_ctor_get(v_r_98_, 4);
v___x_116_ = lean_unsigned_to_nat(2u);
v___x_117_ = lean_nat_mul(v___x_116_, v_size_110_);
v___x_118_ = lean_nat_dec_lt(v_size_111_, v___x_117_);
lean_dec(v___x_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_147_; 
lean_inc(v_r_115_);
lean_inc(v_l_114_);
lean_inc(v_v_113_);
lean_inc(v_k_112_);
v_isSharedCheck_147_ = !lean_is_exclusive(v_r_98_);
if (v_isSharedCheck_147_ == 0)
{
lean_object* v_unused_148_; lean_object* v_unused_149_; lean_object* v_unused_150_; lean_object* v_unused_151_; lean_object* v_unused_152_; 
v_unused_148_ = lean_ctor_get(v_r_98_, 4);
lean_dec(v_unused_148_);
v_unused_149_ = lean_ctor_get(v_r_98_, 3);
lean_dec(v_unused_149_);
v_unused_150_ = lean_ctor_get(v_r_98_, 2);
lean_dec(v_unused_150_);
v_unused_151_ = lean_ctor_get(v_r_98_, 1);
lean_dec(v_unused_151_);
v_unused_152_ = lean_ctor_get(v_r_98_, 0);
lean_dec(v_unused_152_);
v___x_120_ = v_r_98_;
v_isShared_121_ = v_isSharedCheck_147_;
goto v_resetjp_119_;
}
else
{
lean_dec(v_r_98_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_147_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___y_125_; lean_object* v___y_126_; lean_object* v___y_127_; lean_object* v___x_135_; lean_object* v___y_137_; 
v___x_122_ = lean_nat_add(v___x_92_, v_size_94_);
lean_dec(v_size_94_);
v___x_123_ = lean_nat_add(v___x_122_, v_size_93_);
lean_dec(v___x_122_);
v___x_135_ = lean_nat_add(v___x_92_, v_size_110_);
if (!lean_is_scalar(v_l_114_))
{
lean_object* v_size_145_; 
v_size_145_ = lean_ctor_get(v_l_114_, 0);
lean_inc(v_size_145_);
v___y_137_ = v_size_145_;
goto v___jp_136_;
}
else
{
lean_object* v___x_146_; 
v___x_146_ = lean_unsigned_to_nat(0u);
v___y_137_ = v___x_146_;
goto v___jp_136_;
}
v___jp_124_:
{
lean_object* v___x_128_; lean_object* v___x_130_; 
v___x_128_ = lean_nat_add(v___y_125_, v___y_127_);
lean_dec(v___y_127_);
lean_dec(v___y_125_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 4, v_r_85_);
lean_ctor_set(v___x_120_, 3, v_r_115_);
lean_ctor_set(v___x_120_, 2, v_v_83_);
lean_ctor_set(v___x_120_, 1, v_k_82_);
lean_ctor_set(v___x_120_, 0, v___x_128_);
v___x_130_ = v___x_120_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_r_115_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v_r_85_);
v___x_130_ = v_reuseFailAlloc_134_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
lean_object* v___x_132_; 
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 4, v___x_130_);
lean_ctor_set(v___x_108_, 3, v___y_126_);
lean_ctor_set(v___x_108_, 2, v_v_113_);
lean_ctor_set(v___x_108_, 1, v_k_112_);
lean_ctor_set(v___x_108_, 0, v___x_123_);
v___x_132_ = v___x_108_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_k_112_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v_v_113_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v___y_126_);
lean_ctor_set(v_reuseFailAlloc_133_, 4, v___x_130_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
return v___x_132_;
}
}
}
v___jp_136_:
{
lean_object* v___x_138_; lean_object* v___x_140_; 
v___x_138_ = lean_nat_add(v___x_135_, v___y_137_);
lean_dec(v___y_137_);
lean_dec(v___x_135_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_l_114_);
lean_ctor_set(v___x_87_, 3, v_l_97_);
lean_ctor_set(v___x_87_, 2, v_v_96_);
lean_ctor_set(v___x_87_, 1, v_k_95_);
lean_ctor_set(v___x_87_, 0, v___x_138_);
v___x_140_ = v___x_87_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_144_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_144_, 3, v_l_97_);
lean_ctor_set(v_reuseFailAlloc_144_, 4, v_l_114_);
v___x_140_ = v_reuseFailAlloc_144_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_141_; 
v___x_141_ = lean_nat_add(v___x_92_, v_size_93_);
if (!lean_is_scalar(v_r_115_))
{
lean_object* v_size_142_; 
v_size_142_ = lean_ctor_get(v_r_115_, 0);
lean_inc(v_size_142_);
v___y_125_ = v___x_141_;
v___y_126_ = v___x_140_;
v___y_127_ = v_size_142_;
goto v___jp_124_;
}
else
{
lean_object* v___x_143_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___y_125_ = v___x_141_;
v___y_126_ = v___x_140_;
v___y_127_ = v___x_143_;
goto v___jp_124_;
}
}
}
}
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_153_ = lean_nat_add(v___x_92_, v_size_94_);
lean_dec(v_size_94_);
v___x_154_ = lean_nat_add(v___x_153_, v_size_93_);
lean_dec(v___x_153_);
v___x_155_ = lean_nat_add(v___x_92_, v_size_93_);
v___x_156_ = lean_nat_add(v___x_155_, v_size_111_);
lean_dec(v___x_155_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 4, v_r_85_);
lean_ctor_set(v___x_108_, 3, v_r_98_);
lean_ctor_set(v___x_108_, 2, v_v_83_);
lean_ctor_set(v___x_108_, 1, v_k_82_);
lean_ctor_set(v___x_108_, 0, v___x_156_);
v___x_158_ = v___x_108_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_r_98_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_r_85_);
v___x_158_ = v_reuseFailAlloc_162_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_160_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v___x_158_);
lean_ctor_set(v___x_87_, 3, v_l_97_);
lean_ctor_set(v___x_87_, 2, v_v_96_);
lean_ctor_set(v___x_87_, 1, v_k_95_);
lean_ctor_set(v___x_87_, 0, v___x_154_);
v___x_160_ = v___x_87_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v_l_97_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
}
}
}
else
{
lean_object* v_l_169_; 
v_l_169_ = lean_ctor_get(v_impl_91_, 3);
if (!lean_is_scalar(v_l_169_))
{
lean_object* v_r_170_; lean_object* v_k_171_; lean_object* v_v_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_183_; 
lean_inc_ref(v_l_169_);
v_r_170_ = lean_ctor_get(v_impl_91_, 4);
v_k_171_ = lean_ctor_get(v_impl_91_, 1);
v_v_172_ = lean_ctor_get(v_impl_91_, 2);
v_isSharedCheck_183_ = !lean_is_exclusive(v_impl_91_);
if (v_isSharedCheck_183_ == 0)
{
lean_object* v_unused_184_; lean_object* v_unused_185_; 
v_unused_184_ = lean_ctor_get(v_impl_91_, 3);
lean_dec(v_unused_184_);
v_unused_185_ = lean_ctor_get(v_impl_91_, 0);
lean_dec(v_unused_185_);
v___x_174_ = v_impl_91_;
v_isShared_175_ = v_isSharedCheck_183_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_r_170_);
lean_inc(v_v_172_);
lean_inc(v_k_171_);
lean_dec(v_impl_91_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_183_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_178_; 
v___x_176_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_170_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 3, v_r_170_);
lean_ctor_set(v___x_174_, 2, v_v_83_);
lean_ctor_set(v___x_174_, 1, v_k_82_);
lean_ctor_set(v___x_174_, 0, v___x_92_);
v___x_178_ = v___x_174_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_182_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_182_, 3, v_r_170_);
lean_ctor_set(v_reuseFailAlloc_182_, 4, v_r_170_);
v___x_178_ = v_reuseFailAlloc_182_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_180_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v___x_178_);
lean_ctor_set(v___x_87_, 3, v_l_169_);
lean_ctor_set(v___x_87_, 2, v_v_172_);
lean_ctor_set(v___x_87_, 1, v_k_171_);
lean_ctor_set(v___x_87_, 0, v___x_176_);
v___x_180_ = v___x_87_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_176_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_k_171_);
lean_ctor_set(v_reuseFailAlloc_181_, 2, v_v_172_);
lean_ctor_set(v_reuseFailAlloc_181_, 3, v_l_169_);
lean_ctor_set(v_reuseFailAlloc_181_, 4, v___x_178_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
}
}
}
}
else
{
lean_object* v_r_186_; 
v_r_186_ = lean_ctor_get(v_impl_91_, 4);
lean_inc(v_r_186_);
if (!lean_is_scalar(v_r_186_))
{
lean_object* v_k_187_; lean_object* v_v_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_211_; 
lean_inc(v_l_169_);
v_k_187_ = lean_ctor_get(v_impl_91_, 1);
v_v_188_ = lean_ctor_get(v_impl_91_, 2);
v_isSharedCheck_211_ = !lean_is_exclusive(v_impl_91_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; lean_object* v_unused_213_; lean_object* v_unused_214_; 
v_unused_212_ = lean_ctor_get(v_impl_91_, 4);
lean_dec(v_unused_212_);
v_unused_213_ = lean_ctor_get(v_impl_91_, 3);
lean_dec(v_unused_213_);
v_unused_214_ = lean_ctor_get(v_impl_91_, 0);
lean_dec(v_unused_214_);
v___x_190_ = v_impl_91_;
v_isShared_191_ = v_isSharedCheck_211_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_v_188_);
lean_inc(v_k_187_);
lean_dec(v_impl_91_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_211_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_k_192_; lean_object* v_v_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_207_; 
v_k_192_ = lean_ctor_get(v_r_186_, 1);
v_v_193_ = lean_ctor_get(v_r_186_, 2);
v_isSharedCheck_207_ = !lean_is_exclusive(v_r_186_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; 
v_unused_208_ = lean_ctor_get(v_r_186_, 4);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_r_186_, 3);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_r_186_, 0);
lean_dec(v_unused_210_);
v___x_195_ = v_r_186_;
v_isShared_196_ = v_isSharedCheck_207_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_v_193_);
lean_inc(v_k_192_);
lean_dec(v_r_186_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_207_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_197_ = lean_unsigned_to_nat(3u);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_l_169_);
lean_ctor_set(v___x_195_, 3, v_l_169_);
lean_ctor_set(v___x_195_, 2, v_v_188_);
lean_ctor_set(v___x_195_, 1, v_k_187_);
lean_ctor_set(v___x_195_, 0, v___x_92_);
v___x_199_ = v___x_195_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_k_187_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_v_188_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v_l_169_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v_l_169_);
v___x_199_ = v_reuseFailAlloc_206_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 4, v_l_169_);
lean_ctor_set(v___x_190_, 2, v_v_83_);
lean_ctor_set(v___x_190_, 1, v_k_82_);
lean_ctor_set(v___x_190_, 0, v___x_92_);
v___x_201_ = v___x_190_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_205_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_205_, 3, v_l_169_);
lean_ctor_set(v_reuseFailAlloc_205_, 4, v_l_169_);
v___x_201_ = v_reuseFailAlloc_205_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_203_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v___x_201_);
lean_ctor_set(v___x_87_, 3, v___x_199_);
lean_ctor_set(v___x_87_, 2, v_v_193_);
lean_ctor_set(v___x_87_, 1, v_k_192_);
lean_ctor_set(v___x_87_, 0, v___x_197_);
v___x_203_ = v___x_87_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_204_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_204_, 3, v___x_199_);
lean_ctor_set(v_reuseFailAlloc_204_, 4, v___x_201_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
}
}
else
{
lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_215_ = lean_unsigned_to_nat(2u);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_r_186_);
lean_ctor_set(v___x_87_, 3, v_impl_91_);
lean_ctor_set(v___x_87_, 0, v___x_215_);
v___x_217_ = v___x_87_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_215_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_impl_91_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v_r_186_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
}
}
}
case 1:
{
lean_object* v___x_220_; 
lean_dec(v_v_83_);
lean_dec(v_k_82_);
lean_dec_ref(v_cmp_77_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 2, v_v_79_);
lean_ctor_set(v___x_87_, 1, v_k_78_);
v___x_220_ = v___x_87_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_size_81_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_k_78_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_v_79_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v_l_84_);
lean_ctor_set(v_reuseFailAlloc_221_, 4, v_r_85_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
case 2:
{
lean_object* v_impl_222_; lean_object* v___x_223_; 
lean_dec(v_size_81_);
v_impl_222_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(v_cmp_77_, v_k_78_, v_v_79_, v_r_85_);
v___x_223_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_84_))
{
lean_object* v_size_224_; lean_object* v_size_225_; lean_object* v_k_226_; lean_object* v_v_227_; lean_object* v_l_228_; lean_object* v_r_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v_size_224_ = lean_ctor_get(v_l_84_, 0);
v_size_225_ = lean_ctor_get(v_impl_222_, 0);
v_k_226_ = lean_ctor_get(v_impl_222_, 1);
v_v_227_ = lean_ctor_get(v_impl_222_, 2);
v_l_228_ = lean_ctor_get(v_impl_222_, 3);
lean_inc(v_l_228_);
v_r_229_ = lean_ctor_get(v_impl_222_, 4);
v___x_230_ = lean_unsigned_to_nat(3u);
v___x_231_ = lean_nat_mul(v___x_230_, v_size_224_);
v___x_232_ = lean_nat_dec_lt(v___x_231_, v_size_225_);
lean_dec(v___x_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
lean_dec(v_l_228_);
v___x_233_ = lean_nat_add(v___x_223_, v_size_224_);
v___x_234_ = lean_nat_add(v___x_233_, v_size_225_);
lean_dec(v___x_233_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_impl_222_);
lean_ctor_set(v___x_87_, 0, v___x_234_);
v___x_236_ = v___x_87_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_237_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_237_, 3, v_l_84_);
lean_ctor_set(v_reuseFailAlloc_237_, 4, v_impl_222_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
else
{
lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_292_; 
lean_inc(v_r_229_);
lean_inc(v_v_227_);
lean_inc(v_k_226_);
lean_inc(v_size_225_);
v_isSharedCheck_292_ = !lean_is_exclusive(v_impl_222_);
if (v_isSharedCheck_292_ == 0)
{
lean_object* v_unused_293_; lean_object* v_unused_294_; lean_object* v_unused_295_; lean_object* v_unused_296_; lean_object* v_unused_297_; 
v_unused_293_ = lean_ctor_get(v_impl_222_, 4);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_impl_222_, 3);
lean_dec(v_unused_294_);
v_unused_295_ = lean_ctor_get(v_impl_222_, 2);
lean_dec(v_unused_295_);
v_unused_296_ = lean_ctor_get(v_impl_222_, 1);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_impl_222_, 0);
lean_dec(v_unused_297_);
v___x_239_ = v_impl_222_;
v_isShared_240_ = v_isSharedCheck_292_;
goto v_resetjp_238_;
}
else
{
lean_dec(v_impl_222_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_292_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v_size_241_; lean_object* v_k_242_; lean_object* v_v_243_; lean_object* v_l_244_; lean_object* v_r_245_; lean_object* v_size_246_; lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v___x_249_; 
v_size_241_ = lean_ctor_get(v_l_228_, 0);
v_k_242_ = lean_ctor_get(v_l_228_, 1);
v_v_243_ = lean_ctor_get(v_l_228_, 2);
v_l_244_ = lean_ctor_get(v_l_228_, 3);
v_r_245_ = lean_ctor_get(v_l_228_, 4);
v_size_246_ = lean_ctor_get(v_r_229_, 0);
v___x_247_ = lean_unsigned_to_nat(2u);
v___x_248_ = lean_nat_mul(v___x_247_, v_size_246_);
v___x_249_ = lean_nat_dec_lt(v_size_241_, v___x_248_);
lean_dec(v___x_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_277_; 
lean_inc(v_r_245_);
lean_inc(v_l_244_);
lean_inc(v_v_243_);
lean_inc(v_k_242_);
v_isSharedCheck_277_ = !lean_is_exclusive(v_l_228_);
if (v_isSharedCheck_277_ == 0)
{
lean_object* v_unused_278_; lean_object* v_unused_279_; lean_object* v_unused_280_; lean_object* v_unused_281_; lean_object* v_unused_282_; 
v_unused_278_ = lean_ctor_get(v_l_228_, 4);
lean_dec(v_unused_278_);
v_unused_279_ = lean_ctor_get(v_l_228_, 3);
lean_dec(v_unused_279_);
v_unused_280_ = lean_ctor_get(v_l_228_, 2);
lean_dec(v_unused_280_);
v_unused_281_ = lean_ctor_get(v_l_228_, 1);
lean_dec(v_unused_281_);
v_unused_282_ = lean_ctor_get(v_l_228_, 0);
lean_dec(v_unused_282_);
v___x_251_ = v_l_228_;
v_isShared_252_ = v_isSharedCheck_277_;
goto v_resetjp_250_;
}
else
{
lean_dec(v_l_228_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_277_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_267_; 
v___x_253_ = lean_nat_add(v___x_223_, v_size_224_);
v___x_254_ = lean_nat_add(v___x_253_, v_size_225_);
lean_dec(v_size_225_);
if (!lean_is_scalar(v_l_244_))
{
lean_object* v_size_275_; 
v_size_275_ = lean_ctor_get(v_l_244_, 0);
lean_inc(v_size_275_);
v___y_267_ = v_size_275_;
goto v___jp_266_;
}
else
{
lean_object* v___x_276_; 
v___x_276_ = lean_unsigned_to_nat(0u);
v___y_267_ = v___x_276_;
goto v___jp_266_;
}
v___jp_255_:
{
lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_259_ = lean_nat_add(v___y_257_, v___y_258_);
lean_dec(v___y_258_);
lean_dec(v___y_257_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 4, v_r_229_);
lean_ctor_set(v___x_251_, 3, v_r_245_);
lean_ctor_set(v___x_251_, 2, v_v_227_);
lean_ctor_set(v___x_251_, 1, v_k_226_);
lean_ctor_set(v___x_251_, 0, v___x_259_);
v___x_261_ = v___x_251_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_k_226_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_v_227_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_r_245_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_r_229_);
v___x_261_ = v_reuseFailAlloc_265_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_263_; 
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 4, v___x_261_);
lean_ctor_set(v___x_239_, 3, v___y_256_);
lean_ctor_set(v___x_239_, 2, v_v_243_);
lean_ctor_set(v___x_239_, 1, v_k_242_);
lean_ctor_set(v___x_239_, 0, v___x_254_);
v___x_263_ = v___x_239_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_k_242_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_v_243_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v___y_256_);
lean_ctor_set(v_reuseFailAlloc_264_, 4, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
v___jp_266_:
{
lean_object* v___x_268_; lean_object* v___x_270_; 
v___x_268_ = lean_nat_add(v___x_253_, v___y_267_);
lean_dec(v___y_267_);
lean_dec(v___x_253_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_l_244_);
lean_ctor_set(v___x_87_, 0, v___x_268_);
v___x_270_ = v___x_87_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_274_, 3, v_l_84_);
lean_ctor_set(v_reuseFailAlloc_274_, 4, v_l_244_);
v___x_270_ = v_reuseFailAlloc_274_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
lean_object* v___x_271_; 
v___x_271_ = lean_nat_add(v___x_223_, v_size_246_);
if (!lean_is_scalar(v_r_245_))
{
lean_object* v_size_272_; 
v_size_272_ = lean_ctor_get(v_r_245_, 0);
lean_inc(v_size_272_);
v___y_256_ = v___x_270_;
v___y_257_ = v___x_271_;
v___y_258_ = v_size_272_;
goto v___jp_255_;
}
else
{
lean_object* v___x_273_; 
v___x_273_ = lean_unsigned_to_nat(0u);
v___y_256_ = v___x_270_;
v___y_257_ = v___x_271_;
v___y_258_ = v___x_273_;
goto v___jp_255_;
}
}
}
}
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_283_ = lean_nat_add(v___x_223_, v_size_224_);
v___x_284_ = lean_nat_add(v___x_283_, v_size_225_);
lean_dec(v_size_225_);
v___x_285_ = lean_nat_add(v___x_283_, v_size_241_);
lean_dec(v___x_283_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 4, v_l_228_);
lean_ctor_set(v___x_239_, 3, v_l_84_);
lean_ctor_set(v___x_239_, 2, v_v_83_);
lean_ctor_set(v___x_239_, 1, v_k_82_);
lean_ctor_set(v___x_239_, 0, v___x_285_);
v___x_287_ = v___x_239_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_291_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_291_, 3, v_l_84_);
lean_ctor_set(v_reuseFailAlloc_291_, 4, v_l_228_);
v___x_287_ = v_reuseFailAlloc_291_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_289_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_r_229_);
lean_ctor_set(v___x_87_, 3, v___x_287_);
lean_ctor_set(v___x_87_, 2, v_v_227_);
lean_ctor_set(v___x_87_, 1, v_k_226_);
lean_ctor_set(v___x_87_, 0, v___x_284_);
v___x_289_ = v___x_87_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_284_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_k_226_);
lean_ctor_set(v_reuseFailAlloc_290_, 2, v_v_227_);
lean_ctor_set(v_reuseFailAlloc_290_, 3, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_290_, 4, v_r_229_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
}
}
}
else
{
lean_object* v_l_298_; 
v_l_298_ = lean_ctor_get(v_impl_222_, 3);
lean_inc(v_l_298_);
if (!lean_is_scalar(v_l_298_))
{
lean_object* v_r_299_; lean_object* v_k_300_; lean_object* v_v_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_324_; 
v_r_299_ = lean_ctor_get(v_impl_222_, 4);
v_k_300_ = lean_ctor_get(v_impl_222_, 1);
v_v_301_ = lean_ctor_get(v_impl_222_, 2);
v_isSharedCheck_324_ = !lean_is_exclusive(v_impl_222_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; lean_object* v_unused_326_; 
v_unused_325_ = lean_ctor_get(v_impl_222_, 3);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_impl_222_, 0);
lean_dec(v_unused_326_);
v___x_303_ = v_impl_222_;
v_isShared_304_ = v_isSharedCheck_324_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_r_299_);
lean_inc(v_v_301_);
lean_inc(v_k_300_);
lean_dec(v_impl_222_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_324_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v_k_305_; lean_object* v_v_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_320_; 
v_k_305_ = lean_ctor_get(v_l_298_, 1);
v_v_306_ = lean_ctor_get(v_l_298_, 2);
v_isSharedCheck_320_ = !lean_is_exclusive(v_l_298_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; lean_object* v_unused_322_; lean_object* v_unused_323_; 
v_unused_321_ = lean_ctor_get(v_l_298_, 4);
lean_dec(v_unused_321_);
v_unused_322_ = lean_ctor_get(v_l_298_, 3);
lean_dec(v_unused_322_);
v_unused_323_ = lean_ctor_get(v_l_298_, 0);
lean_dec(v_unused_323_);
v___x_308_ = v_l_298_;
v_isShared_309_ = v_isSharedCheck_320_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_v_306_);
lean_inc(v_k_305_);
lean_dec(v_l_298_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_320_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_310_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_299_, 2);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 4, v_r_299_);
lean_ctor_set(v___x_308_, 3, v_r_299_);
lean_ctor_set(v___x_308_, 2, v_v_83_);
lean_ctor_set(v___x_308_, 1, v_k_82_);
lean_ctor_set(v___x_308_, 0, v___x_223_);
v___x_312_ = v___x_308_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_319_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_319_, 3, v_r_299_);
lean_ctor_set(v_reuseFailAlloc_319_, 4, v_r_299_);
v___x_312_ = v_reuseFailAlloc_319_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_314_; 
lean_inc(v_r_299_);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 3, v_r_299_);
lean_ctor_set(v___x_303_, 0, v___x_223_);
v___x_314_ = v___x_303_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v_k_300_);
lean_ctor_set(v_reuseFailAlloc_318_, 2, v_v_301_);
lean_ctor_set(v_reuseFailAlloc_318_, 3, v_r_299_);
lean_ctor_set(v_reuseFailAlloc_318_, 4, v_r_299_);
v___x_314_ = v_reuseFailAlloc_318_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_316_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v___x_314_);
lean_ctor_set(v___x_87_, 3, v___x_312_);
lean_ctor_set(v___x_87_, 2, v_v_306_);
lean_ctor_set(v___x_87_, 1, v_k_305_);
lean_ctor_set(v___x_87_, 0, v___x_310_);
v___x_316_ = v___x_87_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_k_305_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v_v_306_);
lean_ctor_set(v_reuseFailAlloc_317_, 3, v___x_312_);
lean_ctor_set(v_reuseFailAlloc_317_, 4, v___x_314_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
return v___x_316_;
}
}
}
}
}
}
else
{
lean_object* v_r_327_; 
v_r_327_ = lean_ctor_get(v_impl_222_, 4);
lean_inc(v_r_327_);
if (!lean_is_scalar(v_r_327_))
{
lean_object* v_k_328_; lean_object* v_v_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_340_; 
v_k_328_ = lean_ctor_get(v_impl_222_, 1);
v_v_329_ = lean_ctor_get(v_impl_222_, 2);
v_isSharedCheck_340_ = !lean_is_exclusive(v_impl_222_);
if (v_isSharedCheck_340_ == 0)
{
lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; 
v_unused_341_ = lean_ctor_get(v_impl_222_, 4);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_impl_222_, 3);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_impl_222_, 0);
lean_dec(v_unused_343_);
v___x_331_ = v_impl_222_;
v_isShared_332_ = v_isSharedCheck_340_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_v_329_);
lean_inc(v_k_328_);
lean_dec(v_impl_222_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_340_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_333_ = lean_unsigned_to_nat(3u);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 4, v_l_298_);
lean_ctor_set(v___x_331_, 2, v_v_83_);
lean_ctor_set(v___x_331_, 1, v_k_82_);
lean_ctor_set(v___x_331_, 0, v___x_223_);
v___x_335_ = v___x_331_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v_l_298_);
lean_ctor_set(v_reuseFailAlloc_339_, 4, v_l_298_);
v___x_335_ = v_reuseFailAlloc_339_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_337_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_r_327_);
lean_ctor_set(v___x_87_, 3, v___x_335_);
lean_ctor_set(v___x_87_, 2, v_v_329_);
lean_ctor_set(v___x_87_, 1, v_k_328_);
lean_ctor_set(v___x_87_, 0, v___x_333_);
v___x_337_ = v___x_87_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_k_328_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_v_329_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_338_, 4, v_r_327_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
}
}
else
{
lean_object* v___x_344_; lean_object* v___x_346_; 
v___x_344_ = lean_unsigned_to_nat(2u);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v_impl_222_);
lean_ctor_set(v___x_87_, 3, v_r_327_);
lean_ctor_set(v___x_87_, 0, v___x_344_);
v___x_346_ = v___x_87_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_344_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_k_82_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v_v_83_);
lean_ctor_set(v_reuseFailAlloc_347_, 3, v_r_327_);
lean_ctor_set(v_reuseFailAlloc_347_, 4, v_impl_222_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_349_; lean_object* v___x_350_; 
lean_dec_ref(v_cmp_77_);
v___x_349_ = lean_unsigned_to_nat(1u);
v___x_350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v_k_78_);
lean_ctor_set(v___x_350_, 2, v_v_79_);
lean_ctor_set(v___x_350_, 3, v_t_80_);
lean_ctor_set(v___x_350_, 4, v_t_80_);
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg(lean_object* v_items_351_, lean_object* v_cmp_352_, lean_object* v_n_353_, lean_object* v_j_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_zero_356_; uint8_t v_isZero_357_; 
v_zero_356_ = lean_unsigned_to_nat(0u);
v_isZero_357_ = lean_nat_dec_eq(v_j_354_, v_zero_356_);
if (v_isZero_357_ == 1)
{
lean_dec(v_j_354_);
lean_dec_ref(v_cmp_352_);
return v_a_355_;
}
else
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v_fst_360_; lean_object* v_one_361_; lean_object* v_n_362_; lean_object* v___x_363_; 
v___x_358_ = lean_nat_sub(v_n_353_, v_j_354_);
v___x_359_ = lean_array_fget_borrowed(v_items_351_, v___x_358_);
v_fst_360_ = lean_ctor_get(v___x_359_, 0);
v_one_361_ = lean_unsigned_to_nat(1u);
v_n_362_ = lean_nat_sub(v_j_354_, v_one_361_);
lean_dec(v_j_354_);
lean_inc(v_fst_360_);
lean_inc_ref(v_cmp_352_);
v___x_363_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(v_cmp_352_, v_fst_360_, v___x_358_, v_a_355_);
v_j_354_ = v_n_362_;
v_a_355_ = v___x_363_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg___boxed(lean_object* v_items_365_, lean_object* v_cmp_366_, lean_object* v_n_367_, lean_object* v_j_368_, lean_object* v_a_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg(v_items_365_, v_cmp_366_, v_n_367_, v_j_368_, v_a_369_);
lean_dec(v_n_367_);
lean_dec_ref(v_items_365_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_ofArray___redArg(lean_object* v_cmp_371_, lean_object* v_items_372_){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v_indices_375_; lean_object* v___x_376_; 
v___x_373_ = lean_array_get_size(v_items_372_);
v___x_374_ = lean_box(1);
v_indices_375_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg(v_items_372_, v_cmp_371_, v___x_373_, v___x_373_, v___x_374_);
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v_items_372_);
lean_ctor_set(v___x_376_, 1, v_indices_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_ofArray(lean_object* v_00_u03b1_377_, lean_object* v_00_u03b2_378_, lean_object* v_cmp_379_, lean_object* v_items_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Lake_Toml_RBDict_ofArray___redArg(v_cmp_379_, v_items_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0(lean_object* v_00_u03b1_382_, lean_object* v_cmp_383_, lean_object* v_00_u03b2_384_, lean_object* v_k_385_, lean_object* v_v_386_, lean_object* v_t_387_, lean_object* v_hl_388_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(v_cmp_383_, v_k_385_, v_v_386_, v_t_387_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1(lean_object* v_00_u03b1_390_, lean_object* v_00_u03b2_391_, lean_object* v_items_392_, lean_object* v_cmp_393_, lean_object* v_n_394_, lean_object* v_j_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___redArg(v_items_392_, v_cmp_393_, v_n_394_, v_j_395_, v_a_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1___boxed(lean_object* v_00_u03b1_399_, lean_object* v_00_u03b2_400_, lean_object* v_items_401_, lean_object* v_cmp_402_, lean_object* v_n_403_, lean_object* v_j_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Toml_RBDict_ofArray_spec__1(v_00_u03b1_399_, v_00_u03b2_400_, v_items_401_, v_cmp_402_, v_n_403_, v_j_404_, v_a_405_, v_a_406_);
lean_dec(v_n_403_);
lean_dec_ref(v_items_401_);
return v_res_407_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq___redArg(lean_object* v_inst_408_, lean_object* v_self_409_, lean_object* v_other_410_){
_start:
{
lean_object* v_items_411_; lean_object* v_items_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v_items_411_ = lean_ctor_get(v_self_409_, 0);
v_items_412_ = lean_ctor_get(v_other_410_, 0);
v___x_413_ = lean_array_get_size(v_items_411_);
v___x_414_ = lean_array_get_size(v_items_412_);
v___x_415_ = lean_nat_dec_eq(v___x_413_, v___x_414_);
if (v___x_415_ == 0)
{
lean_dec_ref(v_inst_408_);
return v___x_415_;
}
else
{
uint8_t v___x_416_; 
v___x_416_ = l_Array_isEqvAux___redArg(v_items_411_, v_items_412_, v_inst_408_, v___x_413_);
return v___x_416_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___redArg___boxed(lean_object* v_inst_417_, lean_object* v_self_418_, lean_object* v_other_419_){
_start:
{
uint8_t v_res_420_; lean_object* v_r_421_; 
v_res_420_ = l_Lake_Toml_RBDict_beq___redArg(v_inst_417_, v_self_418_, v_other_419_);
lean_dec_ref(v_other_419_);
lean_dec_ref(v_self_418_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq(lean_object* v_00_u03b1_422_, lean_object* v_00_u03b2_423_, lean_object* v_cmp_424_, lean_object* v_inst_425_, lean_object* v_self_426_, lean_object* v_other_427_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = l_Lake_Toml_RBDict_beq___redArg(v_inst_425_, v_self_426_, v_other_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___boxed(lean_object* v_00_u03b1_429_, lean_object* v_00_u03b2_430_, lean_object* v_cmp_431_, lean_object* v_inst_432_, lean_object* v_self_433_, lean_object* v_other_434_){
_start:
{
uint8_t v_res_435_; lean_object* v_r_436_; 
v_res_435_ = l_Lake_Toml_RBDict_beq(v_00_u03b1_429_, v_00_u03b2_430_, v_cmp_431_, v_inst_432_, v_self_433_, v_other_434_);
lean_dec_ref(v_other_434_);
lean_dec_ref(v_self_433_);
lean_dec_ref(v_cmp_431_);
v_r_436_ = lean_box(v_res_435_);
return v_r_436_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instBEqOfProd___redArg(lean_object* v_cmp_437_, lean_object* v_inst_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_beq___boxed), 6, 4);
lean_closure_set(v___x_439_, 0, lean_box(0));
lean_closure_set(v___x_439_, 1, lean_box(0));
lean_closure_set(v___x_439_, 2, v_cmp_437_);
lean_closure_set(v___x_439_, 3, v_inst_438_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instBEqOfProd(lean_object* v_00_u03b1_440_, lean_object* v_00_u03b2_441_, lean_object* v_cmp_442_, lean_object* v_inst_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_beq___boxed), 6, 4);
lean_closure_set(v___x_444_, 0, lean_box(0));
lean_closure_set(v___x_444_, 1, lean_box(0));
lean_closure_set(v___x_444_, 2, v_cmp_442_);
lean_closure_set(v___x_444_, 3, v_inst_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size___redArg(lean_object* v_t_445_){
_start:
{
lean_object* v_items_446_; lean_object* v___x_447_; 
v_items_446_ = lean_ctor_get(v_t_445_, 0);
v___x_447_ = lean_array_get_size(v_items_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size___redArg___boxed(lean_object* v_t_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Lake_Toml_RBDict_size___redArg(v_t_448_);
lean_dec_ref(v_t_448_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size(lean_object* v_00_u03b1_450_, lean_object* v_00_u03b2_451_, lean_object* v_cmp_452_, lean_object* v_t_453_){
_start:
{
lean_object* v_items_454_; lean_object* v___x_455_; 
v_items_454_ = lean_ctor_get(v_t_453_, 0);
v___x_455_ = lean_array_get_size(v_items_454_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_size___boxed(lean_object* v_00_u03b1_456_, lean_object* v_00_u03b2_457_, lean_object* v_cmp_458_, lean_object* v_t_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l_Lake_Toml_RBDict_size(v_00_u03b1_456_, v_00_u03b2_457_, v_cmp_458_, v_t_459_);
lean_dec_ref(v_t_459_);
lean_dec_ref(v_cmp_458_);
return v_res_460_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_isEmpty___redArg(lean_object* v_t_461_){
_start:
{
lean_object* v_items_462_; lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v___x_465_; 
v_items_462_ = lean_ctor_get(v_t_461_, 0);
v___x_463_ = lean_array_get_size(v_items_462_);
v___x_464_ = lean_unsigned_to_nat(0u);
v___x_465_ = lean_nat_dec_eq(v___x_463_, v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_isEmpty___redArg___boxed(lean_object* v_t_466_){
_start:
{
uint8_t v_res_467_; lean_object* v_r_468_; 
v_res_467_ = l_Lake_Toml_RBDict_isEmpty___redArg(v_t_466_);
lean_dec_ref(v_t_466_);
v_r_468_ = lean_box(v_res_467_);
return v_r_468_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_isEmpty(lean_object* v_00_u03b1_469_, lean_object* v_00_u03b2_470_, lean_object* v_cmp_471_, lean_object* v_t_472_){
_start:
{
lean_object* v_items_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; 
v_items_473_ = lean_ctor_get(v_t_472_, 0);
v___x_474_ = lean_array_get_size(v_items_473_);
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_476_ = lean_nat_dec_eq(v___x_474_, v___x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_isEmpty___boxed(lean_object* v_00_u03b1_477_, lean_object* v_00_u03b2_478_, lean_object* v_cmp_479_, lean_object* v_t_480_){
_start:
{
uint8_t v_res_481_; lean_object* v_r_482_; 
v_res_481_ = l_Lake_Toml_RBDict_isEmpty(v_00_u03b1_477_, v_00_u03b2_478_, v_cmp_479_, v_t_480_);
lean_dec_ref(v_t_480_);
lean_dec_ref(v_cmp_479_);
v_r_482_ = lean_box(v_res_481_);
return v_r_482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg(size_t v_sz_483_, size_t v_i_484_, lean_object* v_bs_485_){
_start:
{
uint8_t v___x_486_; 
v___x_486_ = lean_usize_dec_lt(v_i_484_, v_sz_483_);
if (v___x_486_ == 0)
{
return v_bs_485_;
}
else
{
lean_object* v_v_487_; lean_object* v_fst_488_; lean_object* v___x_489_; lean_object* v_bs_x27_490_; size_t v___x_491_; size_t v___x_492_; lean_object* v___x_493_; 
v_v_487_ = lean_array_uget_borrowed(v_bs_485_, v_i_484_);
v_fst_488_ = lean_ctor_get(v_v_487_, 0);
lean_inc(v_fst_488_);
v___x_489_ = lean_unsigned_to_nat(0u);
v_bs_x27_490_ = lean_array_uset(v_bs_485_, v_i_484_, v___x_489_);
v___x_491_ = ((size_t)1ULL);
v___x_492_ = lean_usize_add(v_i_484_, v___x_491_);
v___x_493_ = lean_array_uset(v_bs_x27_490_, v_i_484_, v_fst_488_);
v_i_484_ = v___x_492_;
v_bs_485_ = v___x_493_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg___boxed(lean_object* v_sz_495_, lean_object* v_i_496_, lean_object* v_bs_497_){
_start:
{
size_t v_sz_boxed_498_; size_t v_i_boxed_499_; lean_object* v_res_500_; 
v_sz_boxed_498_ = lean_unbox_usize(v_sz_495_);
lean_dec(v_sz_495_);
v_i_boxed_499_ = lean_unbox_usize(v_i_496_);
lean_dec(v_i_496_);
v_res_500_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg(v_sz_boxed_498_, v_i_boxed_499_, v_bs_497_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_keys___redArg(lean_object* v_t_501_){
_start:
{
lean_object* v_items_502_; size_t v_sz_503_; size_t v___x_504_; lean_object* v___x_505_; 
v_items_502_ = lean_ctor_get(v_t_501_, 0);
lean_inc_ref(v_items_502_);
lean_dec_ref(v_t_501_);
v_sz_503_ = lean_array_size(v_items_502_);
v___x_504_ = ((size_t)0ULL);
v___x_505_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg(v_sz_503_, v___x_504_, v_items_502_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_keys(lean_object* v_00_u03b1_506_, lean_object* v_00_u03b2_507_, lean_object* v_cmp_508_, lean_object* v_t_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Lake_Toml_RBDict_keys___redArg(v_t_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_keys___boxed(lean_object* v_00_u03b1_511_, lean_object* v_00_u03b2_512_, lean_object* v_cmp_513_, lean_object* v_t_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Lake_Toml_RBDict_keys(v_00_u03b1_511_, v_00_u03b2_512_, v_cmp_513_, v_t_514_);
lean_dec_ref(v_cmp_513_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0(lean_object* v_00_u03b1_516_, lean_object* v_00_u03b2_517_, size_t v_sz_518_, size_t v_i_519_, lean_object* v_bs_520_){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___redArg(v_sz_518_, v_i_519_, v_bs_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0___boxed(lean_object* v_00_u03b1_522_, lean_object* v_00_u03b2_523_, lean_object* v_sz_524_, lean_object* v_i_525_, lean_object* v_bs_526_){
_start:
{
size_t v_sz_boxed_527_; size_t v_i_boxed_528_; lean_object* v_res_529_; 
v_sz_boxed_527_ = lean_unbox_usize(v_sz_524_);
lean_dec(v_sz_524_);
v_i_boxed_528_ = lean_unbox_usize(v_i_525_);
lean_dec(v_i_525_);
v_res_529_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_keys_spec__0(v_00_u03b1_522_, v_00_u03b2_523_, v_sz_boxed_527_, v_i_boxed_528_, v_bs_526_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg(size_t v_sz_530_, size_t v_i_531_, lean_object* v_bs_532_){
_start:
{
uint8_t v___x_533_; 
v___x_533_ = lean_usize_dec_lt(v_i_531_, v_sz_530_);
if (v___x_533_ == 0)
{
return v_bs_532_;
}
else
{
lean_object* v_v_534_; lean_object* v_snd_535_; lean_object* v___x_536_; lean_object* v_bs_x27_537_; size_t v___x_538_; size_t v___x_539_; lean_object* v___x_540_; 
v_v_534_ = lean_array_uget_borrowed(v_bs_532_, v_i_531_);
v_snd_535_ = lean_ctor_get(v_v_534_, 1);
lean_inc(v_snd_535_);
v___x_536_ = lean_unsigned_to_nat(0u);
v_bs_x27_537_ = lean_array_uset(v_bs_532_, v_i_531_, v___x_536_);
v___x_538_ = ((size_t)1ULL);
v___x_539_ = lean_usize_add(v_i_531_, v___x_538_);
v___x_540_ = lean_array_uset(v_bs_x27_537_, v_i_531_, v_snd_535_);
v_i_531_ = v___x_539_;
v_bs_532_ = v___x_540_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg___boxed(lean_object* v_sz_542_, lean_object* v_i_543_, lean_object* v_bs_544_){
_start:
{
size_t v_sz_boxed_545_; size_t v_i_boxed_546_; lean_object* v_res_547_; 
v_sz_boxed_545_ = lean_unbox_usize(v_sz_542_);
lean_dec(v_sz_542_);
v_i_boxed_546_ = lean_unbox_usize(v_i_543_);
lean_dec(v_i_543_);
v_res_547_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg(v_sz_boxed_545_, v_i_boxed_546_, v_bs_544_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_values___redArg(lean_object* v_t_548_){
_start:
{
lean_object* v_items_549_; size_t v_sz_550_; size_t v___x_551_; lean_object* v___x_552_; 
v_items_549_ = lean_ctor_get(v_t_548_, 0);
lean_inc_ref(v_items_549_);
lean_dec_ref(v_t_548_);
v_sz_550_ = lean_array_size(v_items_549_);
v___x_551_ = ((size_t)0ULL);
v___x_552_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg(v_sz_550_, v___x_551_, v_items_549_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_values(lean_object* v_00_u03b1_553_, lean_object* v_00_u03b2_554_, lean_object* v_cmp_555_, lean_object* v_t_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l_Lake_Toml_RBDict_values___redArg(v_t_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_values___boxed(lean_object* v_00_u03b1_558_, lean_object* v_00_u03b2_559_, lean_object* v_cmp_560_, lean_object* v_t_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Lake_Toml_RBDict_values(v_00_u03b1_558_, v_00_u03b2_559_, v_cmp_560_, v_t_561_);
lean_dec_ref(v_cmp_560_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0(lean_object* v_00_u03b1_563_, lean_object* v_00_u03b2_564_, size_t v_sz_565_, size_t v_i_566_, lean_object* v_bs_567_){
_start:
{
lean_object* v___x_568_; 
v___x_568_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___redArg(v_sz_565_, v_i_566_, v_bs_567_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0___boxed(lean_object* v_00_u03b1_569_, lean_object* v_00_u03b2_570_, lean_object* v_sz_571_, lean_object* v_i_572_, lean_object* v_bs_573_){
_start:
{
size_t v_sz_boxed_574_; size_t v_i_boxed_575_; lean_object* v_res_576_; 
v_sz_boxed_574_ = lean_unbox_usize(v_sz_571_);
lean_dec(v_sz_571_);
v_i_boxed_575_ = lean_unbox_usize(v_i_572_);
lean_dec(v_i_572_);
v_res_576_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_RBDict_values_spec__0(v_00_u03b1_569_, v_00_u03b2_570_, v_sz_boxed_574_, v_i_boxed_575_, v_bs_573_);
return v_res_576_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg(lean_object* v_cmp_577_, lean_object* v_k_578_, lean_object* v_t_579_){
_start:
{
if (!lean_is_scalar(v_t_579_))
{
lean_object* v_k_580_; lean_object* v_l_581_; lean_object* v_r_582_; lean_object* v___x_583_; uint8_t v___x_584_; 
v_k_580_ = lean_ctor_get(v_t_579_, 1);
lean_inc(v_k_580_);
v_l_581_ = lean_ctor_get(v_t_579_, 3);
lean_inc(v_l_581_);
v_r_582_ = lean_ctor_get(v_t_579_, 4);
lean_inc(v_r_582_);
lean_dec_ref_known(v_t_579_, 5);
lean_inc_ref(v_cmp_577_);
lean_inc(v_k_578_);
v___x_583_ = lean_apply_2(v_cmp_577_, v_k_578_, v_k_580_);
v___x_584_ = lean_unbox(v___x_583_);
switch(v___x_584_)
{
case 0:
{
lean_dec(v_r_582_);
v_t_579_ = v_l_581_;
goto _start;
}
case 1:
{
uint8_t v___x_586_; 
lean_dec(v_r_582_);
lean_dec(v_l_581_);
lean_dec(v_k_578_);
lean_dec_ref(v_cmp_577_);
v___x_586_ = 1;
return v___x_586_;
}
case 2:
{
lean_dec(v_l_581_);
v_t_579_ = v_r_582_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_588_; 
lean_dec(v_k_578_);
lean_dec_ref(v_cmp_577_);
v___x_588_ = 0;
return v___x_588_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg___boxed(lean_object* v_cmp_589_, lean_object* v_k_590_, lean_object* v_t_591_){
_start:
{
uint8_t v_res_592_; lean_object* v_r_593_; 
v_res_592_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg(v_cmp_589_, v_k_590_, v_t_591_);
v_r_593_ = lean_box(v_res_592_);
return v_r_593_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_contains___redArg(lean_object* v_cmp_594_, lean_object* v_k_595_, lean_object* v_t_596_){
_start:
{
lean_object* v_indices_597_; uint8_t v___x_598_; 
v_indices_597_ = lean_ctor_get(v_t_596_, 1);
lean_inc(v_indices_597_);
lean_dec_ref(v_t_596_);
v___x_598_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg(v_cmp_594_, v_k_595_, v_indices_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_contains___redArg___boxed(lean_object* v_cmp_599_, lean_object* v_k_600_, lean_object* v_t_601_){
_start:
{
uint8_t v_res_602_; lean_object* v_r_603_; 
v_res_602_ = l_Lake_Toml_RBDict_contains___redArg(v_cmp_599_, v_k_600_, v_t_601_);
v_r_603_ = lean_box(v_res_602_);
return v_r_603_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_contains(lean_object* v_00_u03b1_604_, lean_object* v_00_u03b2_605_, lean_object* v_cmp_606_, lean_object* v_k_607_, lean_object* v_t_608_){
_start:
{
uint8_t v___x_609_; 
v___x_609_ = l_Lake_Toml_RBDict_contains___redArg(v_cmp_606_, v_k_607_, v_t_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_contains___boxed(lean_object* v_00_u03b1_610_, lean_object* v_00_u03b2_611_, lean_object* v_cmp_612_, lean_object* v_k_613_, lean_object* v_t_614_){
_start:
{
uint8_t v_res_615_; lean_object* v_r_616_; 
v_res_615_ = l_Lake_Toml_RBDict_contains(v_00_u03b1_610_, v_00_u03b2_611_, v_cmp_612_, v_k_613_, v_t_614_);
v_r_616_ = lean_box(v_res_615_);
return v_r_616_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0(lean_object* v_00_u03b1_617_, lean_object* v_cmp_618_, lean_object* v_00_u03b2_619_, lean_object* v_k_620_, lean_object* v_t_621_){
_start:
{
uint8_t v___x_622_; 
v___x_622_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___redArg(v_cmp_618_, v_k_620_, v_t_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0___boxed(lean_object* v_00_u03b1_623_, lean_object* v_cmp_624_, lean_object* v_00_u03b2_625_, lean_object* v_k_626_, lean_object* v_t_627_){
_start:
{
uint8_t v_res_628_; lean_object* v_r_629_; 
v_res_628_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_Toml_RBDict_contains_spec__0(v_00_u03b1_623_, v_cmp_624_, v_00_u03b2_625_, v_k_626_, v_t_627_);
v_r_629_ = lean_box(v_res_628_);
return v_r_629_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_Toml_RBDict_findIdx_x3f_spec__0___redArg(lean_object* v_cmp_630_, lean_object* v_t_631_, lean_object* v_k_632_){
_start:
{
if (!lean_is_scalar(v_t_631_))
{
lean_object* v_k_633_; lean_object* v_v_634_; lean_object* v_l_635_; lean_object* v_r_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v_k_633_ = lean_ctor_get(v_t_631_, 1);
lean_inc(v_k_633_);
v_v_634_ = lean_ctor_get(v_t_631_, 2);
lean_inc(v_v_634_);
v_l_635_ = lean_ctor_get(v_t_631_, 3);
lean_inc(v_l_635_);
v_r_636_ = lean_ctor_get(v_t_631_, 4);
lean_inc(v_r_636_);
lean_dec_ref_known(v_t_631_, 5);
lean_inc_ref(v_cmp_630_);
lean_inc(v_k_632_);
v___x_637_ = lean_apply_2(v_cmp_630_, v_k_632_, v_k_633_);
v___x_638_ = lean_unbox(v___x_637_);
switch(v___x_638_)
{
case 0:
{
lean_dec(v_r_636_);
lean_dec(v_v_634_);
v_t_631_ = v_l_635_;
goto _start;
}
case 1:
{
lean_object* v___x_640_; 
lean_dec(v_r_636_);
lean_dec(v_l_635_);
lean_dec(v_k_632_);
lean_dec_ref(v_cmp_630_);
v___x_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_640_, 0, v_v_634_);
return v___x_640_;
}
case 2:
{
lean_dec(v_l_635_);
lean_dec(v_v_634_);
v_t_631_ = v_r_636_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_642_; 
lean_dec(v_k_632_);
lean_dec_ref(v_cmp_630_);
v___x_642_ = lean_box(0);
return v___x_642_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findIdx_x3f___redArg(lean_object* v_cmp_643_, lean_object* v_k_644_, lean_object* v_t_645_){
_start:
{
lean_object* v_items_646_; lean_object* v_indices_647_; lean_object* v___x_648_; 
v_items_646_ = lean_ctor_get(v_t_645_, 0);
lean_inc_ref(v_items_646_);
v_indices_647_ = lean_ctor_get(v_t_645_, 1);
lean_inc(v_indices_647_);
lean_dec_ref(v_t_645_);
v___x_648_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_Toml_RBDict_findIdx_x3f_spec__0___redArg(v_cmp_643_, v_indices_647_, v_k_644_);
if (!lean_is_scalar(v___x_648_))
{
lean_object* v_val_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_660_; 
v_val_650_ = lean_ctor_get(v___x_648_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v___x_648_);
if (v_isSharedCheck_660_ == 0)
{
v___x_652_ = v___x_648_;
v_isShared_653_ = v_isSharedCheck_660_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_val_650_);
lean_dec(v___x_648_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_660_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_654_; uint8_t v___x_655_; 
v___x_654_ = lean_array_get_size(v_items_646_);
lean_dec_ref(v_items_646_);
v___x_655_ = lean_nat_dec_lt(v_val_650_, v___x_654_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; 
lean_del_object(v___x_652_);
lean_dec(v_val_650_);
v___x_656_ = lean_box(0);
return v___x_656_;
}
else
{
lean_object* v___x_658_; 
if (v_isShared_653_ == 0)
{
v___x_658_ = v___x_652_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_val_650_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
}
}
else
{
lean_object* v___x_649_; 
lean_dec_ref(v_items_646_);
v___x_649_ = lean_box(0);
return v___x_649_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findIdx_x3f(lean_object* v_00_u03b1_661_, lean_object* v_00_u03b2_662_, lean_object* v_cmp_663_, lean_object* v_k_664_, lean_object* v_t_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_Lake_Toml_RBDict_findIdx_x3f___redArg(v_cmp_663_, v_k_664_, v_t_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_Toml_RBDict_findIdx_x3f_spec__0(lean_object* v_00_u03b1_667_, lean_object* v_cmp_668_, lean_object* v_00_u03b4_669_, lean_object* v_t_670_, lean_object* v_k_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_Toml_RBDict_findIdx_x3f_spec__0___redArg(v_cmp_668_, v_t_670_, v_k_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findEntry_x3f___redArg(lean_object* v_cmp_673_, lean_object* v_k_674_, lean_object* v_t_675_){
_start:
{
lean_object* v___x_676_; 
lean_inc_ref(v_t_675_);
v___x_676_ = l_Lake_Toml_RBDict_findIdx_x3f___redArg(v_cmp_673_, v_k_674_, v_t_675_);
if (!lean_is_scalar(v___x_676_))
{
lean_object* v_val_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_687_; 
v_val_678_ = lean_ctor_get(v___x_676_, 0);
v_isSharedCheck_687_ = !lean_is_exclusive(v___x_676_);
if (v_isSharedCheck_687_ == 0)
{
v___x_680_ = v___x_676_;
v_isShared_681_ = v_isSharedCheck_687_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_val_678_);
lean_dec(v___x_676_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_687_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v_items_682_; lean_object* v___x_683_; lean_object* v___x_685_; 
v_items_682_ = lean_ctor_get(v_t_675_, 0);
lean_inc_ref(v_items_682_);
lean_dec_ref(v_t_675_);
v___x_683_ = lean_array_fget(v_items_682_, v_val_678_);
lean_dec(v_val_678_);
lean_dec_ref(v_items_682_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 0, v___x_683_);
v___x_685_ = v___x_680_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v___x_683_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
}
else
{
lean_object* v___x_677_; 
lean_dec_ref(v_t_675_);
v___x_677_ = lean_box(0);
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_findEntry_x3f(lean_object* v_00_u03b1_688_, lean_object* v_00_u03b2_689_, lean_object* v_cmp_690_, lean_object* v_k_691_, lean_object* v_t_692_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l_Lake_Toml_RBDict_findEntry_x3f___redArg(v_cmp_690_, v_k_691_, v_t_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_find_x3f___redArg(lean_object* v_cmp_694_, lean_object* v_k_695_, lean_object* v_t_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Lake_Toml_RBDict_findEntry_x3f___redArg(v_cmp_694_, v_k_695_, v_t_696_);
if (!lean_is_scalar(v___x_697_))
{
lean_object* v_val_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_707_; 
v_val_699_ = lean_ctor_get(v___x_697_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_697_);
if (v_isSharedCheck_707_ == 0)
{
v___x_701_ = v___x_697_;
v_isShared_702_ = v_isSharedCheck_707_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_val_699_);
lean_dec(v___x_697_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_707_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v_snd_703_; lean_object* v___x_705_; 
v_snd_703_ = lean_ctor_get(v_val_699_, 1);
lean_inc(v_snd_703_);
lean_dec(v_val_699_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 0, v_snd_703_);
v___x_705_ = v___x_701_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_snd_703_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
else
{
lean_object* v___x_698_; 
v___x_698_ = lean_box(0);
return v___x_698_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_find_x3f(lean_object* v_00_u03b1_708_, lean_object* v_00_u03b2_709_, lean_object* v_cmp_710_, lean_object* v_k_711_, lean_object* v_t_712_){
_start:
{
lean_object* v___x_713_; 
v___x_713_ = l_Lake_Toml_RBDict_findEntry_x3f___redArg(v_cmp_710_, v_k_711_, v_t_712_);
if (!lean_is_scalar(v___x_713_))
{
lean_object* v_val_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_723_; 
v_val_715_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_723_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_723_ == 0)
{
v___x_717_ = v___x_713_;
v_isShared_718_ = v_isSharedCheck_723_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_val_715_);
lean_dec(v___x_713_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_723_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v_snd_719_; lean_object* v___x_721_; 
v_snd_719_ = lean_ctor_get(v_val_715_, 1);
lean_inc(v_snd_719_);
lean_dec(v_val_715_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 0, v_snd_719_);
v___x_721_ = v___x_717_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_snd_719_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
else
{
lean_object* v___x_714_; 
v___x_714_ = lean_box(0);
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_push___redArg(lean_object* v_cmp_724_, lean_object* v_k_725_, lean_object* v_v_726_, lean_object* v_t_727_){
_start:
{
lean_object* v_items_728_; lean_object* v_indices_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_740_; 
v_items_728_ = lean_ctor_get(v_t_727_, 0);
v_indices_729_ = lean_ctor_get(v_t_727_, 1);
v_isSharedCheck_740_ = !lean_is_exclusive(v_t_727_);
if (v_isSharedCheck_740_ == 0)
{
v___x_731_ = v_t_727_;
v_isShared_732_ = v_isSharedCheck_740_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_indices_729_);
lean_inc(v_items_728_);
lean_dec(v_t_727_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_740_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
lean_inc(v_k_725_);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v_k_725_);
lean_ctor_set(v___x_733_, 1, v_v_726_);
lean_inc_ref(v_items_728_);
v___x_734_ = lean_array_push(v_items_728_, v___x_733_);
v___x_735_ = lean_array_get_size(v_items_728_);
lean_dec_ref(v_items_728_);
v___x_736_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Toml_RBDict_ofArray_spec__0___redArg(v_cmp_724_, v_k_725_, v___x_735_, v_indices_729_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 1, v___x_736_);
lean_ctor_set(v___x_731_, 0, v___x_734_);
v___x_738_ = v___x_731_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_push(lean_object* v_00_u03b1_741_, lean_object* v_00_u03b2_742_, lean_object* v_cmp_743_, lean_object* v_k_744_, lean_object* v_v_745_, lean_object* v_t_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l_Lake_Toml_RBDict_push___redArg(v_cmp_743_, v_k_744_, v_v_745_, v_t_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___redArg(lean_object* v_cmp_748_, lean_object* v_k_749_, lean_object* v_f_750_, lean_object* v_t_751_){
_start:
{
lean_object* v___x_752_; 
lean_inc_ref(v_t_751_);
lean_inc(v_k_749_);
lean_inc_ref(v_cmp_748_);
v___x_752_ = l_Lake_Toml_RBDict_findIdx_x3f___redArg(v_cmp_748_, v_k_749_, v_t_751_);
if (lean_obj_tag(v___x_752_) == 1)
{
lean_object* v_val_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_788_; 
lean_dec(v_k_749_);
lean_dec_ref(v_cmp_748_);
v_val_753_ = lean_ctor_get(v___x_752_, 0);
v_isSharedCheck_788_ = !lean_is_exclusive(v___x_752_);
if (v_isSharedCheck_788_ == 0)
{
v___x_755_ = v___x_752_;
v_isShared_756_ = v_isSharedCheck_788_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_val_753_);
lean_dec(v___x_752_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_788_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v_items_757_; lean_object* v_indices_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_787_; 
v_items_757_ = lean_ctor_get(v_t_751_, 0);
v_indices_758_ = lean_ctor_get(v_t_751_, 1);
v_isSharedCheck_787_ = !lean_is_exclusive(v_t_751_);
if (v_isSharedCheck_787_ == 0)
{
v___x_760_ = v_t_751_;
v_isShared_761_ = v_isSharedCheck_787_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_indices_758_);
lean_inc(v_items_757_);
lean_dec(v_t_751_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_787_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_762_ = lean_array_get_size(v_items_757_);
v___x_763_ = lean_nat_dec_lt(v_val_753_, v___x_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_765_; 
lean_del_object(v___x_755_);
lean_dec(v_val_753_);
lean_dec(v_f_750_);
if (v_isShared_761_ == 0)
{
v___x_765_ = v___x_760_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_items_757_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_indices_758_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
else
{
lean_object* v_v_767_; lean_object* v_fst_768_; lean_object* v_snd_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_786_; 
v_v_767_ = lean_array_fget(v_items_757_, v_val_753_);
v_fst_768_ = lean_ctor_get(v_v_767_, 0);
v_snd_769_ = lean_ctor_get(v_v_767_, 1);
v_isSharedCheck_786_ = !lean_is_exclusive(v_v_767_);
if (v_isSharedCheck_786_ == 0)
{
v___x_771_ = v_v_767_;
v_isShared_772_ = v_isSharedCheck_786_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_snd_769_);
lean_inc(v_fst_768_);
lean_dec(v_v_767_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_786_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; lean_object* v_xs_x27_774_; lean_object* v___x_776_; 
v___x_773_ = lean_box(0);
v_xs_x27_774_ = lean_array_fset(v_items_757_, v_val_753_, v___x_773_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 0, v_snd_769_);
v___x_776_ = v___x_755_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_snd_769_);
v___x_776_ = v_reuseFailAlloc_785_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_777_ = lean_apply_1(v_f_750_, v___x_776_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 1, v___x_777_);
v___x_779_ = v___x_771_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_fst_768_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v___x_777_);
v___x_779_ = v_reuseFailAlloc_784_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
lean_object* v___x_780_; lean_object* v___x_782_; 
v___x_780_ = lean_array_fset(v_xs_x27_774_, v_val_753_, v___x_779_);
lean_dec(v_val_753_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_780_);
v___x_782_ = v___x_760_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_indices_758_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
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
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
lean_dec(v___x_752_);
v___x_789_ = lean_box(0);
v___x_790_ = lean_apply_1(v_f_750_, v___x_789_);
v___x_791_ = l_Lake_Toml_RBDict_push___redArg(v_cmp_748_, v_k_749_, v___x_790_, v_t_751_);
return v___x_791_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter(lean_object* v_00_u03b1_792_, lean_object* v_00_u03b2_793_, lean_object* v_cmp_794_, lean_object* v_k_795_, lean_object* v_f_796_, lean_object* v_t_797_){
_start:
{
lean_object* v___x_798_; 
v___x_798_ = l_Lake_Toml_RBDict_alter___redArg(v_cmp_794_, v_k_795_, v_f_796_, v_t_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_insert___redArg(lean_object* v_cmp_799_, lean_object* v_k_800_, lean_object* v_v_801_, lean_object* v_t_802_){
_start:
{
lean_object* v___x_803_; 
lean_inc_ref(v_t_802_);
lean_inc(v_k_800_);
lean_inc_ref(v_cmp_799_);
v___x_803_ = l_Lake_Toml_RBDict_findIdx_x3f___redArg(v_cmp_799_, v_k_800_, v_t_802_);
if (lean_obj_tag(v___x_803_) == 1)
{
lean_object* v_val_804_; lean_object* v_items_805_; lean_object* v_indices_806_; lean_object* v___x_807_; uint8_t v___x_808_; 
v_val_804_ = lean_ctor_get(v___x_803_, 0);
lean_inc(v_val_804_);
lean_dec_ref_known(v___x_803_, 1);
v_items_805_ = lean_ctor_get(v_t_802_, 0);
v_indices_806_ = lean_ctor_get(v_t_802_, 1);
v___x_807_ = lean_array_get_size(v_items_805_);
v___x_808_ = lean_nat_dec_lt(v_val_804_, v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; 
lean_dec(v_val_804_);
v___x_809_ = l_Lake_Toml_RBDict_push___redArg(v_cmp_799_, v_k_800_, v_v_801_, v_t_802_);
return v___x_809_;
}
else
{
lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_818_; 
lean_inc(v_indices_806_);
lean_inc_ref(v_items_805_);
lean_dec_ref(v_cmp_799_);
v_isSharedCheck_818_ = !lean_is_exclusive(v_t_802_);
if (v_isSharedCheck_818_ == 0)
{
lean_object* v_unused_819_; lean_object* v_unused_820_; 
v_unused_819_ = lean_ctor_get(v_t_802_, 1);
lean_dec(v_unused_819_);
v_unused_820_ = lean_ctor_get(v_t_802_, 0);
lean_dec(v_unused_820_);
v___x_811_ = v_t_802_;
v_isShared_812_ = v_isSharedCheck_818_;
goto v_resetjp_810_;
}
else
{
lean_dec(v_t_802_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_818_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_816_; 
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v_k_800_);
lean_ctor_set(v___x_813_, 1, v_v_801_);
v___x_814_ = lean_array_fset(v_items_805_, v_val_804_, v___x_813_);
lean_dec(v_val_804_);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v___x_814_);
v___x_816_ = v___x_811_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_814_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_indices_806_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
else
{
lean_object* v___x_821_; 
lean_dec(v___x_803_);
v___x_821_ = l_Lake_Toml_RBDict_push___redArg(v_cmp_799_, v_k_800_, v_v_801_, v_t_802_);
return v___x_821_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_insert(lean_object* v_00_u03b1_822_, lean_object* v_00_u03b2_823_, lean_object* v_cmp_824_, lean_object* v_k_825_, lean_object* v_v_826_, lean_object* v_t_827_){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = l_Lake_Toml_RBDict_insert___redArg(v_cmp_824_, v_k_825_, v_v_826_, v_t_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg(lean_object* v_cmp_829_, lean_object* v_as_830_, size_t v_i_831_, size_t v_stop_832_, lean_object* v_b_833_){
_start:
{
uint8_t v___x_834_; 
v___x_834_ = lean_usize_dec_eq(v_i_831_, v_stop_832_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v_fst_836_; lean_object* v_snd_837_; lean_object* v___x_838_; size_t v___x_839_; size_t v___x_840_; 
v___x_835_ = lean_array_uget_borrowed(v_as_830_, v_i_831_);
v_fst_836_ = lean_ctor_get(v___x_835_, 0);
v_snd_837_ = lean_ctor_get(v___x_835_, 1);
lean_inc(v_snd_837_);
lean_inc(v_fst_836_);
lean_inc_ref(v_cmp_829_);
v___x_838_ = l_Lake_Toml_RBDict_insert___redArg(v_cmp_829_, v_fst_836_, v_snd_837_, v_b_833_);
v___x_839_ = ((size_t)1ULL);
v___x_840_ = lean_usize_add(v_i_831_, v___x_839_);
v_i_831_ = v___x_840_;
v_b_833_ = v___x_838_;
goto _start;
}
else
{
lean_dec_ref(v_cmp_829_);
return v_b_833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg___boxed(lean_object* v_cmp_842_, lean_object* v_as_843_, lean_object* v_i_844_, lean_object* v_stop_845_, lean_object* v_b_846_){
_start:
{
size_t v_i_boxed_847_; size_t v_stop_boxed_848_; lean_object* v_res_849_; 
v_i_boxed_847_ = lean_unbox_usize(v_i_844_);
lean_dec(v_i_844_);
v_stop_boxed_848_ = lean_unbox_usize(v_stop_845_);
lean_dec(v_stop_845_);
v_res_849_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg(v_cmp_842_, v_as_843_, v_i_boxed_847_, v_stop_boxed_848_, v_b_846_);
lean_dec_ref(v_as_843_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray___redArg(lean_object* v_cmp_850_, lean_object* v_self_851_, lean_object* v_other_852_){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_853_ = lean_unsigned_to_nat(0u);
v___x_854_ = lean_array_get_size(v_other_852_);
v___x_855_ = lean_nat_dec_lt(v___x_853_, v___x_854_);
if (v___x_855_ == 0)
{
lean_dec_ref(v_cmp_850_);
return v_self_851_;
}
else
{
size_t v___x_856_; size_t v___x_857_; lean_object* v___x_858_; 
v___x_856_ = ((size_t)0ULL);
v___x_857_ = lean_usize_of_nat(v___x_854_);
v___x_858_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg(v_cmp_850_, v_other_852_, v___x_856_, v___x_857_, v_self_851_);
return v___x_858_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray___redArg___boxed(lean_object* v_cmp_859_, lean_object* v_self_860_, lean_object* v_other_861_){
_start:
{
lean_object* v_res_862_; 
v_res_862_ = l_Lake_Toml_RBDict_appendArray___redArg(v_cmp_859_, v_self_860_, v_other_861_);
lean_dec_ref(v_other_861_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray(lean_object* v_00_u03b1_863_, lean_object* v_00_u03b2_864_, lean_object* v_cmp_865_, lean_object* v_self_866_, lean_object* v_other_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_Lake_Toml_RBDict_appendArray___redArg(v_cmp_865_, v_self_866_, v_other_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_appendArray___boxed(lean_object* v_00_u03b1_869_, lean_object* v_00_u03b2_870_, lean_object* v_cmp_871_, lean_object* v_self_872_, lean_object* v_other_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Lake_Toml_RBDict_appendArray(v_00_u03b1_869_, v_00_u03b2_870_, v_cmp_871_, v_self_872_, v_other_873_);
lean_dec_ref(v_other_873_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0(lean_object* v_00_u03b1_875_, lean_object* v_00_u03b2_876_, lean_object* v_cmp_877_, lean_object* v_as_878_, size_t v_i_879_, size_t v_stop_880_, lean_object* v_b_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___redArg(v_cmp_877_, v_as_878_, v_i_879_, v_stop_880_, v_b_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0___boxed(lean_object* v_00_u03b1_883_, lean_object* v_00_u03b2_884_, lean_object* v_cmp_885_, lean_object* v_as_886_, lean_object* v_i_887_, lean_object* v_stop_888_, lean_object* v_b_889_){
_start:
{
size_t v_i_boxed_890_; size_t v_stop_boxed_891_; lean_object* v_res_892_; 
v_i_boxed_890_ = lean_unbox_usize(v_i_887_);
lean_dec(v_i_887_);
v_stop_boxed_891_ = lean_unbox_usize(v_stop_888_);
lean_dec(v_stop_888_);
v_res_892_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_RBDict_appendArray_spec__0(v_00_u03b1_883_, v_00_u03b2_884_, v_cmp_885_, v_as_886_, v_i_boxed_890_, v_stop_boxed_891_, v_b_889_);
lean_dec_ref(v_as_886_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instHAppendArrayProd___redArg(lean_object* v_cmp_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_appendArray___boxed), 5, 3);
lean_closure_set(v___x_894_, 0, lean_box(0));
lean_closure_set(v___x_894_, 1, lean_box(0));
lean_closure_set(v___x_894_, 2, v_cmp_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instHAppendArrayProd(lean_object* v_00_u03b1_895_, lean_object* v_00_u03b2_896_, lean_object* v_cmp_897_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_appendArray___boxed), 5, 3);
lean_closure_set(v___x_898_, 0, lean_box(0));
lean_closure_set(v___x_898_, 1, lean_box(0));
lean_closure_set(v___x_898_, 2, v_cmp_897_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append___redArg(lean_object* v_cmp_899_, lean_object* v_self_900_, lean_object* v_other_901_){
_start:
{
lean_object* v_items_902_; lean_object* v___x_903_; 
v_items_902_ = lean_ctor_get(v_other_901_, 0);
v___x_903_ = l_Lake_Toml_RBDict_appendArray___redArg(v_cmp_899_, v_self_900_, v_items_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append___redArg___boxed(lean_object* v_cmp_904_, lean_object* v_self_905_, lean_object* v_other_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Lake_Toml_RBDict_append___redArg(v_cmp_904_, v_self_905_, v_other_906_);
lean_dec_ref(v_other_906_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append(lean_object* v_00_u03b1_908_, lean_object* v_00_u03b2_909_, lean_object* v_cmp_910_, lean_object* v_self_911_, lean_object* v_other_912_){
_start:
{
lean_object* v_items_913_; lean_object* v___x_914_; 
v_items_913_ = lean_ctor_get(v_other_912_, 0);
v___x_914_ = l_Lake_Toml_RBDict_appendArray___redArg(v_cmp_910_, v_self_911_, v_items_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_append___boxed(lean_object* v_00_u03b1_915_, lean_object* v_00_u03b2_916_, lean_object* v_cmp_917_, lean_object* v_self_918_, lean_object* v_other_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lake_Toml_RBDict_append(v_00_u03b1_915_, v_00_u03b2_916_, v_cmp_917_, v_self_918_, v_other_919_);
lean_dec_ref(v_other_919_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instAppend___redArg(lean_object* v_cmp_921_){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_append___boxed), 5, 3);
lean_closure_set(v___x_922_, 0, lean_box(0));
lean_closure_set(v___x_922_, 1, lean_box(0));
lean_closure_set(v___x_922_, 2, v_cmp_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_instAppend(lean_object* v_00_u03b1_923_, lean_object* v_00_u03b2_924_, lean_object* v_cmp_925_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_append___boxed), 5, 3);
lean_closure_set(v___x_926_, 0, lean_box(0));
lean_closure_set(v___x_926_, 1, lean_box(0));
lean_closure_set(v___x_926_, 2, v_cmp_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map___redArg___lam__0(lean_object* v_f_927_, lean_object* v_x_928_){
_start:
{
lean_object* v_fst_929_; lean_object* v_snd_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_938_; 
v_fst_929_ = lean_ctor_get(v_x_928_, 0);
v_snd_930_ = lean_ctor_get(v_x_928_, 1);
v_isSharedCheck_938_ = !lean_is_exclusive(v_x_928_);
if (v_isSharedCheck_938_ == 0)
{
v___x_932_ = v_x_928_;
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_snd_930_);
lean_inc(v_fst_929_);
lean_dec(v_x_928_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_934_; lean_object* v___x_936_; 
lean_inc(v_fst_929_);
v___x_934_ = lean_apply_2(v_f_927_, v_fst_929_, v_snd_930_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v___x_934_);
v___x_936_ = v___x_932_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_fst_929_);
lean_ctor_set(v_reuseFailAlloc_937_, 1, v___x_934_);
v___x_936_ = v_reuseFailAlloc_937_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
return v___x_936_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map___redArg(lean_object* v_f_958_, lean_object* v_t_959_){
_start:
{
lean_object* v_items_960_; lean_object* v_indices_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_973_; 
v_items_960_ = lean_ctor_get(v_t_959_, 0);
v_indices_961_ = lean_ctor_get(v_t_959_, 1);
v_isSharedCheck_973_ = !lean_is_exclusive(v_t_959_);
if (v_isSharedCheck_973_ == 0)
{
v___x_963_ = v_t_959_;
v_isShared_964_ = v_isSharedCheck_973_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_indices_961_);
lean_inc(v_items_960_);
lean_dec(v_t_959_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_973_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___f_965_; lean_object* v___x_966_; size_t v_sz_967_; size_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_971_; 
v___f_965_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_965_, 0, v_f_958_);
v___x_966_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v_sz_967_ = lean_array_size(v_items_960_);
v___x_968_ = ((size_t)0ULL);
v___x_969_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_966_, v___f_965_, v_sz_967_, v___x_968_, v_items_960_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 0, v___x_969_);
v___x_971_ = v___x_963_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v_indices_961_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map(lean_object* v_00_u03b1_974_, lean_object* v_00_u03b2_975_, lean_object* v_00_u03b3_976_, lean_object* v_cmp_977_, lean_object* v_f_978_, lean_object* v_t_979_){
_start:
{
lean_object* v_items_980_; lean_object* v_indices_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_993_; 
v_items_980_ = lean_ctor_get(v_t_979_, 0);
v_indices_981_ = lean_ctor_get(v_t_979_, 1);
v_isSharedCheck_993_ = !lean_is_exclusive(v_t_979_);
if (v_isSharedCheck_993_ == 0)
{
v___x_983_ = v_t_979_;
v_isShared_984_ = v_isSharedCheck_993_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_indices_981_);
lean_inc(v_items_980_);
lean_dec(v_t_979_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_993_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___f_985_; lean_object* v___x_986_; size_t v_sz_987_; size_t v___x_988_; lean_object* v___x_989_; lean_object* v___x_991_; 
v___f_985_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_985_, 0, v_f_978_);
v___x_986_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v_sz_987_ = lean_array_size(v_items_980_);
v___x_988_ = ((size_t)0ULL);
v___x_989_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_986_, v___f_985_, v_sz_987_, v___x_988_, v_items_980_);
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 0, v___x_989_);
v___x_991_ = v___x_983_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_989_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_indices_981_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
return v___x_991_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_map___boxed(lean_object* v_00_u03b1_994_, lean_object* v_00_u03b2_995_, lean_object* v_00_u03b3_996_, lean_object* v_cmp_997_, lean_object* v_f_998_, lean_object* v_t_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_Lake_Toml_RBDict_map(v_00_u03b1_994_, v_00_u03b2_995_, v_00_u03b3_996_, v_cmp_997_, v_f_998_, v_t_999_);
lean_dec_ref(v_cmp_997_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filter___redArg___lam__0(lean_object* v_p_1001_, lean_object* v_cmp_1002_, lean_object* v_x1_1003_, lean_object* v_x2_1004_){
_start:
{
lean_object* v_fst_1005_; lean_object* v_snd_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; 
v_fst_1005_ = lean_ctor_get(v_x2_1004_, 0);
lean_inc_n(v_fst_1005_, 2);
v_snd_1006_ = lean_ctor_get(v_x2_1004_, 1);
lean_inc_n(v_snd_1006_, 2);
lean_dec_ref(v_x2_1004_);
v___x_1007_ = lean_apply_2(v_p_1001_, v_fst_1005_, v_snd_1006_);
v___x_1008_ = lean_unbox(v___x_1007_);
if (v___x_1008_ == 0)
{
lean_dec(v_snd_1006_);
lean_dec(v_fst_1005_);
lean_dec_ref(v_cmp_1002_);
return v_x1_1003_;
}
else
{
lean_object* v___x_1009_; 
v___x_1009_ = l_Lake_Toml_RBDict_push___redArg(v_cmp_1002_, v_fst_1005_, v_snd_1006_, v_x1_1003_);
return v___x_1009_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filter___redArg(lean_object* v_cmp_1010_, lean_object* v_p_1011_, lean_object* v_t_1012_){
_start:
{
lean_object* v_items_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v_items_1013_ = lean_ctor_get(v_t_1012_, 0);
lean_inc_ref(v_items_1013_);
lean_dec_ref(v_t_1012_);
v___x_1014_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
v___x_1015_ = lean_unsigned_to_nat(0u);
v___x_1016_ = lean_array_get_size(v_items_1013_);
v___x_1017_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v___x_1018_ = lean_nat_dec_lt(v___x_1015_, v___x_1016_);
if (v___x_1018_ == 0)
{
lean_dec_ref(v_items_1013_);
lean_dec_ref(v_p_1011_);
lean_dec_ref(v_cmp_1010_);
return v___x_1014_;
}
else
{
lean_object* v___f_1019_; size_t v___x_1020_; size_t v___x_1021_; lean_object* v___x_1022_; 
v___f_1019_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_filter___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1019_, 0, v_p_1011_);
lean_closure_set(v___f_1019_, 1, v_cmp_1010_);
v___x_1020_ = ((size_t)0ULL);
v___x_1021_ = lean_usize_of_nat(v___x_1016_);
v___x_1022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1017_, v___f_1019_, v_items_1013_, v___x_1020_, v___x_1021_, v___x_1014_);
return v___x_1022_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filter(lean_object* v_00_u03b1_1023_, lean_object* v_00_u03b2_1024_, lean_object* v_cmp_1025_, lean_object* v_p_1026_, lean_object* v_t_1027_){
_start:
{
lean_object* v_items_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v_items_1028_ = lean_ctor_get(v_t_1027_, 0);
lean_inc_ref(v_items_1028_);
lean_dec_ref(v_t_1027_);
v___x_1029_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
v___x_1030_ = lean_unsigned_to_nat(0u);
v___x_1031_ = lean_array_get_size(v_items_1028_);
v___x_1032_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v___x_1033_ = lean_nat_dec_lt(v___x_1030_, v___x_1031_);
if (v___x_1033_ == 0)
{
lean_dec_ref(v_items_1028_);
lean_dec_ref(v_p_1026_);
lean_dec_ref(v_cmp_1025_);
return v___x_1029_;
}
else
{
lean_object* v___f_1034_; size_t v___x_1035_; size_t v___x_1036_; lean_object* v___x_1037_; 
v___f_1034_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_filter___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1034_, 0, v_p_1026_);
lean_closure_set(v___f_1034_, 1, v_cmp_1025_);
v___x_1035_ = ((size_t)0ULL);
v___x_1036_ = lean_usize_of_nat(v___x_1031_);
v___x_1037_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1032_, v___f_1034_, v_items_1028_, v___x_1035_, v___x_1036_, v___x_1029_);
return v___x_1037_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filterMap___redArg___lam__0(lean_object* v_f_1038_, lean_object* v_cmp_1039_, lean_object* v_x1_1040_, lean_object* v_x2_1041_){
_start:
{
lean_object* v_fst_1042_; lean_object* v_snd_1043_; lean_object* v___x_1044_; 
v_fst_1042_ = lean_ctor_get(v_x2_1041_, 0);
lean_inc_n(v_fst_1042_, 2);
v_snd_1043_ = lean_ctor_get(v_x2_1041_, 1);
lean_inc(v_snd_1043_);
lean_dec_ref(v_x2_1041_);
v___x_1044_ = lean_apply_2(v_f_1038_, v_fst_1042_, v_snd_1043_);
if (lean_obj_tag(v___x_1044_) == 1)
{
lean_object* v_val_1045_; lean_object* v___x_1046_; 
v_val_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_val_1045_);
lean_dec_ref_known(v___x_1044_, 1);
v___x_1046_ = l_Lake_Toml_RBDict_push___redArg(v_cmp_1039_, v_fst_1042_, v_val_1045_, v_x1_1040_);
return v___x_1046_;
}
else
{
lean_dec(v___x_1044_);
lean_dec(v_fst_1042_);
lean_dec_ref(v_cmp_1039_);
return v_x1_1040_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filterMap___redArg(lean_object* v_cmp_1047_, lean_object* v_f_1048_, lean_object* v_t_1049_){
_start:
{
lean_object* v_items_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; 
v_items_1050_ = lean_ctor_get(v_t_1049_, 0);
lean_inc_ref(v_items_1050_);
lean_dec_ref(v_t_1049_);
v___x_1051_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
v___x_1052_ = lean_unsigned_to_nat(0u);
v___x_1053_ = lean_array_get_size(v_items_1050_);
v___x_1054_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v___x_1055_ = lean_nat_dec_lt(v___x_1052_, v___x_1053_);
if (v___x_1055_ == 0)
{
lean_dec_ref(v_items_1050_);
lean_dec_ref(v_f_1048_);
lean_dec_ref(v_cmp_1047_);
return v___x_1051_;
}
else
{
lean_object* v___f_1056_; size_t v___x_1057_; size_t v___x_1058_; lean_object* v___x_1059_; 
v___f_1056_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_filterMap___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1056_, 0, v_f_1048_);
lean_closure_set(v___f_1056_, 1, v_cmp_1047_);
v___x_1057_ = ((size_t)0ULL);
v___x_1058_ = lean_usize_of_nat(v___x_1053_);
v___x_1059_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1054_, v___f_1056_, v_items_1050_, v___x_1057_, v___x_1058_, v___x_1051_);
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_filterMap(lean_object* v_00_u03b1_1060_, lean_object* v_00_u03b2_1061_, lean_object* v_00_u03b3_1062_, lean_object* v_cmp_1063_, lean_object* v_f_1064_, lean_object* v_t_1065_){
_start:
{
lean_object* v_items_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; uint8_t v___x_1071_; 
v_items_1066_ = lean_ctor_get(v_t_1065_, 0);
lean_inc_ref(v_items_1066_);
lean_dec_ref(v_t_1065_);
v___x_1067_ = lean_obj_once(&l_Lake_Toml_RBDict_empty___closed__0, &l_Lake_Toml_RBDict_empty___closed__0_once, _init_l_Lake_Toml_RBDict_empty___closed__0);
v___x_1068_ = lean_unsigned_to_nat(0u);
v___x_1069_ = lean_array_get_size(v_items_1066_);
v___x_1070_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v___x_1071_ = lean_nat_dec_lt(v___x_1068_, v___x_1069_);
if (v___x_1071_ == 0)
{
lean_dec_ref(v_items_1066_);
lean_dec_ref(v_f_1064_);
lean_dec_ref(v_cmp_1063_);
return v___x_1067_;
}
else
{
lean_object* v___f_1072_; size_t v___x_1073_; size_t v___x_1074_; lean_object* v___x_1075_; 
v___f_1072_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_filterMap___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1072_, 0, v_f_1064_);
lean_closure_set(v___f_1072_, 1, v_cmp_1063_);
v___x_1073_ = ((size_t)0ULL);
v___x_1074_ = lean_usize_of_nat(v___x_1069_);
v___x_1075_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1070_, v___f_1072_, v_items_1066_, v___x_1073_, v___x_1074_, v___x_1067_);
return v___x_1075_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM___redArg___lam__0(lean_object* v_f_1076_, lean_object* v_s_1077_, lean_object* v_x_1078_){
_start:
{
lean_object* v_fst_1079_; lean_object* v_snd_1080_; lean_object* v___x_1081_; 
v_fst_1079_ = lean_ctor_get(v_x_1078_, 0);
lean_inc(v_fst_1079_);
v_snd_1080_ = lean_ctor_get(v_x_1078_, 1);
lean_inc(v_snd_1080_);
lean_dec_ref(v_x_1078_);
v___x_1081_ = lean_apply_3(v_f_1076_, v_s_1077_, v_fst_1079_, v_snd_1080_);
return v___x_1081_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM___redArg(lean_object* v_inst_1082_, lean_object* v_f_1083_, lean_object* v_init_1084_, lean_object* v_t_1085_){
_start:
{
lean_object* v_toApplicative_1086_; lean_object* v_items_1087_; lean_object* v_toPure_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
v_toApplicative_1086_ = lean_ctor_get(v_inst_1082_, 0);
v_items_1087_ = lean_ctor_get(v_t_1085_, 0);
lean_inc_ref(v_items_1087_);
lean_dec_ref(v_t_1085_);
v_toPure_1088_ = lean_ctor_get(v_toApplicative_1086_, 1);
v___x_1089_ = lean_unsigned_to_nat(0u);
v___x_1090_ = lean_array_get_size(v_items_1087_);
v___x_1091_ = lean_nat_dec_lt(v___x_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; 
lean_inc(v_toPure_1088_);
lean_dec_ref(v_items_1087_);
lean_dec(v_f_1083_);
lean_dec_ref(v_inst_1082_);
v___x_1092_ = lean_apply_2(v_toPure_1088_, lean_box(0), v_init_1084_);
return v___x_1092_;
}
else
{
lean_object* v___f_1093_; size_t v___x_1094_; size_t v___x_1095_; lean_object* v___x_1096_; 
v___f_1093_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_foldM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1093_, 0, v_f_1083_);
v___x_1094_ = ((size_t)0ULL);
v___x_1095_ = lean_usize_of_nat(v___x_1090_);
v___x_1096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1082_, v___f_1093_, v_items_1087_, v___x_1094_, v___x_1095_, v_init_1084_);
return v___x_1096_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM(lean_object* v_m_1097_, lean_object* v_00_u03c3_1098_, lean_object* v_00_u03b1_1099_, lean_object* v_00_u03b2_1100_, lean_object* v_cmp_1101_, lean_object* v_inst_1102_, lean_object* v_f_1103_, lean_object* v_init_1104_, lean_object* v_t_1105_){
_start:
{
lean_object* v_toApplicative_1106_; lean_object* v_items_1107_; lean_object* v_toPure_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v_toApplicative_1106_ = lean_ctor_get(v_inst_1102_, 0);
v_items_1107_ = lean_ctor_get(v_t_1105_, 0);
lean_inc_ref(v_items_1107_);
lean_dec_ref(v_t_1105_);
v_toPure_1108_ = lean_ctor_get(v_toApplicative_1106_, 1);
v___x_1109_ = lean_unsigned_to_nat(0u);
v___x_1110_ = lean_array_get_size(v_items_1107_);
v___x_1111_ = lean_nat_dec_lt(v___x_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; 
lean_inc(v_toPure_1108_);
lean_dec_ref(v_items_1107_);
lean_dec(v_f_1103_);
lean_dec_ref(v_inst_1102_);
v___x_1112_ = lean_apply_2(v_toPure_1108_, lean_box(0), v_init_1104_);
return v___x_1112_;
}
else
{
lean_object* v___f_1113_; size_t v___x_1114_; size_t v___x_1115_; lean_object* v___x_1116_; 
v___f_1113_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_foldM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1113_, 0, v_f_1103_);
v___x_1114_ = ((size_t)0ULL);
v___x_1115_ = lean_usize_of_nat(v___x_1110_);
v___x_1116_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1102_, v___f_1113_, v_items_1107_, v___x_1114_, v___x_1115_, v_init_1104_);
return v___x_1116_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_foldM___boxed(lean_object* v_m_1117_, lean_object* v_00_u03c3_1118_, lean_object* v_00_u03b1_1119_, lean_object* v_00_u03b2_1120_, lean_object* v_cmp_1121_, lean_object* v_inst_1122_, lean_object* v_f_1123_, lean_object* v_init_1124_, lean_object* v_t_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l_Lake_Toml_RBDict_foldM(v_m_1117_, v_00_u03c3_1118_, v_00_u03b1_1119_, v_00_u03b2_1120_, v_cmp_1121_, v_inst_1122_, v_f_1123_, v_init_1124_, v_t_1125_);
lean_dec_ref(v_cmp_1121_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_fold___redArg(lean_object* v_f_1127_, lean_object* v_init_1128_, lean_object* v_t_1129_){
_start:
{
lean_object* v___x_1130_; lean_object* v_items_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; 
v___x_1130_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v_items_1131_ = lean_ctor_get(v_t_1129_, 0);
lean_inc_ref(v_items_1131_);
lean_dec_ref(v_t_1129_);
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = lean_array_get_size(v_items_1131_);
v___x_1134_ = lean_nat_dec_lt(v___x_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_dec_ref(v_items_1131_);
lean_dec(v_f_1127_);
return v_init_1128_;
}
else
{
lean_object* v___f_1135_; size_t v___x_1136_; size_t v___x_1137_; lean_object* v___x_1138_; 
v___f_1135_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_foldM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1135_, 0, v_f_1127_);
v___x_1136_ = ((size_t)0ULL);
v___x_1137_ = lean_usize_of_nat(v___x_1133_);
v___x_1138_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1130_, v___f_1135_, v_items_1131_, v___x_1136_, v___x_1137_, v_init_1128_);
return v___x_1138_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_fold(lean_object* v_00_u03c3_1139_, lean_object* v_00_u03b1_1140_, lean_object* v_00_u03b2_1141_, lean_object* v_cmp_1142_, lean_object* v_f_1143_, lean_object* v_init_1144_, lean_object* v_t_1145_){
_start:
{
lean_object* v___x_1146_; lean_object* v_items_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v___x_1146_ = ((lean_object*)(l_Lake_Toml_RBDict_map___redArg___closed__9));
v_items_1147_ = lean_ctor_get(v_t_1145_, 0);
lean_inc_ref(v_items_1147_);
lean_dec_ref(v_t_1145_);
v___x_1148_ = lean_unsigned_to_nat(0u);
v___x_1149_ = lean_array_get_size(v_items_1147_);
v___x_1150_ = lean_nat_dec_lt(v___x_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
lean_dec_ref(v_items_1147_);
lean_dec(v_f_1143_);
return v_init_1144_;
}
else
{
lean_object* v___f_1151_; size_t v___x_1152_; size_t v___x_1153_; lean_object* v___x_1154_; 
v___f_1151_ = lean_alloc_closure((void*)(l_Lake_Toml_RBDict_foldM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1151_, 0, v_f_1143_);
v___x_1152_ = ((size_t)0ULL);
v___x_1153_ = lean_usize_of_nat(v___x_1149_);
v___x_1154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1146_, v___f_1151_, v_items_1147_, v___x_1152_, v___x_1153_, v_init_1144_);
return v___x_1154_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_fold___boxed(lean_object* v_00_u03c3_1155_, lean_object* v_00_u03b1_1156_, lean_object* v_00_u03b2_1157_, lean_object* v_cmp_1158_, lean_object* v_f_1159_, lean_object* v_init_1160_, lean_object* v_t_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_Lake_Toml_RBDict_fold(v_00_u03c3_1155_, v_00_u03b1_1156_, v_00_u03b2_1157_, v_cmp_1158_, v_f_1159_, v_init_1160_, v_t_1161_);
lean_dec_ref(v_cmp_1158_);
return v_res_1162_;
}
}
lean_object* runtime_initialize_Lean_Data_NameMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Fold(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Toml_Data_Dict(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Fold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Toml_Data_Dict(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_NameMap_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Fold(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Toml_Data_Dict(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Fold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Data_Dict(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Toml_Data_Dict(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Toml_Data_Dict(builtin);
}
#ifdef __cplusplus
}
#endif
