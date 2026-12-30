// Lean compiler output
// Module: Lean.Util.Trace
// Imports: public import Lean.Elab.Exception public import Lean.Log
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_MonadExcept_ofExcept___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_KVMap_instValueNat;
lean_object* l_IO_monoNanosNow___boxed(lean_object*);
lean_object* l_IO_getNumHeartbeats___boxed(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
extern lean_object* l_Lean_instInhabitedMessageData_default;
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_MonadCacheT_instMonadExceptOf___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object*, lean_object*);
lean_object* l_Lean_quoteNameMk(lean_object*);
lean_object* lean_string_intercalate(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_mkNameLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Elab_mkMessageCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_instHashableRaw_hash___boxed(lean_object*);
lean_object* l_instMonadExceptOfEIO___redArg();
lean_object* l_Lean_MessageData_format___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_BaseIO_toIO___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_instValueString;
lean_object* l_Lean_Option_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instToStringFormat___lam__0(lean_object*);
lean_object* l_IO_println___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_instDecidableEqRaw___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instBEqProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instHashableProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonadExceptOf___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonadExceptOf___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedTraceElem_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTraceElem_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTraceElem_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTraceElem;
static lean_once_cell_t l_Lean_instInhabitedTraceState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTraceState_default___closed__0;
static lean_once_cell_t l_Lean_instInhabitedTraceState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTraceState_default___closed__1;
static lean_once_cell_t l_Lean_instInhabitedTraceState_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTraceState_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTraceState_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTraceState;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_inheritedTraceOptions;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__2 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__2_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__3 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__3_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value_aux_1),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value_aux_2),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4_value;
static const lean_array_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__6 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value_aux_1),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value_aux_2),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__8 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__10 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__10_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value_aux_1),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value_aux_2),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11_value;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__12;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "inheritedTraceOptions.get"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__14 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__14_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(25) << 1) | 1))}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__15 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__15_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "inheritedTraceOptions"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__16 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__16_value;
static const lean_string_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "get"};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__17 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__17_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__16_value),LEAN_SCALAR_PTR_LITERAL(111, 221, 127, 62, 213, 113, 62, 253)}};
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__18_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__17_value),LEAN_SCALAR_PTR_LITERAL(249, 53, 178, 254, 160, 90, 192, 243)}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__18 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__18_value;
static const lean_ctor_object l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__15_value),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__19 = (const lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__19_value;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__20;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__21;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__22;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__23;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__24;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__25;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__26;
static lean_once_cell_t l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__27;
LEAN_EXPORT lean_object* l_Lean_MonadTrace_getInheritedTraceOptions___autoParam;
LEAN_EXPORT lean_object* l_Lean_instMonadTraceOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadTraceOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_printTraces___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringFormat___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_printTraces___redArg___closed__0 = (const lean_object*)&l_Lean_printTraces___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printTraces(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resetTraceState___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resetTraceState___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_resetTraceState___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resetTraceState___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resetTraceState___redArg___closed__0 = (const lean_object*)&l_Lean_resetTraceState___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_resetTraceState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resetTraceState(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkTraceOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_checkTraceOption___closed__0 = (const lean_object*)&l_Lean_checkTraceOption___closed__0_value;
static const lean_ctor_object l_Lean_checkTraceOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_checkTraceOption___closed__1 = (const lean_object*)&l_Lean_checkTraceOption___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_checkTraceOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkTraceOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_is_trace_class_enabled(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_isTracingEnabledForExport___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getTraces___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getTraces___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getTraces(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_modifyTraces___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_modifyTraces___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_modifyTraces(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setTraceState___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setTraceState___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setTraceState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setTraceState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addRawTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_addTrace___redArg___lam__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_addTrace___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_trace___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_traceM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_traceM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__0_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__1_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__2_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__3 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__3_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__4 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__4_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__5 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__5_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__6 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__6_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__0_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__1_value)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__7 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__7_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__7_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__2_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__3_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__4_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__5_value)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__8 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__8_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__8_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__6_value)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "profiler"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 235, 105, 39, 190, 159, 27, 75)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "activate nested traces with execution time above `trace.profiler.threshold` and annotate with time"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 9, 140, 140, 215, 146, 186, 147)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 2, 1, 242, 207, 168, 68, 219)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "threshold"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 235, 105, 39, 190, 159, 27, 75)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(184, 9, 42, 114, 12, 38, 11, 42)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 130, .m_capacity = 130, .m_length = 129, .m_data = "threshold in milliseconds (or heartbeats if `trace.profiler.useHeartbeats` is true), traces below threshold will not be activated"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 9, 140, 140, 215, 146, 186, 147)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 2, 1, 242, 207, 168, 68, 219)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(145, 45, 177, 27, 189, 220, 1, 137)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_threshold;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "useHeartbeats"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 235, 105, 39, 190, 159, 27, 75)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(224, 182, 122, 179, 202, 46, 182, 49)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "if true, measure and report heartbeats instead of seconds"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 9, 140, 140, 215, 146, 186, 147)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 2, 1, 242, 207, 168, 68, 219)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(89, 248, 181, 172, 128, 194, 123, 56)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_useHeartbeats;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "output"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 235, 105, 39, 190, 159, 27, 75)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(19, 45, 221, 139, 23, 193, 130, 68)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "output `trace.profiler` data in Firefox Profiler-compatible format to given file path"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_addTrace___redArg___lam__0___closed__0_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 9, 140, 140, 215, 146, 186, 147)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 2, 1, 242, 207, 168, 68, 219)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(58, 195, 204, 148, 25, 40, 60, 227)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_output;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "serve"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 235, 105, 39, 190, 159, 27, 75)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(178, 232, 14, 81, 31, 251, 216, 133)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 126, .m_capacity = 126, .m_length = 125, .m_data = "serve the `trace.profiler` data over HTTP and open it in `https://profiler.firefox.com`; blocks until interrupted with Ctrl+C"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 9, 140, 140, 215, 146, 186, 147)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 2, 1, 242, 207, 168, 68, 219)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(43, 90, 16, 252, 133, 113, 145, 70)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_serve;
LEAN_EXPORT uint8_t l_Lean_trace_profiler_isExporting(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_isExporting___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "pp"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 235, 105, 39, 190, 159, 27, 75)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(19, 45, 221, 139, 23, 193, 130, 68)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(193, 225, 100, 102, 84, 233, 134, 170)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 232, .m_capacity = 232, .m_length = 231, .m_data = "if false, limit text in exported trace nodes to trace class name and `TraceData.tag`, if any\n\nThis is useful when we are interested in the time taken by specific subsystems instead of specific invocations, which is the common case."};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_checkTraceOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 9, 140, 140, 215, 146, 186, 147)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 2, 1, 242, 207, 168, 68, 219)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(58, 195, 204, 148, 25, 40, 60, 227)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(228, 86, 200, 244, 100, 192, 149, 216)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_output_pp;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_monoNanosNow___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_getNumHeartbeats___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT double l_Lean_trace_profiler_threshold_unitAdjusted(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_threshold_unitAdjusted___boxed(lean_object*);
static lean_once_cell_t l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg();
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_bombEmoji___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 2, .m_data = "💥️"};
static const lean_object* l_Lean_bombEmoji___closed__0 = (const lean_object*)&l_Lean_bombEmoji___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_bombEmoji = (const lean_object*)&l_Lean_bombEmoji___closed__0_value;
static const lean_string_object l_Lean_checkEmoji___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 2, .m_data = "✅️"};
static const lean_object* l_Lean_checkEmoji___closed__0 = (const lean_object*)&l_Lean_checkEmoji___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_checkEmoji = (const lean_object*)&l_Lean_checkEmoji___closed__0_value;
static const lean_string_object l_Lean_crossEmoji___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 2, .m_data = "❌️"};
static const lean_object* l_Lean_crossEmoji___closed__0 = (const lean_object*)&l_Lean_crossEmoji___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_crossEmoji = (const lean_object*)&l_Lean_crossEmoji___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultBool___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instExceptToTraceResultBool___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instExceptToTraceResultBool___redArg___closed__0 = (const lean_object*)&l_Lean_instExceptToTraceResultBool___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg();
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool(lean_object*);
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultOption___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instExceptToTraceResultOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instExceptToTraceResultOption___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instExceptToTraceResultOption___redArg___closed__0 = (const lean_object*)&l_Lean_instExceptToTraceResultOption___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg();
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultExpr___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instExceptToTraceResultExpr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instExceptToTraceResultExpr___redArg___closed__0 = (const lean_object*)&l_Lean_instExceptToTraceResultExpr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg();
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr(lean_object*);
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResult___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instExceptToTraceResult___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instExceptToTraceResult___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instExceptToTraceResult___redArg___closed__0 = (const lean_object*)&l_Lean_instExceptToTraceResult___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg();
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, double, double, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, double, double, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13___boxed(lean_object**);
static const lean_closure_object l_Lean_withTraceNode_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withTraceNode_x27___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_withTraceNode_x27___redArg___closed__0 = (const lean_object*)&l_Lean_withTraceNode_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerTraceClass___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_registerTraceClass___auto__1___closed__0 = (const lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value;
static const lean_string_object l_Lean_registerTraceClass___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_registerTraceClass___auto__1___closed__1 = (const lean_object*)&l_Lean_registerTraceClass___auto__1___closed__1_value;
static const lean_ctor_object l_Lean_registerTraceClass___auto__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_registerTraceClass___auto__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__2_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_registerTraceClass___auto__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__2_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_registerTraceClass___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__2_value_aux_2),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_registerTraceClass___auto__1___closed__2 = (const lean_object*)&l_Lean_registerTraceClass___auto__1___closed__2_value;
static const lean_string_object l_Lean_registerTraceClass___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_registerTraceClass___auto__1___closed__3 = (const lean_object*)&l_Lean_registerTraceClass___auto__1___closed__3_value;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__4;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__5;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__6;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__7;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__8;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__9;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__10;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__11;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__12;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__13;
static lean_once_cell_t l_Lean_registerTraceClass___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTraceClass___auto__1___closed__14;
LEAN_EXPORT lean_object* l_Lean_registerTraceClass___auto__1;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_registerTraceClass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_registerTraceClass___closed__0 = (const lean_object*)&l_Lean_registerTraceClass___closed__0_value;
static const lean_string_object l_Lean_registerTraceClass___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "enable/disable tracing for the given module and submodules"};
static const lean_object* l_Lean_registerTraceClass___closed__1 = (const lean_object*)&l_Lean_registerTraceClass___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTraceClass___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "doIf"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__0_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "if"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__1_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doIfProp"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__2 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__2_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__3 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__3_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__6 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__6_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__6_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nestedAction"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__9 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__9_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "←"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__10 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__10_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__11 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__11_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__12 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__12_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.isTracingEnabledFor"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__13 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__13_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "isTracingEnabledFor"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__15 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__15_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "then"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__17 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__17_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.addTrace"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__18 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__18_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "addTrace"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__20 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__20_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doNested"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__21 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__21_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__21_value),LEAN_SCALAR_PTR_LITERAL(220, 154, 41, 109, 103, 76, 110, 63)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__23 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__23_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doSeqIndent"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__24 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__24_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__24_value),LEAN_SCALAR_PTR_LITERAL(93, 115, 138, 230, 225, 195, 43, 46)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doSeqItem"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__26 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__26_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__26_value),LEAN_SCALAR_PTR_LITERAL(10, 94, 50, 120, 46, 251, 13, 13)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doLet"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__28 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__28_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__28_value),LEAN_SCALAR_PTR_LITERAL(60, 171, 222, 145, 87, 124, 9, 205)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__30 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__30_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__32 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__32_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__32_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__34 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__34_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__34_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__36 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__36_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__36_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__38 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__38_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__38_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cls"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40_value),LEAN_SCALAR_PTR_LITERAL(28, 113, 141, 155, 240, 79, 69, 244)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__42 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__42_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__43 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__43_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "quotedName"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__44 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__44_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__44_value),LEAN_SCALAR_PTR_LITERAL(217, 120, 158, 75, 195, 162, 2, 130)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__46 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__46_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__47 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__47_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "interpolatedStrKind"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__48 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__48_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__48_value),LEAN_SCALAR_PTR_LITERAL(239, 118, 32, 248, 73, 51, 110, 198)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__49 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__49_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__50 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__50_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__50_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value_aux_0),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value_aux_1),((lean_object*)&l_Lean_registerTraceClass___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value_aux_2),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__53 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__53_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__53_value)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__54 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__54_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__54_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__55 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__55_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__56 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__56_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MessageData"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57_value),LEAN_SCALAR_PTR_LITERAL(117, 193, 162, 252, 67, 31, 191, 159)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__59 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__59_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60_value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57_value),LEAN_SCALAR_PTR_LITERAL(204, 233, 154, 112, 39, 152, 210, 6)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__61 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__61_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__60_value)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__62 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__62_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__62_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__63 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__63_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__61_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__63_value)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__64 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__64_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termM!_"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__65 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__65_value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66_value_aux_0),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__65_value),LEAN_SCALAR_PTR_LITERAL(241, 254, 249, 246, 41, 222, 210, 184)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66_value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "m!"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__67 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__67_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "doElemTrace[_]__"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__0 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__0_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__1_value_aux_0),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 144, 171, 160, 60, 151, 54, 39)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__1 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__1_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__2 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__2_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__3 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__3_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "trace["};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__4 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__4_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__4_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__5 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__5_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__6 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__6_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__7 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__7_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__7_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__8 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__8_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__3_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__5_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__8_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__9 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__9_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__10 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__10_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__10_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__11 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__11_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__3_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__9_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__11_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__12 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__12_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orelse"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__13 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__13_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__13_value),LEAN_SCALAR_PTR_LITERAL(78, 76, 4, 51, 251, 212, 116, 5)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__14 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__14_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "interpolatedStr"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__15 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__15_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__15_value),LEAN_SCALAR_PTR_LITERAL(156, 58, 177, 246, 99, 11, 16, 252)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__16 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__16_value;
static const lean_string_object l_Lean_doElemTrace_x5b___x5d_____00__closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__17 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__17_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__17_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__18 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__18_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__19 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__19_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__16_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__19_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__20 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__20_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__14_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__20_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__19_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__21 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__21_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__3_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__12_value),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__21_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__22 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__22_value;
static const lean_ctor_object l_Lean_doElemTrace_x5b___x5d_____00__closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__22_value)}};
static const lean_object* l_Lean_doElemTrace_x5b___x5d_____00__closed__23 = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__23_value;
LEAN_EXPORT const lean_object* l_Lean_doElemTrace_x5b___x5d____ = (const lean_object*)&l_Lean_doElemTrace_x5b___x5d_____00__closed__23_value;
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTraceAsMessages___redArg___lam__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___closed__0;
static lean_once_cell_t l_Lean_addTraceAsMessages___redArg___lam__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___closed__1;
static lean_once_cell_t l_Lean_addTraceAsMessages___redArg___lam__9___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___closed__2;
static lean_once_cell_t l_Lean_addTraceAsMessages___redArg___lam__9___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___closed__3;
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_addTraceAsMessages___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_instHashableRaw_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addTraceAsMessages___redArg___closed__0 = (const lean_object*)&l_Lean_addTraceAsMessages___redArg___closed__0_value;
static const lean_closure_object l_Lean_addTraceAsMessages___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instHashableProd___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_addTraceAsMessages___redArg___closed__0_value),((lean_object*)&l_Lean_addTraceAsMessages___redArg___closed__0_value)} };
static const lean_object* l_Lean_addTraceAsMessages___redArg___closed__1 = (const lean_object*)&l_Lean_addTraceAsMessages___redArg___closed__1_value;
static const lean_closure_object l_Lean_addTraceAsMessages___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_addTraceAsMessages___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addTraceAsMessages___redArg___closed__2 = (const lean_object*)&l_Lean_addTraceAsMessages___redArg___closed__2_value;
static const lean_closure_object l_Lean_addTraceAsMessages___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_addTraceAsMessages___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addTraceAsMessages___redArg___closed__3 = (const lean_object*)&l_Lean_addTraceAsMessages___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(40, 215, 222, 176, 152, 52, 0, 225)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__5_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Util"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__5_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__5_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__6_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__5_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(44, 20, 155, 62, 160, 30, 19, 156)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__6_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__6_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__7_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Trace"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__7_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__7_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__8_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__6_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__7_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(17, 45, 197, 3, 218, 39, 236, 122)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__8_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__8_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__9_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__8_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(212, 132, 182, 134, 118, 170, 212, 125)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__9_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__9_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__10_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__9_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 109, 156, 246, 253, 156, 207, 235)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__10_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__10_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__11_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__11_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__11_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__12_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__10_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__11_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(252, 109, 61, 254, 212, 130, 102, 57)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__12_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__12_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__13_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__13_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__13_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__14_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__12_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__13_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(245, 63, 132, 83, 234, 34, 87, 212)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__14_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__14_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__15_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__14_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(96, 141, 129, 211, 167, 99, 91, 102)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__15_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__15_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__16_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__15_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__5_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(190, 185, 91, 65, 254, 191, 29, 193)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__16_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__16_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__17_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__16_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__7_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(11, 72, 204, 88, 19, 210, 210, 71)}};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__17_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__17_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__19_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__19_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__19_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__21_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__21_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__21_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_instInhabitedTraceElem_default___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = l_Lean_instInhabitedMessageData_default;
v___x_2_ = lean_box(0);
v___x_3_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceElem_default(void){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_obj_once(&l_Lean_instInhabitedTraceElem_default___closed__0, &l_Lean_instInhabitedTraceElem_default___closed__0_once, _init_l_Lean_instInhabitedTraceElem_default___closed__0);
return v___x_4_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceElem(void){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = l_Lean_instInhabitedTraceElem_default;
return v___x_5_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceState_default___closed__0(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_6_ = lean_unsigned_to_nat(32u);
v___x_7_ = lean_mk_empty_array_with_capacity(v___x_6_);
v___x_8_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceState_default___closed__1(void){
_start:
{
size_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_9_ = ((size_t)5ULL);
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_unsigned_to_nat(32u);
v___x_12_ = lean_mk_empty_array_with_capacity(v___x_11_);
v___x_13_ = lean_obj_once(&l_Lean_instInhabitedTraceState_default___closed__0, &l_Lean_instInhabitedTraceState_default___closed__0_once, _init_l_Lean_instInhabitedTraceState_default___closed__0);
v___x_14_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_14_, 0, v___x_13_);
lean_ctor_set(v___x_14_, 1, v___x_12_);
lean_ctor_set(v___x_14_, 2, v___x_10_);
lean_ctor_set(v___x_14_, 3, v___x_10_);
lean_ctor_set_usize(v___x_14_, 4, v___x_9_);
return v___x_14_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceState_default___closed__2(void){
_start:
{
lean_object* v___x_15_; uint64_t v___x_16_; lean_object* v___x_17_; 
v___x_15_ = lean_obj_once(&l_Lean_instInhabitedTraceState_default___closed__1, &l_Lean_instInhabitedTraceState_default___closed__1_once, _init_l_Lean_instInhabitedTraceState_default___closed__1);
v___x_16_ = 0ULL;
v___x_17_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_17_, 0, v___x_15_);
lean_ctor_set_uint64(v___x_17_, sizeof(void*)*1, v___x_16_);
return v___x_17_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceState_default(void){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = lean_obj_once(&l_Lean_instInhabitedTraceState_default___closed__2, &l_Lean_instInhabitedTraceState_default___closed__2_once, _init_l_Lean_instInhabitedTraceState_default___closed__2);
return v___x_18_;
}
}
static lean_object* _init_l_Lean_instInhabitedTraceState(void){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_Lean_instInhabitedTraceState_default;
return v___x_19_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_20_ = lean_box(0);
v___x_21_ = lean_unsigned_to_nat(16u);
v___x_22_ = lean_mk_array(v___x_21_, v___x_20_);
return v___x_22_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_23_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__0_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_);
v___x_24_ = lean_unsigned_to_nat(0u);
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set(v___x_25_, 1, v___x_23_);
return v___x_25_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; uint8_t v_tag_29_; 
v___x_27_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_);
v___x_28_ = lean_st_mk_ref(v___x_27_);
v_tag_29_ = 0;
struct lean_results_1 _res = {v___x_28_, v_tag_29_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2____boxed(lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_();
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
return v_res_31_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__12(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__10));
v___x_59_ = l_Lean_mkAtom(v___x_58_);
return v___x_59_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__12, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__12_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__12);
v___x_61_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_62_ = lean_array_push(v___x_61_, v___x_60_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__20(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_78_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__19));
v___x_79_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13);
v___x_80_ = lean_array_push(v___x_79_, v___x_78_);
return v___x_80_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__21(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_81_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__20, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__20_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__20);
v___x_82_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11));
v___x_83_ = lean_box(2);
v___x_84_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v___x_82_);
lean_ctor_set(v___x_84_, 2, v___x_81_);
return v___x_84_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__22(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_85_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__21, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__21_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__21);
v___x_86_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_87_ = lean_array_push(v___x_86_, v___x_85_);
return v___x_87_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__23(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_88_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__22, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__22_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__22);
v___x_89_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_90_ = lean_box(2);
v___x_91_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
lean_ctor_set(v___x_91_, 1, v___x_89_);
lean_ctor_set(v___x_91_, 2, v___x_88_);
return v___x_91_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__24(void){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_92_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__23, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__23_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__23);
v___x_93_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_94_ = lean_array_push(v___x_93_, v___x_92_);
return v___x_94_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__25(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_95_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__24, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__24_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__24);
v___x_96_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7));
v___x_97_ = lean_box(2);
v___x_98_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_96_);
lean_ctor_set(v___x_98_, 2, v___x_95_);
return v___x_98_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__26(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_99_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__25, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__25_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__25);
v___x_100_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_101_ = lean_array_push(v___x_100_, v___x_99_);
return v___x_101_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__27(void){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_102_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__26, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__26_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__26);
v___x_103_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4));
v___x_104_ = lean_box(2);
v___x_105_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set(v___x_105_, 1, v___x_103_);
lean_ctor_set(v___x_105_, 2, v___x_102_);
return v___x_105_;
}
}
static lean_object* _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam(void){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__27, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__27_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__27);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadTraceOfMonadLift___redArg___lam__0(lean_object* v_modifyTraceState_107_, lean_object* v_inst_108_, lean_object* v_f_109_){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = lean_apply_1(v_modifyTraceState_107_, v_f_109_);
v___x_111_ = lean_apply_2(v_inst_108_, lean_box(0), v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object* v_inst_112_, lean_object* v_inst_113_){
_start:
{
lean_object* v_modifyTraceState_114_; lean_object* v_getTraceState_115_; lean_object* v_getInheritedTraceOptions_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_126_; 
v_modifyTraceState_114_ = lean_ctor_get(v_inst_113_, 0);
v_getTraceState_115_ = lean_ctor_get(v_inst_113_, 1);
v_getInheritedTraceOptions_116_ = lean_ctor_get(v_inst_113_, 2);
v_isSharedCheck_126_ = !lean_is_exclusive(v_inst_113_);
if (v_isSharedCheck_126_ == 0)
{
v___x_118_ = v_inst_113_;
v_isShared_119_ = v_isSharedCheck_126_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_getInheritedTraceOptions_116_);
lean_inc(v_getTraceState_115_);
lean_inc(v_modifyTraceState_114_);
lean_dec(v_inst_113_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_126_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___f_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_124_; 
lean_inc_n(v_inst_112_, 2);
v___f_120_ = lean_alloc_closure((void*)(l_Lean_instMonadTraceOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_120_, 0, v_modifyTraceState_114_);
lean_closure_set(v___f_120_, 1, v_inst_112_);
v___x_121_ = lean_apply_2(v_inst_112_, lean_box(0), v_getTraceState_115_);
v___x_122_ = lean_apply_2(v_inst_112_, lean_box(0), v_getInheritedTraceOptions_116_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 2, v___x_122_);
lean_ctor_set(v___x_118_, 1, v___x_121_);
lean_ctor_set(v___x_118_, 0, v___f_120_);
v___x_124_ = v___x_118_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___f_120_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_125_, 2, v___x_122_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadTraceOfMonadLift(lean_object* v_m_127_, lean_object* v_n_128_, lean_object* v_inst_129_, lean_object* v_inst_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = l_Lean_instMonadTraceOfMonadLift___redArg(v_inst_129_, v_inst_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__0(lean_object* v_toPure_132_, lean_object* v_____s_133_){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = lean_box(0);
v___x_135_ = lean_apply_2(v_toPure_132_, lean_box(0), v___x_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__1(lean_object* v___x_136_, lean_object* v_toPure_137_, lean_object* v_r_138_){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_139_, 0, v___x_136_);
v___x_140_ = lean_apply_2(v_toPure_137_, lean_box(0), v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__2(lean_object* v___f_141_, lean_object* v_inst_142_, lean_object* v_toBind_143_, lean_object* v___f_144_, lean_object* v_____do__lift_145_){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_alloc_closure((void*)(l_IO_println___boxed), 4, 3);
lean_closure_set(v___x_146_, 0, lean_box(0));
lean_closure_set(v___x_146_, 1, v___f_141_);
lean_closure_set(v___x_146_, 2, v_____do__lift_145_);
v___x_147_ = lean_apply_2(v_inst_142_, lean_box(0), v___x_146_);
v___x_148_ = lean_apply_4(v_toBind_143_, lean_box(0), lean_box(0), v___x_147_, v___f_144_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__3(lean_object* v_inst_149_, lean_object* v_toBind_150_, lean_object* v___f_151_, lean_object* v_x_152_, lean_object* v_____s_153_){
_start:
{
lean_object* v_msg_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v_msg_154_ = lean_ctor_get(v_x_152_, 1);
lean_inc_ref(v_msg_154_);
lean_dec_ref(v_x_152_);
v___x_155_ = lean_box(0);
v___x_156_ = lean_alloc_closure((void*)(l_Lean_MessageData_format___boxed), 3, 2);
lean_closure_set(v___x_156_, 0, v_msg_154_);
lean_closure_set(v___x_156_, 1, v___x_155_);
v___x_157_ = lean_alloc_closure((void*)(l_BaseIO_toIO___boxed), 3, 2);
lean_closure_set(v___x_157_, 0, lean_box(0));
lean_closure_set(v___x_157_, 1, v___x_156_);
v___x_158_ = lean_apply_2(v_inst_149_, lean_box(0), v___x_157_);
v___x_159_ = lean_apply_4(v_toBind_150_, lean_box(0), lean_box(0), v___x_158_, v___f_151_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__4(lean_object* v_toPure_160_, lean_object* v___f_161_, lean_object* v_inst_162_, lean_object* v_toBind_163_, lean_object* v_inst_164_, lean_object* v___f_165_, lean_object* v_____do__lift_166_){
_start:
{
lean_object* v_traces_167_; lean_object* v___x_168_; lean_object* v___f_169_; lean_object* v___f_170_; lean_object* v___f_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v_traces_167_ = lean_ctor_get(v_____do__lift_166_, 0);
v___x_168_ = lean_box(0);
v___f_169_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__1), 3, 2);
lean_closure_set(v___f_169_, 0, v___x_168_);
lean_closure_set(v___f_169_, 1, v_toPure_160_);
lean_inc_n(v_toBind_163_, 2);
lean_inc(v_inst_162_);
v___f_170_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__2), 5, 4);
lean_closure_set(v___f_170_, 0, v___f_161_);
lean_closure_set(v___f_170_, 1, v_inst_162_);
lean_closure_set(v___f_170_, 2, v_toBind_163_);
lean_closure_set(v___f_170_, 3, v___f_169_);
v___f_171_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__3), 5, 3);
lean_closure_set(v___f_171_, 0, v_inst_162_);
lean_closure_set(v___f_171_, 1, v_toBind_163_);
lean_closure_set(v___f_171_, 2, v___f_170_);
v___x_172_ = l_Lean_PersistentArray_forIn___redArg(v_inst_164_, v_traces_167_, v___x_168_, v___f_171_);
v___x_173_ = lean_apply_4(v_toBind_163_, lean_box(0), lean_box(0), v___x_172_, v___f_165_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg___lam__4___boxed(lean_object* v_toPure_174_, lean_object* v___f_175_, lean_object* v_inst_176_, lean_object* v_toBind_177_, lean_object* v_inst_178_, lean_object* v___f_179_, lean_object* v_____do__lift_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_Lean_printTraces___redArg___lam__4(v_toPure_174_, v___f_175_, v_inst_176_, v_toBind_177_, v_inst_178_, v___f_179_, v_____do__lift_180_);
lean_dec_ref(v_____do__lift_180_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces___redArg(lean_object* v_inst_183_, lean_object* v_inst_184_, lean_object* v_inst_185_){
_start:
{
lean_object* v_toApplicative_186_; lean_object* v_toBind_187_; lean_object* v_getTraceState_188_; lean_object* v_toPure_189_; lean_object* v___f_190_; lean_object* v___f_191_; lean_object* v___f_192_; lean_object* v___x_193_; 
v_toApplicative_186_ = lean_ctor_get(v_inst_183_, 0);
v_toBind_187_ = lean_ctor_get(v_inst_183_, 1);
lean_inc_n(v_toBind_187_, 2);
v_getTraceState_188_ = lean_ctor_get(v_inst_184_, 1);
lean_inc(v_getTraceState_188_);
lean_dec_ref(v_inst_184_);
v_toPure_189_ = lean_ctor_get(v_toApplicative_186_, 1);
lean_inc_n(v_toPure_189_, 2);
v___f_190_ = ((lean_object*)(l_Lean_printTraces___redArg___closed__0));
v___f_191_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_191_, 0, v_toPure_189_);
v___f_192_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__4___boxed), 7, 6);
lean_closure_set(v___f_192_, 0, v_toPure_189_);
lean_closure_set(v___f_192_, 1, v___f_190_);
lean_closure_set(v___f_192_, 2, v_inst_185_);
lean_closure_set(v___f_192_, 3, v_toBind_187_);
lean_closure_set(v___f_192_, 4, v_inst_183_);
lean_closure_set(v___f_192_, 5, v___f_191_);
v___x_193_ = lean_apply_4(v_toBind_187_, lean_box(0), lean_box(0), v_getTraceState_188_, v___f_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_printTraces(lean_object* v_m_194_, lean_object* v_inst_195_, lean_object* v_inst_196_, lean_object* v_inst_197_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_Lean_printTraces___redArg(v_inst_195_, v_inst_196_, v_inst_197_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_resetTraceState___redArg___lam__0(lean_object* v_x_199_){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = lean_unsigned_to_nat(32u);
v___x_201_ = lean_mk_empty_array_with_capacity(v___x_200_);
lean_dec_ref(v___x_201_);
v___x_202_ = lean_obj_once(&l_Lean_instInhabitedTraceState_default___closed__2, &l_Lean_instInhabitedTraceState_default___closed__2_once, _init_l_Lean_instInhabitedTraceState_default___closed__2);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_resetTraceState___redArg___lam__0___boxed(lean_object* v_x_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l_Lean_resetTraceState___redArg___lam__0(v_x_203_);
lean_dec_ref(v_x_203_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_resetTraceState___redArg(lean_object* v_inst_206_){
_start:
{
lean_object* v_modifyTraceState_207_; lean_object* v___f_208_; lean_object* v___x_209_; 
v_modifyTraceState_207_ = lean_ctor_get(v_inst_206_, 0);
lean_inc(v_modifyTraceState_207_);
lean_dec_ref(v_inst_206_);
v___f_208_ = ((lean_object*)(l_Lean_resetTraceState___redArg___closed__0));
v___x_209_ = lean_apply_1(v_modifyTraceState_207_, v___f_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_resetTraceState(lean_object* v_m_210_, lean_object* v_inst_211_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_resetTraceState___redArg(v_inst_211_);
return v___x_212_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(lean_object* v_a_213_, lean_object* v_x_214_){
_start:
{
if (!lean_is_scalar(v_x_214_))
{
lean_object* v_key_216_; lean_object* v_tail_217_; uint8_t v___x_218_; 
v_key_216_ = lean_ctor_get(v_x_214_, 0);
v_tail_217_ = lean_ctor_get(v_x_214_, 2);
v___x_218_ = lean_name_eq(v_key_216_, v_a_213_);
if (v___x_218_ == 0)
{
v_x_214_ = v_tail_217_;
goto _start;
}
else
{
return v___x_218_;
}
}
else
{
uint8_t v___x_215_; 
v___x_215_ = 0;
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_220_, lean_object* v_x_221_){
_start:
{
uint8_t v_res_222_; lean_object* v_r_223_; 
v_res_222_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(v_a_220_, v_x_221_);
lean_dec(v_x_221_);
lean_dec(v_a_220_);
v_r_223_ = lean_box(v_res_222_);
return v_r_223_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg(lean_object* v_m_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_buckets_226_; lean_object* v___x_227_; uint64_t v___y_229_; 
v_buckets_226_ = lean_ctor_get(v_m_224_, 1);
v___x_227_ = lean_array_get_size(v_buckets_226_);
if (lean_obj_tag(v_a_225_) == 0)
{
uint64_t v___x_243_; 
v___x_243_ = 1723ULL;
v___y_229_ = v___x_243_;
goto v___jp_228_;
}
else
{
uint64_t v_hash_244_; 
v_hash_244_ = lean_ctor_get_uint64(v_a_225_, sizeof(void*)*2);
v___y_229_ = v_hash_244_;
goto v___jp_228_;
}
v___jp_228_:
{
uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v_fold_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; size_t v___x_236_; size_t v___x_237_; size_t v___x_238_; size_t v___x_239_; size_t v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_230_ = 32ULL;
v___x_231_ = lean_uint64_shift_right(v___y_229_, v___x_230_);
v_fold_232_ = lean_uint64_xor(v___y_229_, v___x_231_);
v___x_233_ = 16ULL;
v___x_234_ = lean_uint64_shift_right(v_fold_232_, v___x_233_);
v___x_235_ = lean_uint64_xor(v_fold_232_, v___x_234_);
v___x_236_ = lean_uint64_to_usize(v___x_235_);
v___x_237_ = lean_usize_of_nat(v___x_227_);
v___x_238_ = ((size_t)1ULL);
v___x_239_ = lean_usize_sub(v___x_237_, v___x_238_);
v___x_240_ = lean_usize_land(v___x_236_, v___x_239_);
v___x_241_ = lean_array_uget_borrowed(v_buckets_226_, v___x_240_);
v___x_242_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(v_a_225_, v___x_241_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg___boxed(lean_object* v_m_245_, lean_object* v_a_246_){
_start:
{
uint8_t v_res_247_; lean_object* v_r_248_; 
v_res_247_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg(v_m_245_, v_a_246_);
lean_dec(v_a_246_);
lean_dec_ref(v_m_245_);
v_r_248_ = lean_box(v_res_247_);
return v_r_248_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object* v_inherited_249_, lean_object* v_opts_250_, lean_object* v_opt_251_){
_start:
{
lean_object* v_map_257_; lean_object* v___x_258_; 
v_map_257_ = lean_ctor_get(v_opts_250_, 0);
v___x_258_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_257_, v_opt_251_);
if (!lean_is_scalar(v___x_258_))
{
lean_object* v_val_259_; 
v_val_259_ = lean_ctor_get(v___x_258_, 0);
lean_inc(v_val_259_);
lean_dec_ref_known(v___x_258_, 1);
if (lean_obj_tag(v_val_259_) == 1)
{
uint8_t v_v_260_; 
v_v_260_ = lean_ctor_get_uint8(v_val_259_, 0);
lean_dec_ref_known(v_val_259_, 0);
return v_v_260_;
}
else
{
lean_dec(v_val_259_);
goto v___jp_252_;
}
}
else
{
goto v___jp_252_;
}
v___jp_252_:
{
if (lean_obj_tag(v_opt_251_) == 1)
{
lean_object* v_pre_253_; uint8_t v___x_254_; 
v_pre_253_ = lean_ctor_get(v_opt_251_, 0);
v___x_254_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg(v_inherited_249_, v_opt_251_);
if (v___x_254_ == 0)
{
return v___x_254_;
}
else
{
v_opt_251_ = v_pre_253_;
goto _start;
}
}
else
{
uint8_t v___x_256_; 
v___x_256_ = 0;
return v___x_256_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go___boxed(lean_object* v_inherited_261_, lean_object* v_opts_262_, lean_object* v_opt_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inherited_261_, v_opts_262_, v_opt_263_);
lean_dec(v_opt_263_);
lean_dec_ref(v_opts_262_);
lean_dec_ref(v_inherited_261_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0(lean_object* v_00_u03b2_266_, lean_object* v_m_267_, lean_object* v_a_268_){
_start:
{
uint8_t v___x_269_; 
v___x_269_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___redArg(v_m_267_, v_a_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0___boxed(lean_object* v_00_u03b2_270_, lean_object* v_m_271_, lean_object* v_a_272_){
_start:
{
uint8_t v_res_273_; lean_object* v_r_274_; 
v_res_273_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0(v_00_u03b2_270_, v_m_271_, v_a_272_);
lean_dec(v_a_272_);
lean_dec_ref(v_m_271_);
v_r_274_ = lean_box(v_res_273_);
return v_r_274_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0(lean_object* v_00_u03b2_275_, lean_object* v_a_276_, lean_object* v_x_277_){
_start:
{
uint8_t v___x_278_; 
v___x_278_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(v_a_276_, v_x_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_279_, lean_object* v_a_280_, lean_object* v_x_281_){
_start:
{
uint8_t v_res_282_; lean_object* v_r_283_; 
v_res_282_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0(v_00_u03b2_279_, v_a_280_, v_x_281_);
lean_dec(v_x_281_);
lean_dec(v_a_280_);
v_r_283_ = lean_box(v_res_282_);
return v_r_283_;
}
}
LEAN_EXPORT uint8_t l_Lean_checkTraceOption(lean_object* v_inherited_287_, lean_object* v_opts_288_, lean_object* v_cls_289_){
_start:
{
uint8_t v_hasTrace_290_; 
v_hasTrace_290_ = lean_ctor_get_uint8(v_opts_288_, sizeof(void*)*1);
if (v_hasTrace_290_ == 0)
{
lean_dec(v_cls_289_);
return v_hasTrace_290_;
}
else
{
lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_291_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v___x_292_ = l_Lean_Name_append(v___x_291_, v_cls_289_);
v___x_293_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inherited_287_, v_opts_288_, v___x_292_);
lean_dec(v___x_292_);
return v___x_293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTraceOption___boxed(lean_object* v_inherited_294_, lean_object* v_opts_295_, lean_object* v_cls_296_){
_start:
{
uint8_t v_res_297_; lean_object* v_r_298_; 
v_res_297_ = l_Lean_checkTraceOption(v_inherited_294_, v_opts_295_, v_cls_296_);
lean_dec_ref(v_opts_295_);
lean_dec_ref(v_inherited_294_);
v_r_298_ = lean_box(v_res_297_);
return v_r_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg___lam__0(lean_object* v_toPure_299_, lean_object* v_cls_300_, lean_object* v_____do__lift_301_, lean_object* v_____do__lift_302_){
_start:
{
uint8_t v_hasTrace_303_; 
v_hasTrace_303_ = lean_ctor_get_uint8(v_____do__lift_302_, sizeof(void*)*1);
if (v_hasTrace_303_ == 0)
{
lean_object* v___x_304_; lean_object* v___x_305_; 
lean_dec(v_cls_300_);
v___x_304_ = lean_box(v_hasTrace_303_);
v___x_305_ = lean_apply_2(v_toPure_299_, lean_box(0), v___x_304_);
return v___x_305_;
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_306_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v___x_307_ = l_Lean_Name_append(v___x_306_, v_cls_300_);
v___x_308_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_301_, v_____do__lift_302_, v___x_307_);
lean_dec(v___x_307_);
v___x_309_ = lean_box(v___x_308_);
v___x_310_ = lean_apply_2(v_toPure_299_, lean_box(0), v___x_309_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg___lam__0___boxed(lean_object* v_toPure_311_, lean_object* v_cls_312_, lean_object* v_____do__lift_313_, lean_object* v_____do__lift_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Lean_isTracingEnabledFor___redArg___lam__0(v_toPure_311_, v_cls_312_, v_____do__lift_313_, v_____do__lift_314_);
lean_dec_ref(v_____do__lift_314_);
lean_dec_ref(v_____do__lift_313_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg___lam__1(lean_object* v_inst_316_, lean_object* v_toPure_317_, lean_object* v_cls_318_, lean_object* v_toBind_319_, lean_object* v_____do__lift_320_){
_start:
{
lean_object* v_getOptionsUnrestricted_321_; lean_object* v___f_322_; lean_object* v___x_323_; 
v_getOptionsUnrestricted_321_ = lean_ctor_get(v_inst_316_, 1);
lean_inc(v_getOptionsUnrestricted_321_);
lean_dec_ref(v_inst_316_);
v___f_322_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_322_, 0, v_toPure_317_);
lean_closure_set(v___f_322_, 1, v_cls_318_);
lean_closure_set(v___f_322_, 2, v_____do__lift_320_);
v___x_323_ = lean_apply_4(v_toBind_319_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_321_, v___f_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor___redArg(lean_object* v_inst_324_, lean_object* v_inst_325_, lean_object* v_inst_326_, lean_object* v_cls_327_){
_start:
{
lean_object* v_toApplicative_328_; lean_object* v_toBind_329_; lean_object* v_getInheritedTraceOptions_330_; lean_object* v_toPure_331_; lean_object* v___f_332_; lean_object* v___x_333_; 
v_toApplicative_328_ = lean_ctor_get(v_inst_324_, 0);
lean_inc_ref(v_toApplicative_328_);
v_toBind_329_ = lean_ctor_get(v_inst_324_, 1);
lean_inc_n(v_toBind_329_, 2);
lean_dec_ref(v_inst_324_);
v_getInheritedTraceOptions_330_ = lean_ctor_get(v_inst_325_, 2);
lean_inc(v_getInheritedTraceOptions_330_);
lean_dec_ref(v_inst_325_);
v_toPure_331_ = lean_ctor_get(v_toApplicative_328_, 1);
lean_inc(v_toPure_331_);
lean_dec_ref(v_toApplicative_328_);
v___f_332_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_332_, 0, v_inst_326_);
lean_closure_set(v___f_332_, 1, v_toPure_331_);
lean_closure_set(v___f_332_, 2, v_cls_327_);
lean_closure_set(v___f_332_, 3, v_toBind_329_);
v___x_333_ = lean_apply_4(v_toBind_329_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_330_, v___f_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_isTracingEnabledFor(lean_object* v_m_334_, lean_object* v_inst_335_, lean_object* v_inst_336_, lean_object* v_inst_337_, lean_object* v_cls_338_){
_start:
{
lean_object* v_toApplicative_339_; lean_object* v_toBind_340_; lean_object* v_getInheritedTraceOptions_341_; lean_object* v_toPure_342_; lean_object* v___f_343_; lean_object* v___x_344_; 
v_toApplicative_339_ = lean_ctor_get(v_inst_335_, 0);
lean_inc_ref(v_toApplicative_339_);
v_toBind_340_ = lean_ctor_get(v_inst_335_, 1);
lean_inc_n(v_toBind_340_, 2);
lean_dec_ref(v_inst_335_);
v_getInheritedTraceOptions_341_ = lean_ctor_get(v_inst_336_, 2);
lean_inc(v_getInheritedTraceOptions_341_);
lean_dec_ref(v_inst_336_);
v_toPure_342_ = lean_ctor_get(v_toApplicative_339_, 1);
lean_inc(v_toPure_342_);
lean_dec_ref(v_toApplicative_339_);
v___f_343_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_343_, 0, v_inst_337_);
lean_closure_set(v___f_343_, 1, v_toPure_342_);
lean_closure_set(v___f_343_, 2, v_cls_338_);
lean_closure_set(v___f_343_, 3, v_toBind_340_);
v___x_344_ = lean_apply_4(v_toBind_340_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_341_, v___f_343_);
return v___x_344_;
}
}
LEAN_EXPORT uint8_t lean_is_trace_class_enabled(lean_object* v_opts_345_, lean_object* v_cls_346_){
_start:
{
uint8_t v_hasTrace_348_; 
v_hasTrace_348_ = lean_ctor_get_uint8(v_opts_345_, sizeof(void*)*1);
if (v_hasTrace_348_ == 0)
{
return v_hasTrace_348_;
}
else
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_349_ = l_Lean_inheritedTraceOptions;
v___x_350_ = lean_st_ref_get(v___x_349_);
v___x_351_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
lean_inc(v_cls_346_);
v___x_352_ = l_Lean_Name_append(v___x_351_, v_cls_346_);
v___x_353_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_350_, v_opts_345_, v___x_352_);
lean_dec(v___x_352_);
lean_dec(v___x_350_);
return v___x_353_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_isTracingEnabledForExport___boxed(lean_object* v_opts_354_, lean_object* v_cls_355_, lean_object* v_a_356_){
_start:
{
uint8_t v_res_357_; lean_object* v_r_358_; 
v_res_357_ = lean_is_trace_class_enabled(v_opts_354_, v_cls_355_);
lean_dec(v_cls_355_);
lean_dec_ref(v_opts_354_);
v_r_358_ = lean_box(v_res_357_);
return v_r_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_getTraces___redArg___lam__0(lean_object* v_toPure_359_, lean_object* v_s_360_){
_start:
{
lean_object* v_traces_361_; lean_object* v___x_362_; 
v_traces_361_ = lean_ctor_get(v_s_360_, 0);
lean_inc_ref(v_traces_361_);
lean_dec_ref(v_s_360_);
v___x_362_ = lean_apply_2(v_toPure_359_, lean_box(0), v_traces_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_getTraces___redArg(lean_object* v_inst_363_, lean_object* v_inst_364_){
_start:
{
lean_object* v_toApplicative_365_; lean_object* v_toBind_366_; lean_object* v_getTraceState_367_; lean_object* v_toPure_368_; lean_object* v___f_369_; lean_object* v___x_370_; 
v_toApplicative_365_ = lean_ctor_get(v_inst_363_, 0);
lean_inc_ref(v_toApplicative_365_);
v_toBind_366_ = lean_ctor_get(v_inst_363_, 1);
lean_inc(v_toBind_366_);
lean_dec_ref(v_inst_363_);
v_getTraceState_367_ = lean_ctor_get(v_inst_364_, 1);
lean_inc(v_getTraceState_367_);
lean_dec_ref(v_inst_364_);
v_toPure_368_ = lean_ctor_get(v_toApplicative_365_, 1);
lean_inc(v_toPure_368_);
lean_dec_ref(v_toApplicative_365_);
v___f_369_ = lean_alloc_closure((void*)(l_Lean_getTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_369_, 0, v_toPure_368_);
v___x_370_ = lean_apply_4(v_toBind_366_, lean_box(0), lean_box(0), v_getTraceState_367_, v___f_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_getTraces(lean_object* v_m_371_, lean_object* v_inst_372_, lean_object* v_inst_373_){
_start:
{
lean_object* v_toApplicative_374_; lean_object* v_toBind_375_; lean_object* v_getTraceState_376_; lean_object* v_toPure_377_; lean_object* v___f_378_; lean_object* v___x_379_; 
v_toApplicative_374_ = lean_ctor_get(v_inst_372_, 0);
lean_inc_ref(v_toApplicative_374_);
v_toBind_375_ = lean_ctor_get(v_inst_372_, 1);
lean_inc(v_toBind_375_);
lean_dec_ref(v_inst_372_);
v_getTraceState_376_ = lean_ctor_get(v_inst_373_, 1);
lean_inc(v_getTraceState_376_);
lean_dec_ref(v_inst_373_);
v_toPure_377_ = lean_ctor_get(v_toApplicative_374_, 1);
lean_inc(v_toPure_377_);
lean_dec_ref(v_toApplicative_374_);
v___f_378_ = lean_alloc_closure((void*)(l_Lean_getTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_378_, 0, v_toPure_377_);
v___x_379_ = lean_apply_4(v_toBind_375_, lean_box(0), lean_box(0), v_getTraceState_376_, v___f_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_modifyTraces___redArg___lam__0(lean_object* v_f_380_, lean_object* v_s_381_){
_start:
{
uint64_t v_tid_382_; lean_object* v_traces_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_391_; 
v_tid_382_ = lean_ctor_get_uint64(v_s_381_, sizeof(void*)*1);
v_traces_383_ = lean_ctor_get(v_s_381_, 0);
v_isSharedCheck_391_ = !lean_is_exclusive(v_s_381_);
if (v_isSharedCheck_391_ == 0)
{
v___x_385_ = v_s_381_;
v_isShared_386_ = v_isSharedCheck_391_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_traces_383_);
lean_dec(v_s_381_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_391_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_387_ = lean_apply_1(v_f_380_, v_traces_383_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_387_);
v___x_389_ = v___x_385_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_387_);
lean_ctor_set_uint64(v_reuseFailAlloc_390_, sizeof(void*)*1, v_tid_382_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_modifyTraces___redArg(lean_object* v_inst_392_, lean_object* v_f_393_){
_start:
{
lean_object* v_modifyTraceState_394_; lean_object* v___f_395_; lean_object* v___x_396_; 
v_modifyTraceState_394_ = lean_ctor_get(v_inst_392_, 0);
lean_inc(v_modifyTraceState_394_);
lean_dec_ref(v_inst_392_);
v___f_395_ = lean_alloc_closure((void*)(l_Lean_modifyTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_395_, 0, v_f_393_);
v___x_396_ = lean_apply_1(v_modifyTraceState_394_, v___f_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_modifyTraces(lean_object* v_m_397_, lean_object* v_inst_398_, lean_object* v_f_399_){
_start:
{
lean_object* v_modifyTraceState_400_; lean_object* v___f_401_; lean_object* v___x_402_; 
v_modifyTraceState_400_ = lean_ctor_get(v_inst_398_, 0);
lean_inc(v_modifyTraceState_400_);
lean_dec_ref(v_inst_398_);
v___f_401_ = lean_alloc_closure((void*)(l_Lean_modifyTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_401_, 0, v_f_399_);
v___x_402_ = lean_apply_1(v_modifyTraceState_400_, v___f_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_setTraceState___redArg___lam__0(lean_object* v_s_403_, lean_object* v_x_404_){
_start:
{
lean_inc_ref(v_s_403_);
return v_s_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_setTraceState___redArg___lam__0___boxed(lean_object* v_s_405_, lean_object* v_x_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lean_setTraceState___redArg___lam__0(v_s_405_, v_x_406_);
lean_dec_ref(v_x_406_);
lean_dec_ref(v_s_405_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_setTraceState___redArg(lean_object* v_inst_408_, lean_object* v_s_409_){
_start:
{
lean_object* v_modifyTraceState_410_; lean_object* v___f_411_; lean_object* v___x_412_; 
v_modifyTraceState_410_ = lean_ctor_get(v_inst_408_, 0);
lean_inc(v_modifyTraceState_410_);
lean_dec_ref(v_inst_408_);
v___f_411_ = lean_alloc_closure((void*)(l_Lean_setTraceState___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_411_, 0, v_s_409_);
v___x_412_ = lean_apply_1(v_modifyTraceState_410_, v___f_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_setTraceState(lean_object* v_m_413_, lean_object* v_inst_414_, lean_object* v_s_415_){
_start:
{
lean_object* v_modifyTraceState_416_; lean_object* v___f_417_; lean_object* v___x_418_; 
v_modifyTraceState_416_ = lean_ctor_get(v_inst_414_, 0);
lean_inc(v_modifyTraceState_416_);
lean_dec_ref(v_inst_414_);
v___f_417_ = lean_alloc_closure((void*)(l_Lean_setTraceState___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_417_, 0, v_s_415_);
v___x_418_ = lean_apply_1(v_modifyTraceState_416_, v___f_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__0(lean_object* v_s_419_){
_start:
{
uint64_t v_tid_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_430_; 
v_tid_420_ = lean_ctor_get_uint64(v_s_419_, sizeof(void*)*1);
v_isSharedCheck_430_ = !lean_is_exclusive(v_s_419_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; 
v_unused_431_ = lean_ctor_get(v_s_419_, 0);
lean_dec(v_unused_431_);
v___x_422_ = v_s_419_;
v_isShared_423_ = v_isSharedCheck_430_;
goto v_resetjp_421_;
}
else
{
lean_dec(v_s_419_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_430_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_428_; 
v___x_424_ = lean_unsigned_to_nat(32u);
v___x_425_ = lean_mk_empty_array_with_capacity(v___x_424_);
lean_dec_ref(v___x_425_);
v___x_426_ = lean_obj_once(&l_Lean_instInhabitedTraceState_default___closed__1, &l_Lean_instInhabitedTraceState_default___closed__1_once, _init_l_Lean_instInhabitedTraceState_default___closed__1);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_426_);
v___x_428_ = v___x_422_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_426_);
lean_ctor_set_uint64(v_reuseFailAlloc_429_, sizeof(void*)*1, v_tid_420_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__1(lean_object* v_toPure_432_, lean_object* v_oldTraces_433_, lean_object* v_____r_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = lean_apply_2(v_toPure_432_, lean_box(0), v_oldTraces_433_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__2(lean_object* v_toPure_436_, lean_object* v_modifyTraceState_437_, lean_object* v___f_438_, lean_object* v_toBind_439_, lean_object* v_oldTraces_440_){
_start:
{
lean_object* v___f_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___f_441_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__1), 3, 2);
lean_closure_set(v___f_441_, 0, v_toPure_436_);
lean_closure_set(v___f_441_, 1, v_oldTraces_440_);
v___x_442_ = lean_apply_1(v_modifyTraceState_437_, v___f_438_);
v___x_443_ = lean_apply_4(v_toBind_439_, lean_box(0), lean_box(0), v___x_442_, v___f_441_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(lean_object* v_inst_445_, lean_object* v_inst_446_){
_start:
{
lean_object* v_toApplicative_447_; lean_object* v_toBind_448_; lean_object* v_modifyTraceState_449_; lean_object* v_getTraceState_450_; lean_object* v_toPure_451_; lean_object* v___f_452_; lean_object* v___f_453_; lean_object* v___f_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v_toApplicative_447_ = lean_ctor_get(v_inst_445_, 0);
lean_inc_ref(v_toApplicative_447_);
v_toBind_448_ = lean_ctor_get(v_inst_445_, 1);
lean_inc_n(v_toBind_448_, 3);
lean_dec_ref(v_inst_445_);
v_modifyTraceState_449_ = lean_ctor_get(v_inst_446_, 0);
lean_inc(v_modifyTraceState_449_);
v_getTraceState_450_ = lean_ctor_get(v_inst_446_, 1);
lean_inc(v_getTraceState_450_);
lean_dec_ref(v_inst_446_);
v_toPure_451_ = lean_ctor_get(v_toApplicative_447_, 1);
lean_inc_n(v_toPure_451_, 2);
lean_dec_ref(v_toApplicative_447_);
v___f_452_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___closed__0));
v___f_453_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg___lam__2), 5, 4);
lean_closure_set(v___f_453_, 0, v_toPure_451_);
lean_closure_set(v___f_453_, 1, v_modifyTraceState_449_);
lean_closure_set(v___f_453_, 2, v___f_452_);
lean_closure_set(v___f_453_, 3, v_toBind_448_);
v___f_454_ = lean_alloc_closure((void*)(l_Lean_getTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_454_, 0, v_toPure_451_);
v___x_455_ = lean_apply_4(v_toBind_448_, lean_box(0), lean_box(0), v_getTraceState_450_, v___f_454_);
v___x_456_ = lean_apply_4(v_toBind_448_, lean_box(0), lean_box(0), v___x_455_, v___f_453_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_object* v_m_457_, lean_object* v_inst_458_, lean_object* v_inst_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_458_, v_inst_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg___lam__0(lean_object* v_ref_461_, lean_object* v_msg_462_, lean_object* v_s_463_){
_start:
{
uint64_t v_tid_464_; lean_object* v_traces_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_474_; 
v_tid_464_ = lean_ctor_get_uint64(v_s_463_, sizeof(void*)*1);
v_traces_465_ = lean_ctor_get(v_s_463_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v_s_463_);
if (v_isSharedCheck_474_ == 0)
{
v___x_467_ = v_s_463_;
v_isShared_468_ = v_isSharedCheck_474_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_traces_465_);
lean_dec(v_s_463_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_474_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_472_; 
v___x_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_469_, 0, v_ref_461_);
lean_ctor_set(v___x_469_, 1, v_msg_462_);
v___x_470_ = l_Lean_PersistentArray_push___redArg(v_traces_465_, v___x_469_);
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 0, v___x_470_);
v___x_472_ = v___x_467_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v___x_470_);
lean_ctor_set_uint64(v_reuseFailAlloc_473_, sizeof(void*)*1, v_tid_464_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg___lam__1(lean_object* v_inst_475_, lean_object* v_ref_476_, lean_object* v_msg_477_){
_start:
{
lean_object* v_modifyTraceState_478_; lean_object* v___f_479_; lean_object* v___x_480_; 
v_modifyTraceState_478_ = lean_ctor_get(v_inst_475_, 0);
lean_inc(v_modifyTraceState_478_);
lean_dec_ref(v_inst_475_);
v___f_479_ = lean_alloc_closure((void*)(l_Lean_addRawTrace___redArg___lam__0), 3, 2);
lean_closure_set(v___f_479_, 0, v_ref_476_);
lean_closure_set(v___f_479_, 1, v_msg_477_);
v___x_480_ = lean_apply_1(v_modifyTraceState_478_, v___f_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg___lam__2(lean_object* v_inst_481_, lean_object* v_inst_482_, lean_object* v_msg_483_, lean_object* v_toBind_484_, lean_object* v_ref_485_){
_start:
{
lean_object* v___f_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___f_486_ = lean_alloc_closure((void*)(l_Lean_addRawTrace___redArg___lam__1), 3, 2);
lean_closure_set(v___f_486_, 0, v_inst_481_);
lean_closure_set(v___f_486_, 1, v_ref_485_);
v___x_487_ = lean_apply_1(v_inst_482_, v_msg_483_);
v___x_488_ = lean_apply_4(v_toBind_484_, lean_box(0), lean_box(0), v___x_487_, v___f_486_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_addRawTrace___redArg(lean_object* v_inst_489_, lean_object* v_inst_490_, lean_object* v_inst_491_, lean_object* v_inst_492_, lean_object* v_msg_493_){
_start:
{
lean_object* v_toBind_494_; lean_object* v_getRef_495_; lean_object* v___f_496_; lean_object* v___x_497_; 
v_toBind_494_ = lean_ctor_get(v_inst_489_, 1);
lean_inc_n(v_toBind_494_, 2);
lean_dec_ref(v_inst_489_);
v_getRef_495_ = lean_ctor_get(v_inst_491_, 0);
lean_inc(v_getRef_495_);
lean_dec_ref(v_inst_491_);
v___f_496_ = lean_alloc_closure((void*)(l_Lean_addRawTrace___redArg___lam__2), 5, 4);
lean_closure_set(v___f_496_, 0, v_inst_490_);
lean_closure_set(v___f_496_, 1, v_inst_492_);
lean_closure_set(v___f_496_, 2, v_msg_493_);
lean_closure_set(v___f_496_, 3, v_toBind_494_);
v___x_497_ = lean_apply_4(v_toBind_494_, lean_box(0), lean_box(0), v_getRef_495_, v___f_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Lean_addRawTrace(lean_object* v_m_498_, lean_object* v_inst_499_, lean_object* v_inst_500_, lean_object* v_inst_501_, lean_object* v_inst_502_, lean_object* v_msg_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Lean_addRawTrace___redArg(v_inst_499_, v_inst_500_, v_inst_501_, v_inst_502_, v_msg_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__0(lean_object* v_cls_508_, lean_object* v_msg_509_, lean_object* v_ref_510_, lean_object* v_s_511_){
_start:
{
uint64_t v_tid_512_; lean_object* v_traces_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_529_; 
v_tid_512_ = lean_ctor_get_uint64(v_s_511_, sizeof(void*)*1);
v_traces_513_ = lean_ctor_get(v_s_511_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v_s_511_);
if (v_isSharedCheck_529_ == 0)
{
v___x_515_ = v_s_511_;
v_isShared_516_ = v_isSharedCheck_529_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_traces_513_);
lean_dec(v_s_511_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_529_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_517_; double v___x_518_; uint8_t v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_517_ = lean_box(0);
v___x_518_ = lean_float_of_bits(0ULL);
v___x_519_ = 0;
v___x_520_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__0));
v___x_521_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_521_, 0, v_cls_508_);
lean_ctor_set(v___x_521_, 1, v___x_517_);
lean_ctor_set(v___x_521_, 2, v___x_520_);
lean_ctor_set_float(v___x_521_, sizeof(void*)*3, v___x_518_);
lean_ctor_set_float(v___x_521_, sizeof(void*)*3 + 8, v___x_518_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*3 + 16, v___x_519_);
v___x_522_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__1));
v___x_523_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_523_, 0, v___x_521_);
lean_ctor_set(v___x_523_, 1, v_msg_509_);
lean_ctor_set(v___x_523_, 2, v___x_522_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v_ref_510_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = l_Lean_PersistentArray_push___redArg(v_traces_513_, v___x_524_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v___x_525_);
v___x_527_ = v___x_515_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_525_);
lean_ctor_set_uint64(v_reuseFailAlloc_528_, sizeof(void*)*1, v_tid_512_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__1(lean_object* v_inst_530_, lean_object* v_cls_531_, lean_object* v_ref_532_, lean_object* v_msg_533_){
_start:
{
lean_object* v_modifyTraceState_534_; lean_object* v___f_535_; lean_object* v___x_536_; 
v_modifyTraceState_534_ = lean_ctor_get(v_inst_530_, 0);
lean_inc(v_modifyTraceState_534_);
lean_dec_ref(v_inst_530_);
v___f_535_ = lean_alloc_closure((void*)(l_Lean_addTrace___redArg___lam__0), 4, 3);
lean_closure_set(v___f_535_, 0, v_cls_531_);
lean_closure_set(v___f_535_, 1, v_msg_533_);
lean_closure_set(v___f_535_, 2, v_ref_532_);
v___x_536_ = lean_apply_1(v_modifyTraceState_534_, v___f_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__2(lean_object* v_inst_537_, lean_object* v_cls_538_, lean_object* v_inst_539_, lean_object* v_msg_540_, lean_object* v_toBind_541_, lean_object* v_ref_542_){
_start:
{
lean_object* v___f_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___f_543_ = lean_alloc_closure((void*)(l_Lean_addTrace___redArg___lam__1), 4, 3);
lean_closure_set(v___f_543_, 0, v_inst_537_);
lean_closure_set(v___f_543_, 1, v_cls_538_);
lean_closure_set(v___f_543_, 2, v_ref_542_);
v___x_544_ = lean_apply_1(v_inst_539_, v_msg_540_);
v___x_545_ = lean_apply_4(v_toBind_541_, lean_box(0), lean_box(0), v___x_544_, v___f_543_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg(lean_object* v_inst_546_, lean_object* v_inst_547_, lean_object* v_inst_548_, lean_object* v_inst_549_, lean_object* v_cls_550_, lean_object* v_msg_551_){
_start:
{
lean_object* v_toBind_552_; lean_object* v_getRef_553_; lean_object* v___f_554_; lean_object* v___x_555_; 
v_toBind_552_ = lean_ctor_get(v_inst_546_, 1);
lean_inc_n(v_toBind_552_, 2);
lean_dec_ref(v_inst_546_);
v_getRef_553_ = lean_ctor_get(v_inst_548_, 0);
lean_inc(v_getRef_553_);
lean_dec_ref(v_inst_548_);
v___f_554_ = lean_alloc_closure((void*)(l_Lean_addTrace___redArg___lam__2), 6, 5);
lean_closure_set(v___f_554_, 0, v_inst_547_);
lean_closure_set(v___f_554_, 1, v_cls_550_);
lean_closure_set(v___f_554_, 2, v_inst_549_);
lean_closure_set(v___f_554_, 3, v_msg_551_);
lean_closure_set(v___f_554_, 4, v_toBind_552_);
v___x_555_ = lean_apply_4(v_toBind_552_, lean_box(0), lean_box(0), v_getRef_553_, v___f_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace(lean_object* v_m_556_, lean_object* v_inst_557_, lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_inst_560_, lean_object* v_cls_561_, lean_object* v_msg_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l_Lean_addTrace___redArg(v_inst_557_, v_inst_558_, v_inst_559_, v_inst_560_, v_cls_561_, v_msg_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_trace___redArg___lam__0(lean_object* v_toPure_564_, lean_object* v_msg_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_cls_570_, uint8_t v_____do__lift_571_){
_start:
{
if (v_____do__lift_571_ == 0)
{
lean_object* v___x_572_; lean_object* v___x_573_; 
lean_dec(v_cls_570_);
lean_dec(v_inst_569_);
lean_dec_ref(v_inst_568_);
lean_dec_ref(v_inst_567_);
lean_dec_ref(v_inst_566_);
lean_dec_ref(v_msg_565_);
v___x_572_ = lean_box(0);
v___x_573_ = lean_apply_2(v_toPure_564_, lean_box(0), v___x_572_);
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
lean_dec(v_toPure_564_);
v___x_574_ = lean_box(0);
v___x_575_ = lean_apply_1(v_msg_565_, v___x_574_);
v___x_576_ = l_Lean_addTrace___redArg(v_inst_566_, v_inst_567_, v_inst_568_, v_inst_569_, v_cls_570_, v___x_575_);
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace___redArg___lam__0___boxed(lean_object* v_toPure_577_, lean_object* v_msg_578_, lean_object* v_inst_579_, lean_object* v_inst_580_, lean_object* v_inst_581_, lean_object* v_inst_582_, lean_object* v_cls_583_, lean_object* v_____do__lift_584_){
_start:
{
uint8_t v_____do__lift_126__boxed_585_; lean_object* v_res_586_; 
v_____do__lift_126__boxed_585_ = lean_unbox(v_____do__lift_584_);
v_res_586_ = l_Lean_trace___redArg___lam__0(v_toPure_577_, v_msg_578_, v_inst_579_, v_inst_580_, v_inst_581_, v_inst_582_, v_cls_583_, v_____do__lift_126__boxed_585_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_trace___redArg(lean_object* v_inst_587_, lean_object* v_inst_588_, lean_object* v_inst_589_, lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_cls_592_, lean_object* v_msg_593_){
_start:
{
lean_object* v_toApplicative_594_; lean_object* v_toBind_595_; lean_object* v_getInheritedTraceOptions_596_; lean_object* v_toPure_597_; lean_object* v___f_598_; lean_object* v___f_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v_toApplicative_594_ = lean_ctor_get(v_inst_587_, 0);
v_toBind_595_ = lean_ctor_get(v_inst_587_, 1);
lean_inc_n(v_toBind_595_, 3);
v_getInheritedTraceOptions_596_ = lean_ctor_get(v_inst_588_, 2);
lean_inc(v_getInheritedTraceOptions_596_);
v_toPure_597_ = lean_ctor_get(v_toApplicative_594_, 1);
lean_inc_n(v_toPure_597_, 2);
lean_inc(v_cls_592_);
v___f_598_ = lean_alloc_closure((void*)(l_Lean_trace___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_598_, 0, v_toPure_597_);
lean_closure_set(v___f_598_, 1, v_msg_593_);
lean_closure_set(v___f_598_, 2, v_inst_587_);
lean_closure_set(v___f_598_, 3, v_inst_588_);
lean_closure_set(v___f_598_, 4, v_inst_589_);
lean_closure_set(v___f_598_, 5, v_inst_590_);
lean_closure_set(v___f_598_, 6, v_cls_592_);
v___f_599_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_599_, 0, v_inst_591_);
lean_closure_set(v___f_599_, 1, v_toPure_597_);
lean_closure_set(v___f_599_, 2, v_cls_592_);
lean_closure_set(v___f_599_, 3, v_toBind_595_);
v___x_600_ = lean_apply_4(v_toBind_595_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_596_, v___f_599_);
v___x_601_ = lean_apply_4(v_toBind_595_, lean_box(0), lean_box(0), v___x_600_, v___f_598_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_trace(lean_object* v_m_602_, lean_object* v_inst_603_, lean_object* v_inst_604_, lean_object* v_inst_605_, lean_object* v_inst_606_, lean_object* v_inst_607_, lean_object* v_cls_608_, lean_object* v_msg_609_){
_start:
{
lean_object* v_toApplicative_610_; lean_object* v_toBind_611_; lean_object* v_getInheritedTraceOptions_612_; lean_object* v_toPure_613_; lean_object* v___f_614_; lean_object* v___f_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v_toApplicative_610_ = lean_ctor_get(v_inst_603_, 0);
v_toBind_611_ = lean_ctor_get(v_inst_603_, 1);
lean_inc_n(v_toBind_611_, 3);
v_getInheritedTraceOptions_612_ = lean_ctor_get(v_inst_604_, 2);
lean_inc(v_getInheritedTraceOptions_612_);
v_toPure_613_ = lean_ctor_get(v_toApplicative_610_, 1);
lean_inc_n(v_toPure_613_, 2);
lean_inc(v_cls_608_);
v___f_614_ = lean_alloc_closure((void*)(l_Lean_trace___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_614_, 0, v_toPure_613_);
lean_closure_set(v___f_614_, 1, v_msg_609_);
lean_closure_set(v___f_614_, 2, v_inst_603_);
lean_closure_set(v___f_614_, 3, v_inst_604_);
lean_closure_set(v___f_614_, 4, v_inst_605_);
lean_closure_set(v___f_614_, 5, v_inst_606_);
lean_closure_set(v___f_614_, 6, v_cls_608_);
v___f_615_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_615_, 0, v_inst_607_);
lean_closure_set(v___f_615_, 1, v_toPure_613_);
lean_closure_set(v___f_615_, 2, v_cls_608_);
lean_closure_set(v___f_615_, 3, v_toBind_611_);
v___x_616_ = lean_apply_4(v_toBind_611_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_612_, v___f_615_);
v___x_617_ = lean_apply_4(v_toBind_611_, lean_box(0), lean_box(0), v___x_616_, v___f_614_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__0(lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_inst_620_, lean_object* v_inst_621_, lean_object* v_cls_622_, lean_object* v_msg_623_){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l_Lean_addTrace___redArg(v_inst_618_, v_inst_619_, v_inst_620_, v_inst_621_, v_cls_622_, v_msg_623_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__1(lean_object* v_toPure_625_, lean_object* v_toBind_626_, lean_object* v_mkMsg_627_, lean_object* v___f_628_, uint8_t v_____do__lift_629_){
_start:
{
if (v_____do__lift_629_ == 0)
{
lean_object* v___x_630_; lean_object* v___x_631_; 
lean_dec(v___f_628_);
lean_dec(v_mkMsg_627_);
lean_dec(v_toBind_626_);
v___x_630_ = lean_box(0);
v___x_631_ = lean_apply_2(v_toPure_625_, lean_box(0), v___x_630_);
return v___x_631_;
}
else
{
lean_object* v___x_632_; 
lean_dec(v_toPure_625_);
v___x_632_ = lean_apply_4(v_toBind_626_, lean_box(0), lean_box(0), v_mkMsg_627_, v___f_628_);
return v___x_632_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__1___boxed(lean_object* v_toPure_633_, lean_object* v_toBind_634_, lean_object* v_mkMsg_635_, lean_object* v___f_636_, lean_object* v_____do__lift_637_){
_start:
{
uint8_t v_____do__lift_132__boxed_638_; lean_object* v_res_639_; 
v_____do__lift_132__boxed_638_ = lean_unbox(v_____do__lift_637_);
v_res_639_ = l_Lean_traceM___redArg___lam__1(v_toPure_633_, v_toBind_634_, v_mkMsg_635_, v___f_636_, v_____do__lift_132__boxed_638_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg(lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_inst_643_, lean_object* v_inst_644_, lean_object* v_cls_645_, lean_object* v_mkMsg_646_){
_start:
{
lean_object* v_toApplicative_647_; lean_object* v_toBind_648_; lean_object* v_getInheritedTraceOptions_649_; lean_object* v_toPure_650_; lean_object* v___f_651_; lean_object* v___f_652_; lean_object* v___f_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v_toApplicative_647_ = lean_ctor_get(v_inst_640_, 0);
v_toBind_648_ = lean_ctor_get(v_inst_640_, 1);
lean_inc_n(v_toBind_648_, 4);
v_getInheritedTraceOptions_649_ = lean_ctor_get(v_inst_641_, 2);
lean_inc(v_getInheritedTraceOptions_649_);
v_toPure_650_ = lean_ctor_get(v_toApplicative_647_, 1);
lean_inc_n(v_toPure_650_, 2);
lean_inc(v_cls_645_);
v___f_651_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__0), 6, 5);
lean_closure_set(v___f_651_, 0, v_inst_640_);
lean_closure_set(v___f_651_, 1, v_inst_641_);
lean_closure_set(v___f_651_, 2, v_inst_642_);
lean_closure_set(v___f_651_, 3, v_inst_643_);
lean_closure_set(v___f_651_, 4, v_cls_645_);
v___f_652_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_652_, 0, v_toPure_650_);
lean_closure_set(v___f_652_, 1, v_toBind_648_);
lean_closure_set(v___f_652_, 2, v_mkMsg_646_);
lean_closure_set(v___f_652_, 3, v___f_651_);
v___f_653_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_653_, 0, v_inst_644_);
lean_closure_set(v___f_653_, 1, v_toPure_650_);
lean_closure_set(v___f_653_, 2, v_cls_645_);
lean_closure_set(v___f_653_, 3, v_toBind_648_);
v___x_654_ = lean_apply_4(v_toBind_648_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_649_, v___f_653_);
v___x_655_ = lean_apply_4(v_toBind_648_, lean_box(0), lean_box(0), v___x_654_, v___f_652_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM(lean_object* v_m_656_, lean_object* v_inst_657_, lean_object* v_inst_658_, lean_object* v_inst_659_, lean_object* v_inst_660_, lean_object* v_inst_661_, lean_object* v_cls_662_, lean_object* v_mkMsg_663_){
_start:
{
lean_object* v_toApplicative_664_; lean_object* v_toBind_665_; lean_object* v_getInheritedTraceOptions_666_; lean_object* v_toPure_667_; lean_object* v___f_668_; lean_object* v___f_669_; lean_object* v___f_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v_toApplicative_664_ = lean_ctor_get(v_inst_657_, 0);
v_toBind_665_ = lean_ctor_get(v_inst_657_, 1);
lean_inc_n(v_toBind_665_, 4);
v_getInheritedTraceOptions_666_ = lean_ctor_get(v_inst_658_, 2);
lean_inc(v_getInheritedTraceOptions_666_);
v_toPure_667_ = lean_ctor_get(v_toApplicative_664_, 1);
lean_inc_n(v_toPure_667_, 2);
lean_inc(v_cls_662_);
v___f_668_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__0), 6, 5);
lean_closure_set(v___f_668_, 0, v_inst_657_);
lean_closure_set(v___f_668_, 1, v_inst_658_);
lean_closure_set(v___f_668_, 2, v_inst_659_);
lean_closure_set(v___f_668_, 3, v_inst_660_);
lean_closure_set(v___f_668_, 4, v_cls_662_);
v___f_669_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_669_, 0, v_toPure_667_);
lean_closure_set(v___f_669_, 1, v_toBind_665_);
lean_closure_set(v___f_669_, 2, v_mkMsg_663_);
lean_closure_set(v___f_669_, 3, v___f_668_);
v___f_670_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_670_, 0, v_inst_661_);
lean_closure_set(v___f_670_, 1, v_toPure_667_);
lean_closure_set(v___f_670_, 2, v_cls_662_);
lean_closure_set(v___f_670_, 3, v_toBind_665_);
v___x_671_ = lean_apply_4(v_toBind_665_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_666_, v___f_670_);
v___x_672_ = lean_apply_4(v_toBind_665_, lean_box(0), lean_box(0), v___x_671_, v___f_669_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1(lean_object* v_x_673_){
_start:
{
lean_object* v_msg_674_; 
v_msg_674_ = lean_ctor_get(v_x_673_, 1);
lean_inc_ref(v_msg_674_);
return v_msg_674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1___boxed(lean_object* v_x_675_){
_start:
{
lean_object* v_res_676_; 
v_res_676_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1(v_x_675_);
lean_dec_ref(v_x_675_);
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__0(lean_object* v_ref_677_, lean_object* v_msg_678_, lean_object* v_oldTraces_679_, lean_object* v_s_680_){
_start:
{
uint64_t v_tid_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_690_; 
v_tid_681_ = lean_ctor_get_uint64(v_s_680_, sizeof(void*)*1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_s_680_);
if (v_isSharedCheck_690_ == 0)
{
lean_object* v_unused_691_; 
v_unused_691_ = lean_ctor_get(v_s_680_, 0);
lean_dec(v_unused_691_);
v___x_683_ = v_s_680_;
v_isShared_684_ = v_isSharedCheck_690_;
goto v_resetjp_682_;
}
else
{
lean_dec(v_s_680_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_690_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v_ref_677_);
lean_ctor_set(v___x_685_, 1, v_msg_678_);
v___x_686_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_679_, v___x_685_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 0, v___x_686_);
v___x_688_ = v___x_683_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v___x_686_);
lean_ctor_set_uint64(v_reuseFailAlloc_689_, sizeof(void*)*1, v_tid_681_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__2(lean_object* v_ref_692_, lean_object* v_oldTraces_693_, lean_object* v_modifyTraceState_694_, lean_object* v_msg_695_){
_start:
{
lean_object* v___f_696_; lean_object* v___x_697_; 
v___f_696_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__0), 4, 3);
lean_closure_set(v___f_696_, 0, v_ref_692_);
lean_closure_set(v___f_696_, 1, v_msg_695_);
lean_closure_set(v___f_696_, 2, v_oldTraces_693_);
v___x_697_ = lean_apply_1(v_modifyTraceState_694_, v___f_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3(lean_object* v___f_717_, lean_object* v_data_718_, lean_object* v_msg_719_, lean_object* v_inst_720_, lean_object* v_toBind_721_, lean_object* v___f_722_, lean_object* v_____do__lift_723_){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; size_t v_sz_726_; size_t v___x_727_; lean_object* v___x_728_; lean_object* v_msg_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_724_ = l_Lean_PersistentArray_toArray___redArg(v_____do__lift_723_);
v___x_725_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9));
v_sz_726_ = lean_array_size(v___x_724_);
v___x_727_ = ((size_t)0ULL);
v___x_728_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_725_, v___f_717_, v_sz_726_, v___x_727_, v___x_724_);
v_msg_729_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_729_, 0, v_data_718_);
lean_ctor_set(v_msg_729_, 1, v_msg_719_);
lean_ctor_set(v_msg_729_, 2, v___x_728_);
v___x_730_ = lean_apply_1(v_inst_720_, v_msg_729_);
v___x_731_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_730_, v___f_722_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___boxed(lean_object* v___f_732_, lean_object* v_data_733_, lean_object* v_msg_734_, lean_object* v_inst_735_, lean_object* v_toBind_736_, lean_object* v___f_737_, lean_object* v_____do__lift_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3(v___f_732_, v_data_733_, v_msg_734_, v_inst_735_, v_toBind_736_, v___f_737_, v_____do__lift_738_);
lean_dec_ref(v_____do__lift_738_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4(lean_object* v_ref_740_, lean_object* v_withRef_741_, lean_object* v___x_742_, lean_object* v_oldRef_743_){
_start:
{
lean_object* v_ref_744_; lean_object* v___x_745_; 
v_ref_744_ = l_Lean_replaceRef(v_ref_740_, v_oldRef_743_);
v___x_745_ = lean_apply_3(v_withRef_741_, lean_box(0), v_ref_744_, v___x_742_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed(lean_object* v_ref_746_, lean_object* v_withRef_747_, lean_object* v___x_748_, lean_object* v_oldRef_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4(v_ref_746_, v_withRef_747_, v___x_748_, v_oldRef_749_);
lean_dec(v_oldRef_749_);
lean_dec(v_ref_746_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(lean_object* v_inst_752_, lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_inst_755_, lean_object* v_oldTraces_756_, lean_object* v_data_757_, lean_object* v_ref_758_, lean_object* v_msg_759_){
_start:
{
lean_object* v_toApplicative_760_; lean_object* v_toBind_761_; lean_object* v_modifyTraceState_762_; lean_object* v_getTraceState_763_; lean_object* v_toPure_764_; lean_object* v_getRef_765_; lean_object* v_withRef_766_; lean_object* v___f_767_; lean_object* v___x_768_; lean_object* v___f_769_; lean_object* v___f_770_; lean_object* v___f_771_; lean_object* v___x_772_; lean_object* v___f_773_; lean_object* v___x_774_; 
v_toApplicative_760_ = lean_ctor_get(v_inst_752_, 0);
lean_inc_ref(v_toApplicative_760_);
v_toBind_761_ = lean_ctor_get(v_inst_752_, 1);
lean_inc_n(v_toBind_761_, 4);
lean_dec_ref(v_inst_752_);
v_modifyTraceState_762_ = lean_ctor_get(v_inst_753_, 0);
lean_inc(v_modifyTraceState_762_);
v_getTraceState_763_ = lean_ctor_get(v_inst_753_, 1);
lean_inc(v_getTraceState_763_);
lean_dec_ref(v_inst_753_);
v_toPure_764_ = lean_ctor_get(v_toApplicative_760_, 1);
lean_inc(v_toPure_764_);
lean_dec_ref(v_toApplicative_760_);
v_getRef_765_ = lean_ctor_get(v_inst_754_, 0);
lean_inc(v_getRef_765_);
v_withRef_766_ = lean_ctor_get(v_inst_754_, 1);
lean_inc(v_withRef_766_);
lean_dec_ref(v_inst_754_);
v___f_767_ = lean_alloc_closure((void*)(l_Lean_getTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_767_, 0, v_toPure_764_);
v___x_768_ = lean_apply_4(v_toBind_761_, lean_box(0), lean_box(0), v_getTraceState_763_, v___f_767_);
v___f_769_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___closed__0));
lean_inc(v_ref_758_);
v___f_770_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__2), 4, 3);
lean_closure_set(v___f_770_, 0, v_ref_758_);
lean_closure_set(v___f_770_, 1, v_oldTraces_756_);
lean_closure_set(v___f_770_, 2, v_modifyTraceState_762_);
v___f_771_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_771_, 0, v___f_769_);
lean_closure_set(v___f_771_, 1, v_data_757_);
lean_closure_set(v___f_771_, 2, v_msg_759_);
lean_closure_set(v___f_771_, 3, v_inst_755_);
lean_closure_set(v___f_771_, 4, v_toBind_761_);
lean_closure_set(v___f_771_, 5, v___f_770_);
v___x_772_ = lean_apply_4(v_toBind_761_, lean_box(0), lean_box(0), v___x_768_, v___f_771_);
v___f_773_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_773_, 0, v_ref_758_);
lean_closure_set(v___f_773_, 1, v_withRef_766_);
lean_closure_set(v___f_773_, 2, v___x_772_);
v___x_774_ = lean_apply_4(v_toBind_761_, lean_box(0), lean_box(0), v_getRef_765_, v___f_773_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode(lean_object* v_m_775_, lean_object* v_inst_776_, lean_object* v_inst_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_oldTraces_780_, lean_object* v_data_781_, lean_object* v_ref_782_, lean_object* v_msg_783_){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_776_, v_inst_777_, v_inst_778_, v_inst_779_, v_oldTraces_780_, v_data_781_, v_ref_782_, v_msg_783_);
return v___x_784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(lean_object* v_name_785_, lean_object* v_decl_786_, lean_object* v_ref_787_){
_start:
{
lean_object* v_defValue_789_; lean_object* v_descr_790_; lean_object* v_deprecation_x3f_791_; lean_object* v___x_792_; uint8_t v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v_defValue_789_ = lean_ctor_get(v_decl_786_, 0);
v_descr_790_ = lean_ctor_get(v_decl_786_, 1);
v_deprecation_x3f_791_ = lean_ctor_get(v_decl_786_, 2);
v___x_792_ = lean_alloc_ctor(1, 0, 1);
v___x_793_ = lean_unbox(v_defValue_789_);
lean_ctor_set_uint8(v___x_792_, 0, v___x_793_);
lean_inc(v_deprecation_x3f_791_);
lean_inc_ref(v_descr_790_);
lean_inc_n(v_name_785_, 2);
v___x_794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_794_, 0, v_name_785_);
lean_ctor_set(v___x_794_, 1, v_ref_787_);
lean_ctor_set(v___x_794_, 2, v___x_792_);
lean_ctor_set(v___x_794_, 3, v_descr_790_);
lean_ctor_set(v___x_794_, 4, v_deprecation_x3f_791_);
v___x_795_ = lean_register_option(v_name_785_, v___x_794_);
if (lean_ptr_tag(v___x_795_) == 0)
{
lean_object* v___x_796_; uint8_t v_tag_797_; 
lean_dec_ref_known(v___x_795_, 1);
lean_inc(v_defValue_789_);
v___x_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_796_, 0, v_name_785_);
lean_ctor_set(v___x_796_, 1, v_defValue_789_);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
else
{
lean_object* v_a_798_; uint8_t v_tag_799_; 
lean_dec(v_name_785_);
v_a_798_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_a_798_);
lean_dec_ref_known(v___x_795_, 1);
v_tag_799_ = 1;
struct lean_results_1 _res = {v_a_798_, v_tag_799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_800_, lean_object* v_decl_801_, lean_object* v_ref_802_, lean_object* v_a_803_){
_start:
{
lean_object* v_res_804_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v_name_800_, v_decl_801_, v_ref_802_);
v_res_804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_804_, 0, _res.v0);
}
lean_dec_ref(v_decl_801_);
return v_res_804_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_820_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_821_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_822_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_820_, v___x_821_, v___x_822_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4____boxed(lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_();
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(lean_object* v_name_827_, lean_object* v_decl_828_, lean_object* v_ref_829_){
_start:
{
lean_object* v_defValue_831_; lean_object* v_descr_832_; lean_object* v_deprecation_x3f_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_defValue_831_ = lean_ctor_get(v_decl_828_, 0);
v_descr_832_ = lean_ctor_get(v_decl_828_, 1);
v_deprecation_x3f_833_ = lean_ctor_get(v_decl_828_, 2);
lean_inc(v_defValue_831_);
v___x_834_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_834_, 0, v_defValue_831_);
lean_inc(v_deprecation_x3f_833_);
lean_inc_ref(v_descr_832_);
lean_inc_n(v_name_827_, 2);
v___x_835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_835_, 0, v_name_827_);
lean_ctor_set(v___x_835_, 1, v_ref_829_);
lean_ctor_set(v___x_835_, 2, v___x_834_);
lean_ctor_set(v___x_835_, 3, v_descr_832_);
lean_ctor_set(v___x_835_, 4, v_deprecation_x3f_833_);
v___x_836_ = lean_register_option(v_name_827_, v___x_835_);
if (lean_ptr_tag(v___x_836_) == 0)
{
lean_object* v___x_837_; uint8_t v_tag_838_; 
lean_dec_ref_known(v___x_836_, 1);
lean_inc(v_defValue_831_);
v___x_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_837_, 0, v_name_827_);
lean_ctor_set(v___x_837_, 1, v_defValue_831_);
v_tag_838_ = 0;
struct lean_results_1 _res = {v___x_837_, v_tag_838_};
return _res;
}
else
{
lean_object* v_a_839_; uint8_t v_tag_840_; 
lean_dec(v_name_827_);
v_a_839_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_836_, 1);
v_tag_840_ = 1;
struct lean_results_1 _res = {v_a_839_, v_tag_840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_841_, lean_object* v_decl_842_, lean_object* v_ref_843_, lean_object* v_a_844_){
_start:
{
lean_object* v_res_845_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(v_name_841_, v_decl_842_, v_ref_843_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec_ref(v_decl_842_);
return v_res_845_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_862_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_863_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_864_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(v___x_862_, v___x_863_, v___x_864_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4____boxed(lean_object* v_a_867_){
_start:
{
lean_object* v_res_868_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_();
v_res_868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_868_, 0, _res.v0);
}
return v_res_868_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_886_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_887_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_888_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_886_, v___x_887_, v___x_888_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4____boxed(lean_object* v_a_891_){
_start:
{
lean_object* v_res_892_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_();
v_res_892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_892_, 0, _res.v0);
}
return v_res_892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(lean_object* v_name_893_, lean_object* v_decl_894_, lean_object* v_ref_895_){
_start:
{
lean_object* v_defValue_897_; lean_object* v_descr_898_; lean_object* v_deprecation_x3f_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v_defValue_897_ = lean_ctor_get(v_decl_894_, 0);
v_descr_898_ = lean_ctor_get(v_decl_894_, 1);
v_deprecation_x3f_899_ = lean_ctor_get(v_decl_894_, 2);
lean_inc(v_defValue_897_);
v___x_900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_900_, 0, v_defValue_897_);
lean_inc(v_deprecation_x3f_899_);
lean_inc_ref(v_descr_898_);
lean_inc_n(v_name_893_, 2);
v___x_901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_901_, 0, v_name_893_);
lean_ctor_set(v___x_901_, 1, v_ref_895_);
lean_ctor_set(v___x_901_, 2, v___x_900_);
lean_ctor_set(v___x_901_, 3, v_descr_898_);
lean_ctor_set(v___x_901_, 4, v_deprecation_x3f_899_);
v___x_902_ = lean_register_option(v_name_893_, v___x_901_);
if (lean_ptr_tag(v___x_902_) == 0)
{
lean_object* v___x_903_; uint8_t v_tag_904_; 
lean_dec_ref_known(v___x_902_, 1);
lean_inc(v_defValue_897_);
v___x_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_903_, 0, v_name_893_);
lean_ctor_set(v___x_903_, 1, v_defValue_897_);
v_tag_904_ = 0;
struct lean_results_1 _res = {v___x_903_, v_tag_904_};
return _res;
}
else
{
lean_object* v_a_905_; uint8_t v_tag_906_; 
lean_dec(v_name_893_);
v_a_905_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_a_905_);
lean_dec_ref_known(v___x_902_, 1);
v_tag_906_ = 1;
struct lean_results_1 _res = {v_a_905_, v_tag_906_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_907_, lean_object* v_decl_908_, lean_object* v_ref_909_, lean_object* v_a_910_){
_start:
{
lean_object* v_res_911_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(v_name_907_, v_decl_908_, v_ref_909_);
v_res_911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_911_, 0, _res.v0);
}
lean_dec_ref(v_decl_908_);
return v_res_911_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_928_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_929_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_930_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(v___x_928_, v___x_929_, v___x_930_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4____boxed(lean_object* v_a_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_();
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
return v_res_934_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_952_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_953_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_954_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_952_, v___x_953_, v___x_954_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4____boxed(lean_object* v_a_957_){
_start:
{
lean_object* v_res_958_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_();
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
return v_res_958_;
}
}
LEAN_EXPORT uint8_t l_Lean_trace_profiler_isExporting(lean_object* v_opts_959_){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_960_ = l_Lean_KVMap_instValueBool;
v___x_961_ = l_Lean_KVMap_instValueString;
v___x_962_ = l_Lean_trace_profiler_output;
v___x_963_ = l_Lean_Option_get_x3f___redArg(v___x_961_, v_opts_959_, v___x_962_);
if (!lean_is_scalar(v___x_963_))
{
uint8_t v___x_967_; 
lean_dec_ref_known(v___x_963_, 1);
v___x_967_ = 1;
return v___x_967_;
}
else
{
lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; 
v___x_964_ = l_Lean_trace_profiler_serve;
v___x_965_ = l_Lean_Option_get___redArg(v___x_960_, v_opts_959_, v___x_964_);
v___x_966_ = lean_unbox(v___x_965_);
lean_dec(v___x_965_);
return v___x_966_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace_profiler_isExporting___boxed(lean_object* v_opts_968_){
_start:
{
uint8_t v_res_969_; lean_object* v_r_970_; 
v_res_969_ = l_Lean_trace_profiler_isExporting(v_opts_968_);
lean_dec_ref(v_opts_968_);
v_r_970_ = lean_box(v_res_969_);
return v_r_970_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_990_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_991_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_992_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_990_, v___x_991_, v___x_992_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4____boxed(lean_object* v_a_995_){
_start:
{
lean_object* v_res_996_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_();
v_res_996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_996_, 0, _res.v0);
}
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(lean_object* v_start_997_, lean_object* v_a_998_, lean_object* v_toPure_999_, lean_object* v_stop_1000_){
_start:
{
double v___x_1001_; double v___x_1002_; double v___x_1003_; double v___x_1004_; double v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1001_ = lean_float_of_nat(v_start_997_);
v___x_1002_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1003_ = lean_float_div(v___x_1001_, v___x_1002_);
v___x_1004_ = lean_float_of_nat(v_stop_1000_);
v___x_1005_ = lean_float_div(v___x_1004_, v___x_1002_);
v___x_1006_ = lean_box_float(v___x_1003_);
v___x_1007_ = lean_box_float(v___x_1005_);
v___x_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1006_);
lean_ctor_set(v___x_1008_, 1, v___x_1007_);
v___x_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1009_, 0, v_a_998_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = lean_apply_2(v_toPure_999_, lean_box(0), v___x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed(lean_object* v_start_1011_, lean_object* v_a_1012_, lean_object* v_toPure_1013_, lean_object* v_stop_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(v_start_1011_, v_a_1012_, v_toPure_1013_, v_stop_1014_);
lean_dec(v_stop_1014_);
lean_dec(v_start_1011_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1(lean_object* v_start_1016_, lean_object* v_toPure_1017_, lean_object* v_toBind_1018_, lean_object* v___x_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v___f_1021_; lean_object* v___x_1022_; 
v___f_1021_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1021_, 0, v_start_1016_);
lean_closure_set(v___f_1021_, 1, v_a_1020_);
lean_closure_set(v___f_1021_, 2, v_toPure_1017_);
v___x_1022_ = lean_apply_4(v_toBind_1018_, lean_box(0), lean_box(0), v___x_1019_, v___f_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2(lean_object* v_toPure_1023_, lean_object* v_toBind_1024_, lean_object* v___x_1025_, lean_object* v_act_1026_, lean_object* v_start_1027_){
_start:
{
lean_object* v___f_1028_; lean_object* v___x_1029_; 
lean_inc(v_toBind_1024_);
v___f_1028_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1028_, 0, v_start_1027_);
lean_closure_set(v___f_1028_, 1, v_toPure_1023_);
lean_closure_set(v___f_1028_, 2, v_toBind_1024_);
lean_closure_set(v___f_1028_, 3, v___x_1025_);
v___x_1029_ = lean_apply_4(v_toBind_1024_, lean_box(0), lean_box(0), v_act_1026_, v___f_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(lean_object* v_start_1030_, lean_object* v_a_1031_, lean_object* v_toPure_1032_, lean_object* v_stop_1033_){
_start:
{
double v___x_1034_; double v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1034_ = lean_float_of_nat(v_start_1030_);
v___x_1035_ = lean_float_of_nat(v_stop_1033_);
v___x_1036_ = lean_box_float(v___x_1034_);
v___x_1037_ = lean_box_float(v___x_1035_);
v___x_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1036_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
v___x_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1039_, 0, v_a_1031_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = lean_apply_2(v_toPure_1032_, lean_box(0), v___x_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed(lean_object* v_start_1041_, lean_object* v_a_1042_, lean_object* v_toPure_1043_, lean_object* v_stop_1044_){
_start:
{
lean_object* v_res_1045_; 
v_res_1045_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(v_start_1041_, v_a_1042_, v_toPure_1043_, v_stop_1044_);
lean_dec(v_stop_1044_);
lean_dec(v_start_1041_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4(lean_object* v_start_1046_, lean_object* v_toPure_1047_, lean_object* v_toBind_1048_, lean_object* v___x_1049_, lean_object* v_a_1050_){
_start:
{
lean_object* v___f_1051_; lean_object* v___x_1052_; 
v___f_1051_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1051_, 0, v_start_1046_);
lean_closure_set(v___f_1051_, 1, v_a_1050_);
lean_closure_set(v___f_1051_, 2, v_toPure_1047_);
v___x_1052_ = lean_apply_4(v_toBind_1048_, lean_box(0), lean_box(0), v___x_1049_, v___f_1051_);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5(lean_object* v_toPure_1053_, lean_object* v_toBind_1054_, lean_object* v___x_1055_, lean_object* v_act_1056_, lean_object* v_start_1057_){
_start:
{
lean_object* v___f_1058_; lean_object* v___x_1059_; 
lean_inc(v_toBind_1054_);
v___f_1058_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1058_, 0, v_start_1057_);
lean_closure_set(v___f_1058_, 1, v_toPure_1053_);
lean_closure_set(v___f_1058_, 2, v_toBind_1054_);
lean_closure_set(v___f_1058_, 3, v___x_1055_);
v___x_1059_ = lean_apply_4(v_toBind_1054_, lean_box(0), lean_box(0), v_act_1056_, v___f_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(lean_object* v_inst_1062_, lean_object* v_inst_1063_, lean_object* v_opts_1064_, lean_object* v_act_1065_){
_start:
{
lean_object* v___x_1066_; lean_object* v_toApplicative_1067_; lean_object* v_toBind_1068_; lean_object* v_toPure_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1066_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1067_ = lean_ctor_get(v_inst_1062_, 0);
lean_inc_ref(v_toApplicative_1067_);
v_toBind_1068_ = lean_ctor_get(v_inst_1062_, 1);
lean_inc(v_toBind_1068_);
lean_dec_ref(v_inst_1062_);
v_toPure_1069_ = lean_ctor_get(v_toApplicative_1067_, 1);
lean_inc(v_toPure_1069_);
lean_dec_ref(v_toApplicative_1067_);
v___x_1070_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1071_ = l_Lean_Option_get___redArg(v___x_1066_, v_opts_1064_, v___x_1070_);
v___x_1072_ = lean_unbox(v___x_1071_);
lean_dec(v___x_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___f_1075_; lean_object* v___x_1076_; 
v___x_1073_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1074_ = lean_apply_2(v_inst_1063_, lean_box(0), v___x_1073_);
lean_inc(v___x_1074_);
lean_inc(v_toBind_1068_);
v___f_1075_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1075_, 0, v_toPure_1069_);
lean_closure_set(v___f_1075_, 1, v_toBind_1068_);
lean_closure_set(v___f_1075_, 2, v___x_1074_);
lean_closure_set(v___f_1075_, 3, v_act_1065_);
v___x_1076_ = lean_apply_4(v_toBind_1068_, lean_box(0), lean_box(0), v___x_1074_, v___f_1075_);
return v___x_1076_;
}
else
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___f_1079_; lean_object* v___x_1080_; 
v___x_1077_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1078_ = lean_apply_2(v_inst_1063_, lean_box(0), v___x_1077_);
lean_inc(v___x_1078_);
lean_inc(v_toBind_1068_);
v___f_1079_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1079_, 0, v_toPure_1069_);
lean_closure_set(v___f_1079_, 1, v_toBind_1068_);
lean_closure_set(v___f_1079_, 2, v___x_1078_);
lean_closure_set(v___f_1079_, 3, v_act_1065_);
v___x_1080_ = lean_apply_4(v_toBind_1068_, lean_box(0), lean_box(0), v___x_1078_, v___f_1079_);
return v___x_1080_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___boxed(lean_object* v_inst_1081_, lean_object* v_inst_1082_, lean_object* v_opts_1083_, lean_object* v_act_1084_){
_start:
{
lean_object* v_res_1085_; 
v_res_1085_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(v_inst_1081_, v_inst_1082_, v_opts_1083_, v_act_1084_);
lean_dec_ref(v_opts_1083_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop(lean_object* v_00_u03b1_1086_, lean_object* v_m_1087_, lean_object* v_inst_1088_, lean_object* v_inst_1089_, lean_object* v_opts_1090_, lean_object* v_act_1091_){
_start:
{
lean_object* v___x_1092_; lean_object* v_toApplicative_1093_; lean_object* v_toBind_1094_; lean_object* v_toPure_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; uint8_t v___x_1098_; 
v___x_1092_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1093_ = lean_ctor_get(v_inst_1088_, 0);
lean_inc_ref(v_toApplicative_1093_);
v_toBind_1094_ = lean_ctor_get(v_inst_1088_, 1);
lean_inc(v_toBind_1094_);
lean_dec_ref(v_inst_1088_);
v_toPure_1095_ = lean_ctor_get(v_toApplicative_1093_, 1);
lean_inc(v_toPure_1095_);
lean_dec_ref(v_toApplicative_1093_);
v___x_1096_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1097_ = l_Lean_Option_get___redArg(v___x_1092_, v_opts_1090_, v___x_1096_);
v___x_1098_ = lean_unbox(v___x_1097_);
lean_dec(v___x_1097_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___f_1101_; lean_object* v___x_1102_; 
v___x_1099_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1100_ = lean_apply_2(v_inst_1089_, lean_box(0), v___x_1099_);
lean_inc(v___x_1100_);
lean_inc(v_toBind_1094_);
v___f_1101_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1101_, 0, v_toPure_1095_);
lean_closure_set(v___f_1101_, 1, v_toBind_1094_);
lean_closure_set(v___f_1101_, 2, v___x_1100_);
lean_closure_set(v___f_1101_, 3, v_act_1091_);
v___x_1102_ = lean_apply_4(v_toBind_1094_, lean_box(0), lean_box(0), v___x_1100_, v___f_1101_);
return v___x_1102_;
}
else
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___f_1105_; lean_object* v___x_1106_; 
v___x_1103_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1104_ = lean_apply_2(v_inst_1089_, lean_box(0), v___x_1103_);
lean_inc(v___x_1104_);
lean_inc(v_toBind_1094_);
v___f_1105_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1105_, 0, v_toPure_1095_);
lean_closure_set(v___f_1105_, 1, v_toBind_1094_);
lean_closure_set(v___f_1105_, 2, v___x_1104_);
lean_closure_set(v___f_1105_, 3, v_act_1091_);
v___x_1106_ = lean_apply_4(v_toBind_1094_, lean_box(0), lean_box(0), v___x_1104_, v___f_1105_);
return v___x_1106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___boxed(lean_object* v_00_u03b1_1107_, lean_object* v_m_1108_, lean_object* v_inst_1109_, lean_object* v_inst_1110_, lean_object* v_opts_1111_, lean_object* v_act_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = l___private_Lean_Util_Trace_0__Lean_withStartStop(v_00_u03b1_1107_, v_m_1108_, v_inst_1109_, v_inst_1110_, v_opts_1111_, v_act_1112_);
lean_dec_ref(v_opts_1111_);
return v_res_1113_;
}
}
LEAN_EXPORT double l_Lean_trace_profiler_threshold_unitAdjusted(lean_object* v_o_1114_){
_start:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1115_ = l_Lean_KVMap_instValueBool;
v___x_1116_ = l_Lean_KVMap_instValueNat;
v___x_1117_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1118_ = l_Lean_Option_get___redArg(v___x_1115_, v_o_1114_, v___x_1117_);
v___x_1119_ = lean_unbox(v___x_1118_);
lean_dec(v___x_1118_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___x_1121_; double v___x_1122_; double v___x_1123_; double v___x_1124_; 
v___x_1120_ = l_Lean_trace_profiler_threshold;
v___x_1121_ = l_Lean_Option_get___redArg(v___x_1116_, v_o_1114_, v___x_1120_);
v___x_1122_ = lean_float_of_nat(v___x_1121_);
lean_dec(v___x_1121_);
v___x_1123_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1124_ = lean_float_div(v___x_1122_, v___x_1123_);
return v___x_1124_;
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; double v___x_1127_; 
v___x_1125_ = l_Lean_trace_profiler_threshold;
v___x_1126_ = l_Lean_Option_get___redArg(v___x_1116_, v_o_1114_, v___x_1125_);
v___x_1127_ = lean_float_of_nat(v___x_1126_);
lean_dec(v___x_1126_);
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace_profiler_threshold_unitAdjusted___boxed(lean_object* v_o_1128_){
_start:
{
double v_res_1129_; lean_object* v_r_1130_; 
v_res_1129_ = l_Lean_trace_profiler_threshold_unitAdjusted(v_o_1128_);
lean_dec_ref(v_o_1128_);
v_r_1130_ = lean_box_float(v_res_1129_);
return v_r_1130_;
}
}
static lean_object* _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0(void){
_start:
{
lean_object* v___x_1131_; 
v___x_1131_ = l_instMonadExceptOfEIO___redArg();
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg(){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_obj_once(&l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0, &l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once, _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg___boxed(lean_object* v___dummy_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_instMonadAlwaysExceptEIO___redArg();
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO(lean_object* v_00_u03b5_1136_){
_start:
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_obj_once(&l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0, &l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once, _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT___redArg(lean_object* v_inst_1138_, lean_object* v_always_1139_){
_start:
{
lean_object* v___f_1140_; lean_object* v___f_1141_; lean_object* v___x_1142_; 
lean_inc_ref(v_always_1139_);
v___f_1140_ = lean_alloc_closure((void*)(l_StateT_instMonadExceptOf___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1140_, 0, v_always_1139_);
lean_closure_set(v___f_1140_, 1, v_inst_1138_);
v___f_1141_ = lean_alloc_closure((void*)(l_StateT_instMonadExceptOf___redArg___lam__3), 5, 1);
lean_closure_set(v___f_1141_, 0, v_always_1139_);
v___x_1142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___f_1140_);
lean_ctor_set(v___x_1142_, 1, v___f_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT(lean_object* v_m_1143_, lean_object* v_inst_1144_, lean_object* v_00_u03b5_1145_, lean_object* v_00_u03c3_1146_, lean_object* v_always_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_instMonadAlwaysExceptStateT___redArg(v_inst_1144_, v_always_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(lean_object* v_always_1149_){
_start:
{
lean_object* v___f_1150_; lean_object* v___f_1151_; lean_object* v___x_1152_; 
lean_inc_ref(v_always_1149_);
v___f_1150_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1150_, 0, v_always_1149_);
v___f_1151_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1151_, 0, v_always_1149_);
v___x_1152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1152_, 0, v___f_1150_);
lean_ctor_set(v___x_1152_, 1, v___f_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27(lean_object* v_m_1153_, lean_object* v_00_u03b5_1154_, lean_object* v_00_u03c9_1155_, lean_object* v_00_u03c3_1156_, lean_object* v_always_1157_){
_start:
{
lean_object* v___x_1158_; 
v___x_1158_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v_always_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT___redArg(lean_object* v_always_1159_){
_start:
{
lean_object* v___f_1160_; lean_object* v___f_1161_; lean_object* v___x_1162_; 
lean_inc_ref(v_always_1159_);
v___f_1160_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1160_, 0, v_always_1159_);
v___f_1161_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1161_, 0, v_always_1159_);
v___x_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___f_1160_);
lean_ctor_set(v___x_1162_, 1, v___f_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT(lean_object* v_m_1163_, lean_object* v_00_u03b5_1164_, lean_object* v_00_u03c1_1165_, lean_object* v_always_1166_){
_start:
{
lean_object* v___x_1167_; 
v___x_1167_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v_always_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT___redArg(lean_object* v_always_1168_, lean_object* v_inst_1169_, lean_object* v_inst_1170_, lean_object* v_inst_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_1169_, v_inst_1170_, v_inst_1171_, v_always_1168_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT(lean_object* v_00_u03b1_1173_, lean_object* v_m_1174_, lean_object* v_00_u03b5_1175_, lean_object* v_00_u03c9_1176_, lean_object* v_00_u03b2_1177_, lean_object* v_always_1178_, lean_object* v_inst_1179_, lean_object* v_inst_1180_, lean_object* v_inst_1181_){
_start:
{
lean_object* v___x_1182_; 
v___x_1182_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_1179_, v_inst_1180_, v_inst_1181_, v_always_1178_);
return v___x_1182_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultBool___redArg___lam__0(lean_object* v_x_1189_){
_start:
{
if (lean_ptr_tag(v_x_1189_) == 0)
{
uint8_t v___x_1190_; 
v___x_1190_ = 2;
return v___x_1190_;
}
else
{
lean_object* v_a_1191_; uint8_t v___x_1192_; 
v_a_1191_ = lean_ctor_get(v_x_1189_, 0);
v___x_1192_ = lean_unbox(v_a_1191_);
if (v___x_1192_ == 0)
{
uint8_t v___x_1193_; 
v___x_1193_ = 1;
return v___x_1193_;
}
else
{
uint8_t v___x_1194_; 
v___x_1194_ = 0;
return v___x_1194_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed(lean_object* v_x_1195_){
_start:
{
uint8_t v_res_1196_; lean_object* v_r_1197_; 
v_res_1196_ = l_Lean_instExceptToTraceResultBool___redArg___lam__0(v_x_1195_);
lean_dec_ref(v_x_1195_);
v_r_1197_ = lean_box(v_res_1196_);
return v_r_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg(){
_start:
{
lean_object* v___f_1200_; 
v___f_1200_ = ((lean_object*)(l_Lean_instExceptToTraceResultBool___redArg___closed__0));
return v___f_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___boxed(lean_object* v___dummy_1201_){
_start:
{
lean_object* v_res_1202_; 
v_res_1202_ = l_Lean_instExceptToTraceResultBool___redArg();
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool(lean_object* v_00_u03b5_1203_){
_start:
{
lean_object* v___f_1204_; 
v___f_1204_ = ((lean_object*)(l_Lean_instExceptToTraceResultBool___redArg___closed__0));
return v___f_1204_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultOption___redArg___lam__0(lean_object* v_x_1205_){
_start:
{
if (lean_ptr_tag(v_x_1205_) == 0)
{
uint8_t v___x_1206_; 
v___x_1206_ = 2;
return v___x_1206_;
}
else
{
lean_object* v_a_1207_; 
v_a_1207_ = lean_ctor_get(v_x_1205_, 0);
if (!lean_is_scalar(v_a_1207_))
{
uint8_t v___x_1209_; 
v___x_1209_ = 0;
return v___x_1209_;
}
else
{
uint8_t v___x_1208_; 
v___x_1208_ = 1;
return v___x_1208_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___lam__0___boxed(lean_object* v_x_1210_){
_start:
{
uint8_t v_res_1211_; lean_object* v_r_1212_; 
v_res_1211_ = l_Lean_instExceptToTraceResultOption___redArg___lam__0(v_x_1210_);
lean_dec_ref(v_x_1210_);
v_r_1212_ = lean_box(v_res_1211_);
return v_r_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg(){
_start:
{
lean_object* v___f_1215_; 
v___f_1215_ = ((lean_object*)(l_Lean_instExceptToTraceResultOption___redArg___closed__0));
return v___f_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___boxed(lean_object* v___dummy_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Lean_instExceptToTraceResultOption___redArg();
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption(lean_object* v_00_u03b1_1218_, lean_object* v_00_u03b5_1219_){
_start:
{
lean_object* v___f_1220_; 
v___f_1220_ = ((lean_object*)(l_Lean_instExceptToTraceResultOption___redArg___closed__0));
return v___f_1220_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultExpr___redArg___lam__0(lean_object* v_x_1221_){
_start:
{
if (lean_ptr_tag(v_x_1221_) == 0)
{
uint8_t v___x_1222_; 
v___x_1222_ = 2;
return v___x_1222_;
}
else
{
lean_object* v_a_1223_; uint8_t v___x_1224_; 
v_a_1223_ = lean_ctor_get(v_x_1221_, 0);
v___x_1224_ = l_Lean_Expr_hasSyntheticSorry(v_a_1223_);
if (v___x_1224_ == 0)
{
uint8_t v___x_1225_; 
v___x_1225_ = 0;
return v___x_1225_;
}
else
{
uint8_t v___x_1226_; 
v___x_1226_ = 1;
return v___x_1226_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed(lean_object* v_x_1227_){
_start:
{
uint8_t v_res_1228_; lean_object* v_r_1229_; 
v_res_1228_ = l_Lean_instExceptToTraceResultExpr___redArg___lam__0(v_x_1227_);
lean_dec_ref(v_x_1227_);
v_r_1229_ = lean_box(v_res_1228_);
return v_r_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg(){
_start:
{
lean_object* v___f_1232_; 
v___f_1232_ = ((lean_object*)(l_Lean_instExceptToTraceResultExpr___redArg___closed__0));
return v___f_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___boxed(lean_object* v___dummy_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l_Lean_instExceptToTraceResultExpr___redArg();
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr(lean_object* v_00_u03b5_1235_){
_start:
{
lean_object* v___f_1236_; 
v___f_1236_ = ((lean_object*)(l_Lean_instExceptToTraceResultExpr___redArg___closed__0));
return v___f_1236_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResult___redArg___lam__0(lean_object* v_x_1237_){
_start:
{
if (lean_ptr_tag(v_x_1237_) == 0)
{
uint8_t v___x_1238_; 
v___x_1238_ = 2;
return v___x_1238_;
}
else
{
uint8_t v___x_1239_; 
v___x_1239_ = 0;
return v___x_1239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___lam__0___boxed(lean_object* v_x_1240_){
_start:
{
uint8_t v_res_1241_; lean_object* v_r_1242_; 
v_res_1241_ = l_Lean_instExceptToTraceResult___redArg___lam__0(v_x_1240_);
lean_dec_ref(v_x_1240_);
v_r_1242_ = lean_box(v_res_1241_);
return v_r_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg(){
_start:
{
lean_object* v___f_1245_; 
v___f_1245_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
return v___f_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___boxed(lean_object* v___dummy_1246_){
_start:
{
lean_object* v_res_1247_; 
v_res_1247_ = l_Lean_instExceptToTraceResult___redArg();
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult(lean_object* v_00_u03b1_1248_, lean_object* v_00_u03b5_1249_){
_start:
{
lean_object* v___f_1250_; 
v___f_1250_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
return v___f_1250_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___redArg(lean_object* v_inst_1251_, lean_object* v_e_1252_){
_start:
{
lean_object* v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = lean_apply_1(v_inst_1251_, v_e_1252_);
v___x_1254_ = lean_unbox(v___x_1253_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___redArg___boxed(lean_object* v_inst_1255_, lean_object* v_e_1256_){
_start:
{
uint8_t v_res_1257_; lean_object* v_r_1258_; 
v_res_1257_ = l_Lean_Except_toTraceResult___redArg(v_inst_1255_, v_e_1256_);
v_r_1258_ = lean_box(v_res_1257_);
return v_r_1258_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult(lean_object* v_00_u03b1_1259_, lean_object* v_00_u03b5_1260_, lean_object* v_inst_1261_, lean_object* v_e_1262_){
_start:
{
lean_object* v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = lean_apply_1(v_inst_1261_, v_e_1262_);
v___x_1264_ = lean_unbox(v___x_1263_);
return v___x_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___boxed(lean_object* v_00_u03b1_1265_, lean_object* v_00_u03b5_1266_, lean_object* v_inst_1267_, lean_object* v_e_1268_){
_start:
{
uint8_t v_res_1269_; lean_object* v_r_1270_; 
v_res_1269_ = l_Lean_Except_toTraceResult(v_00_u03b1_1265_, v_00_u03b5_1266_, v_inst_1267_, v_e_1268_);
v_r_1270_ = lean_box(v_res_1269_);
return v_r_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0(lean_object* v_oldTraces_1271_, lean_object* v_s_1272_){
_start:
{
uint64_t v_tid_1273_; lean_object* v_traces_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1282_; 
v_tid_1273_ = lean_ctor_get_uint64(v_s_1272_, sizeof(void*)*1);
v_traces_1274_ = lean_ctor_get(v_s_1272_, 0);
v_isSharedCheck_1282_ = !lean_is_exclusive(v_s_1272_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1276_ = v_s_1272_;
v_isShared_1277_ = v_isSharedCheck_1282_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_traces_1274_);
lean_dec(v_s_1272_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1282_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1278_; lean_object* v___x_1280_; 
v___x_1278_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1271_, v_traces_1274_);
lean_dec_ref(v_traces_1274_);
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 0, v___x_1278_);
v___x_1280_ = v___x_1276_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v___x_1278_);
lean_ctor_set_uint64(v_reuseFailAlloc_1281_, sizeof(void*)*1, v_tid_1273_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1284_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__0));
v___x_1285_ = l_Lean_stringToMessageData(v___x_1284_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(lean_object* v_toPure_1286_, lean_object* v_x_1287_){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1288_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1);
v___x_1289_ = lean_apply_2(v_toPure_1286_, lean_box(0), v___x_1288_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed(lean_object* v_toPure_1290_, lean_object* v_x_1291_){
_start:
{
lean_object* v_res_1292_; 
v_res_1292_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(v_toPure_1290_, v_x_1291_);
lean_dec(v_x_1291_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2(lean_object* v_inst_1293_, lean_object* v___x_1294_, lean_object* v_fst_1295_, lean_object* v_____r_1296_){
_start:
{
lean_object* v___x_1297_; 
v___x_1297_ = l_MonadExcept_ofExcept___redArg(v_inst_1293_, v___x_1294_, v_fst_1295_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(lean_object* v_inst_1298_, lean_object* v_inst_1299_, lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_oldTraces_1302_, lean_object* v_ref_1303_, lean_object* v_toBind_1304_, lean_object* v___f_1305_, lean_object* v_inst_1306_, lean_object* v_fst_1307_, lean_object* v_cls_1308_, uint8_t v_collapsed_1309_, lean_object* v_tag_1310_, lean_object* v___x_1311_, double v_fst_1312_, double v_snd_1313_, lean_object* v_m_1314_){
_start:
{
lean_object* v_data_1316_; lean_object* v_result_1319_; lean_object* v___x_1320_; double v___x_1321_; lean_object* v_data_1322_; uint8_t v___x_1323_; 
v_result_1319_ = lean_apply_1(v_inst_1306_, v_fst_1307_);
v___x_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1320_, 0, v_result_1319_);
v___x_1321_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1310_);
lean_inc_ref(v___x_1320_);
lean_inc(v_cls_1308_);
v_data_1322_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1322_, 0, v_cls_1308_);
lean_ctor_set(v_data_1322_, 1, v___x_1320_);
lean_ctor_set(v_data_1322_, 2, v_tag_1310_);
lean_ctor_set_float(v_data_1322_, sizeof(void*)*3, v___x_1321_);
lean_ctor_set_float(v_data_1322_, sizeof(void*)*3 + 8, v___x_1321_);
lean_ctor_set_uint8(v_data_1322_, sizeof(void*)*3 + 16, v_collapsed_1309_);
v___x_1323_ = lean_unbox(v___x_1311_);
if (v___x_1323_ == 0)
{
lean_dec_ref_known(v___x_1320_, 1);
lean_dec_ref(v_tag_1310_);
lean_dec(v_cls_1308_);
v_data_1316_ = v_data_1322_;
goto v___jp_1315_;
}
else
{
lean_object* v_data_1324_; 
lean_dec_ref_known(v_data_1322_, 3);
v_data_1324_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1324_, 0, v_cls_1308_);
lean_ctor_set(v_data_1324_, 1, v___x_1320_);
lean_ctor_set(v_data_1324_, 2, v_tag_1310_);
lean_ctor_set_float(v_data_1324_, sizeof(void*)*3, v_fst_1312_);
lean_ctor_set_float(v_data_1324_, sizeof(void*)*3 + 8, v_snd_1313_);
lean_ctor_set_uint8(v_data_1324_, sizeof(void*)*3 + 16, v_collapsed_1309_);
v_data_1316_ = v_data_1324_;
goto v___jp_1315_;
}
v___jp_1315_:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1317_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_1298_, v_inst_1299_, v_inst_1300_, v_inst_1301_, v_oldTraces_1302_, v_data_1316_, v_ref_1303_, v_m_1314_);
v___x_1318_ = lean_apply_4(v_toBind_1304_, lean_box(0), lean_box(0), v___x_1317_, v___f_1305_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_inst_1325_ = _args[0];
lean_object* v_inst_1326_ = _args[1];
lean_object* v_inst_1327_ = _args[2];
lean_object* v_inst_1328_ = _args[3];
lean_object* v_oldTraces_1329_ = _args[4];
lean_object* v_ref_1330_ = _args[5];
lean_object* v_toBind_1331_ = _args[6];
lean_object* v___f_1332_ = _args[7];
lean_object* v_inst_1333_ = _args[8];
lean_object* v_fst_1334_ = _args[9];
lean_object* v_cls_1335_ = _args[10];
lean_object* v_collapsed_1336_ = _args[11];
lean_object* v_tag_1337_ = _args[12];
lean_object* v___x_1338_ = _args[13];
lean_object* v_fst_1339_ = _args[14];
lean_object* v_snd_1340_ = _args[15];
lean_object* v_m_1341_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1342_; double v_fst_446__boxed_1343_; double v_snd_447__boxed_1344_; lean_object* v_res_1345_; 
v_collapsed_boxed_1342_ = lean_unbox(v_collapsed_1336_);
v_fst_446__boxed_1343_ = lean_unbox_float(v_fst_1339_);
lean_dec_ref(v_fst_1339_);
v_snd_447__boxed_1344_ = lean_unbox_float(v_snd_1340_);
lean_dec_ref(v_snd_1340_);
v_res_1345_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(v_inst_1325_, v_inst_1326_, v_inst_1327_, v_inst_1328_, v_oldTraces_1329_, v_ref_1330_, v_toBind_1331_, v___f_1332_, v_inst_1333_, v_fst_1334_, v_cls_1335_, v_collapsed_boxed_1342_, v_tag_1337_, v___x_1338_, v_fst_446__boxed_1343_, v_snd_447__boxed_1344_, v_m_1341_);
lean_dec(v___x_1338_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(lean_object* v_always_1346_, lean_object* v_inst_1347_, lean_object* v_inst_1348_, lean_object* v_inst_1349_, lean_object* v_inst_1350_, lean_object* v_oldTraces_1351_, lean_object* v_toBind_1352_, lean_object* v___f_1353_, lean_object* v_inst_1354_, lean_object* v_fst_1355_, lean_object* v_cls_1356_, uint8_t v_collapsed_1357_, lean_object* v_tag_1358_, lean_object* v___x_1359_, double v_fst_1360_, double v_snd_1361_, lean_object* v_msg_1362_, lean_object* v___f_1363_, lean_object* v_ref_1364_){
_start:
{
lean_object* v_tryCatch_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___f_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v_tryCatch_1365_ = lean_ctor_get(v_always_1346_, 1);
lean_inc(v_tryCatch_1365_);
lean_dec_ref(v_always_1346_);
v___x_1366_ = lean_box(v_collapsed_1357_);
v___x_1367_ = lean_box_float(v_fst_1360_);
v___x_1368_ = lean_box_float(v_snd_1361_);
lean_inc_ref(v_fst_1355_);
lean_inc(v_toBind_1352_);
v___f_1369_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed), 17, 16);
lean_closure_set(v___f_1369_, 0, v_inst_1347_);
lean_closure_set(v___f_1369_, 1, v_inst_1348_);
lean_closure_set(v___f_1369_, 2, v_inst_1349_);
lean_closure_set(v___f_1369_, 3, v_inst_1350_);
lean_closure_set(v___f_1369_, 4, v_oldTraces_1351_);
lean_closure_set(v___f_1369_, 5, v_ref_1364_);
lean_closure_set(v___f_1369_, 6, v_toBind_1352_);
lean_closure_set(v___f_1369_, 7, v___f_1353_);
lean_closure_set(v___f_1369_, 8, v_inst_1354_);
lean_closure_set(v___f_1369_, 9, v_fst_1355_);
lean_closure_set(v___f_1369_, 10, v_cls_1356_);
lean_closure_set(v___f_1369_, 11, v___x_1366_);
lean_closure_set(v___f_1369_, 12, v_tag_1358_);
lean_closure_set(v___f_1369_, 13, v___x_1359_);
lean_closure_set(v___f_1369_, 14, v___x_1367_);
lean_closure_set(v___f_1369_, 15, v___x_1368_);
v___x_1370_ = lean_apply_1(v_msg_1362_, v_fst_1355_);
v___x_1371_ = lean_apply_3(v_tryCatch_1365_, lean_box(0), v___x_1370_, v___f_1363_);
v___x_1372_ = lean_apply_4(v_toBind_1352_, lean_box(0), lean_box(0), v___x_1371_, v___f_1369_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_always_1373_ = _args[0];
lean_object* v_inst_1374_ = _args[1];
lean_object* v_inst_1375_ = _args[2];
lean_object* v_inst_1376_ = _args[3];
lean_object* v_inst_1377_ = _args[4];
lean_object* v_oldTraces_1378_ = _args[5];
lean_object* v_toBind_1379_ = _args[6];
lean_object* v___f_1380_ = _args[7];
lean_object* v_inst_1381_ = _args[8];
lean_object* v_fst_1382_ = _args[9];
lean_object* v_cls_1383_ = _args[10];
lean_object* v_collapsed_1384_ = _args[11];
lean_object* v_tag_1385_ = _args[12];
lean_object* v___x_1386_ = _args[13];
lean_object* v_fst_1387_ = _args[14];
lean_object* v_snd_1388_ = _args[15];
lean_object* v_msg_1389_ = _args[16];
lean_object* v___f_1390_ = _args[17];
lean_object* v_ref_1391_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_1392_; double v_fst_488__boxed_1393_; double v_snd_489__boxed_1394_; lean_object* v_res_1395_; 
v_collapsed_boxed_1392_ = lean_unbox(v_collapsed_1384_);
v_fst_488__boxed_1393_ = lean_unbox_float(v_fst_1387_);
lean_dec_ref(v_fst_1387_);
v_snd_489__boxed_1394_ = lean_unbox_float(v_snd_1388_);
lean_dec_ref(v_snd_1388_);
v_res_1395_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(v_always_1373_, v_inst_1374_, v_inst_1375_, v_inst_1376_, v_inst_1377_, v_oldTraces_1378_, v_toBind_1379_, v___f_1380_, v_inst_1381_, v_fst_1382_, v_cls_1383_, v_collapsed_boxed_1392_, v_tag_1385_, v___x_1386_, v_fst_488__boxed_1393_, v_snd_489__boxed_1394_, v_msg_1389_, v___f_1390_, v_ref_1391_);
return v_res_1395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(lean_object* v_inst_1396_, lean_object* v_inst_1397_, lean_object* v_inst_1398_, lean_object* v_inst_1399_, lean_object* v_always_1400_, lean_object* v_inst_1401_, lean_object* v_cls_1402_, uint8_t v_collapsed_1403_, lean_object* v_tag_1404_, lean_object* v_opts_1405_, uint8_t v_clsEnabled_1406_, lean_object* v_oldTraces_1407_, lean_object* v_msg_1408_, lean_object* v_resStartStop_1409_){
_start:
{
lean_object* v___x_1410_; lean_object* v_toApplicative_1411_; lean_object* v_toBind_1412_; lean_object* v___x_1413_; lean_object* v_snd_1414_; lean_object* v_toPure_1415_; lean_object* v_fst_1416_; lean_object* v_fst_1417_; lean_object* v_snd_1418_; lean_object* v___f_1419_; lean_object* v___f_1420_; lean_object* v___f_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___f_1425_; uint8_t v___y_1430_; double v___y_1435_; uint8_t v___x_1440_; 
v___x_1410_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1411_ = lean_ctor_get(v_inst_1396_, 0);
v_toBind_1412_ = lean_ctor_get(v_inst_1396_, 1);
lean_inc_n(v_toBind_1412_, 2);
lean_inc_ref(v_always_1400_);
v___x_1413_ = l_instMonadExceptOfMonadExceptOf___redArg(v_always_1400_);
v_snd_1414_ = lean_ctor_get(v_resStartStop_1409_, 1);
lean_inc(v_snd_1414_);
v_toPure_1415_ = lean_ctor_get(v_toApplicative_1411_, 1);
v_fst_1416_ = lean_ctor_get(v_resStartStop_1409_, 0);
lean_inc_n(v_fst_1416_, 2);
lean_dec_ref(v_resStartStop_1409_);
v_fst_1417_ = lean_ctor_get(v_snd_1414_, 0);
lean_inc_n(v_fst_1417_, 2);
v_snd_1418_ = lean_ctor_get(v_snd_1414_, 1);
lean_inc_n(v_snd_1418_, 2);
lean_dec(v_snd_1414_);
lean_inc_ref(v_oldTraces_1407_);
v___f_1419_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1419_, 0, v_oldTraces_1407_);
lean_inc(v_toPure_1415_);
v___f_1420_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1420_, 0, v_toPure_1415_);
lean_inc_ref(v_inst_1396_);
v___f_1421_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1421_, 0, v_inst_1396_);
lean_closure_set(v___f_1421_, 1, v___x_1413_);
lean_closure_set(v___f_1421_, 2, v_fst_1416_);
v___x_1422_ = l_Lean_trace_profiler;
v___x_1423_ = l_Lean_Option_get___redArg(v___x_1410_, v_opts_1405_, v___x_1422_);
v___x_1424_ = lean_box(v_collapsed_1403_);
lean_inc(v___x_1423_);
lean_inc_ref(v___f_1421_);
lean_inc_ref(v_inst_1398_);
lean_inc_ref(v_inst_1397_);
v___f_1425_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed), 19, 18);
lean_closure_set(v___f_1425_, 0, v_always_1400_);
lean_closure_set(v___f_1425_, 1, v_inst_1396_);
lean_closure_set(v___f_1425_, 2, v_inst_1397_);
lean_closure_set(v___f_1425_, 3, v_inst_1398_);
lean_closure_set(v___f_1425_, 4, v_inst_1399_);
lean_closure_set(v___f_1425_, 5, v_oldTraces_1407_);
lean_closure_set(v___f_1425_, 6, v_toBind_1412_);
lean_closure_set(v___f_1425_, 7, v___f_1421_);
lean_closure_set(v___f_1425_, 8, v_inst_1401_);
lean_closure_set(v___f_1425_, 9, v_fst_1416_);
lean_closure_set(v___f_1425_, 10, v_cls_1402_);
lean_closure_set(v___f_1425_, 11, v___x_1424_);
lean_closure_set(v___f_1425_, 12, v_tag_1404_);
lean_closure_set(v___f_1425_, 13, v___x_1423_);
lean_closure_set(v___f_1425_, 14, v_fst_1417_);
lean_closure_set(v___f_1425_, 15, v_snd_1418_);
lean_closure_set(v___f_1425_, 16, v_msg_1408_);
lean_closure_set(v___f_1425_, 17, v___f_1420_);
v___x_1440_ = lean_unbox(v___x_1423_);
if (v___x_1440_ == 0)
{
uint8_t v___x_1441_; 
lean_dec(v_snd_1418_);
lean_dec(v_fst_1417_);
v___x_1441_ = lean_unbox(v___x_1423_);
lean_dec(v___x_1423_);
v___y_1430_ = v___x_1441_;
goto v___jp_1429_;
}
else
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; 
lean_dec(v___x_1423_);
v___x_1442_ = l_Lean_KVMap_instValueNat;
v___x_1443_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1444_ = l_Lean_Option_get___redArg(v___x_1410_, v_opts_1405_, v___x_1443_);
v___x_1445_ = lean_unbox(v___x_1444_);
lean_dec(v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; lean_object* v___x_1447_; double v___x_1448_; double v___x_1449_; double v___x_1450_; 
v___x_1446_ = l_Lean_trace_profiler_threshold;
v___x_1447_ = l_Lean_Option_get___redArg(v___x_1442_, v_opts_1405_, v___x_1446_);
v___x_1448_ = lean_float_of_nat(v___x_1447_);
lean_dec(v___x_1447_);
v___x_1449_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1450_ = lean_float_div(v___x_1448_, v___x_1449_);
v___y_1435_ = v___x_1450_;
goto v___jp_1434_;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; double v___x_1453_; 
v___x_1451_ = l_Lean_trace_profiler_threshold;
v___x_1452_ = l_Lean_Option_get___redArg(v___x_1442_, v_opts_1405_, v___x_1451_);
v___x_1453_ = lean_float_of_nat(v___x_1452_);
lean_dec(v___x_1452_);
v___y_1435_ = v___x_1453_;
goto v___jp_1434_;
}
}
v___jp_1426_:
{
lean_object* v_getRef_1427_; lean_object* v___x_1428_; 
v_getRef_1427_ = lean_ctor_get(v_inst_1398_, 0);
lean_inc(v_getRef_1427_);
lean_dec_ref(v_inst_1398_);
v___x_1428_ = lean_apply_4(v_toBind_1412_, lean_box(0), lean_box(0), v_getRef_1427_, v___f_1425_);
return v___x_1428_;
}
v___jp_1429_:
{
if (v_clsEnabled_1406_ == 0)
{
if (v___y_1430_ == 0)
{
lean_object* v_modifyTraceState_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
lean_dec_ref(v___f_1425_);
lean_dec_ref(v_inst_1398_);
v_modifyTraceState_1431_ = lean_ctor_get(v_inst_1397_, 0);
lean_inc(v_modifyTraceState_1431_);
lean_dec_ref(v_inst_1397_);
v___x_1432_ = lean_apply_1(v_modifyTraceState_1431_, v___f_1419_);
v___x_1433_ = lean_apply_4(v_toBind_1412_, lean_box(0), lean_box(0), v___x_1432_, v___f_1421_);
return v___x_1433_;
}
else
{
lean_dec_ref(v___f_1421_);
lean_dec_ref(v___f_1419_);
lean_dec_ref(v_inst_1397_);
goto v___jp_1426_;
}
}
else
{
lean_dec_ref(v___f_1421_);
lean_dec_ref(v___f_1419_);
lean_dec_ref(v_inst_1397_);
goto v___jp_1426_;
}
}
v___jp_1434_:
{
double v___x_1436_; double v___x_1437_; double v___x_1438_; uint8_t v___x_1439_; 
v___x_1436_ = lean_unbox_float(v_snd_1418_);
lean_dec(v_snd_1418_);
v___x_1437_ = lean_unbox_float(v_fst_1417_);
lean_dec(v_fst_1417_);
v___x_1438_ = lean_float_sub(v___x_1436_, v___x_1437_);
v___x_1439_ = lean_float_decLt(v___y_1435_, v___x_1438_);
v___y_1430_ = v___x_1439_;
goto v___jp_1429_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___boxed(lean_object* v_inst_1454_, lean_object* v_inst_1455_, lean_object* v_inst_1456_, lean_object* v_inst_1457_, lean_object* v_always_1458_, lean_object* v_inst_1459_, lean_object* v_cls_1460_, lean_object* v_collapsed_1461_, lean_object* v_tag_1462_, lean_object* v_opts_1463_, lean_object* v_clsEnabled_1464_, lean_object* v_oldTraces_1465_, lean_object* v_msg_1466_, lean_object* v_resStartStop_1467_){
_start:
{
uint8_t v_collapsed_boxed_1468_; uint8_t v_clsEnabled_boxed_1469_; lean_object* v_res_1470_; 
v_collapsed_boxed_1468_ = lean_unbox(v_collapsed_1461_);
v_clsEnabled_boxed_1469_ = lean_unbox(v_clsEnabled_1464_);
v_res_1470_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1454_, v_inst_1455_, v_inst_1456_, v_inst_1457_, v_always_1458_, v_inst_1459_, v_cls_1460_, v_collapsed_boxed_1468_, v_tag_1462_, v_opts_1463_, v_clsEnabled_boxed_1469_, v_oldTraces_1465_, v_msg_1466_, v_resStartStop_1467_);
lean_dec_ref(v_opts_1463_);
return v_res_1470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_object* v_00_u03b1_1471_, lean_object* v_m_1472_, lean_object* v_inst_1473_, lean_object* v_inst_1474_, lean_object* v_inst_1475_, lean_object* v_inst_1476_, lean_object* v_00_u03b5_1477_, lean_object* v_always_1478_, lean_object* v_inst_1479_, lean_object* v_cls_1480_, uint8_t v_collapsed_1481_, lean_object* v_tag_1482_, lean_object* v_opts_1483_, uint8_t v_clsEnabled_1484_, lean_object* v_oldTraces_1485_, lean_object* v_msg_1486_, lean_object* v_resStartStop_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1473_, v_inst_1474_, v_inst_1475_, v_inst_1476_, v_always_1478_, v_inst_1479_, v_cls_1480_, v_collapsed_1481_, v_tag_1482_, v_opts_1483_, v_clsEnabled_1484_, v_oldTraces_1485_, v_msg_1486_, v_resStartStop_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___boxed(lean_object** _args){
lean_object* v_00_u03b1_1489_ = _args[0];
lean_object* v_m_1490_ = _args[1];
lean_object* v_inst_1491_ = _args[2];
lean_object* v_inst_1492_ = _args[3];
lean_object* v_inst_1493_ = _args[4];
lean_object* v_inst_1494_ = _args[5];
lean_object* v_00_u03b5_1495_ = _args[6];
lean_object* v_always_1496_ = _args[7];
lean_object* v_inst_1497_ = _args[8];
lean_object* v_cls_1498_ = _args[9];
lean_object* v_collapsed_1499_ = _args[10];
lean_object* v_tag_1500_ = _args[11];
lean_object* v_opts_1501_ = _args[12];
lean_object* v_clsEnabled_1502_ = _args[13];
lean_object* v_oldTraces_1503_ = _args[14];
lean_object* v_msg_1504_ = _args[15];
lean_object* v_resStartStop_1505_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1506_; uint8_t v_clsEnabled_boxed_1507_; lean_object* v_res_1508_; 
v_collapsed_boxed_1506_ = lean_unbox(v_collapsed_1499_);
v_clsEnabled_boxed_1507_ = lean_unbox(v_clsEnabled_1502_);
v_res_1508_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(v_00_u03b1_1489_, v_m_1490_, v_inst_1491_, v_inst_1492_, v_inst_1493_, v_inst_1494_, v_00_u03b5_1495_, v_always_1496_, v_inst_1497_, v_cls_1498_, v_collapsed_boxed_1506_, v_tag_1500_, v_opts_1501_, v_clsEnabled_boxed_1507_, v_oldTraces_1503_, v_msg_1504_, v_resStartStop_1505_);
lean_dec_ref(v_opts_1501_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0(lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_inst_1512_, lean_object* v_always_1513_, lean_object* v_inst_1514_, lean_object* v_cls_1515_, uint8_t v_collapsed_1516_, lean_object* v_tag_1517_, lean_object* v_opts_1518_, uint8_t v_clsEnabled_1519_, lean_object* v_oldTraces_1520_, lean_object* v_msg_1521_, lean_object* v_resStartStop_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1509_, v_inst_1510_, v_inst_1511_, v_inst_1512_, v_always_1513_, v_inst_1514_, v_cls_1515_, v_collapsed_1516_, v_tag_1517_, v_opts_1518_, v_clsEnabled_1519_, v_oldTraces_1520_, v_msg_1521_, v_resStartStop_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0___boxed(lean_object* v_inst_1524_, lean_object* v_inst_1525_, lean_object* v_inst_1526_, lean_object* v_inst_1527_, lean_object* v_always_1528_, lean_object* v_inst_1529_, lean_object* v_cls_1530_, lean_object* v_collapsed_1531_, lean_object* v_tag_1532_, lean_object* v_opts_1533_, lean_object* v_clsEnabled_1534_, lean_object* v_oldTraces_1535_, lean_object* v_msg_1536_, lean_object* v_resStartStop_1537_){
_start:
{
uint8_t v_collapsed_boxed_1538_; uint8_t v_clsEnabled_boxed_1539_; lean_object* v_res_1540_; 
v_collapsed_boxed_1538_ = lean_unbox(v_collapsed_1531_);
v_clsEnabled_boxed_1539_ = lean_unbox(v_clsEnabled_1534_);
v_res_1540_ = l_Lean_withTraceNode___redArg___lam__0(v_inst_1524_, v_inst_1525_, v_inst_1526_, v_inst_1527_, v_always_1528_, v_inst_1529_, v_cls_1530_, v_collapsed_boxed_1538_, v_tag_1532_, v_opts_1533_, v_clsEnabled_boxed_1539_, v_oldTraces_1535_, v_msg_1536_, v_resStartStop_1537_);
lean_dec_ref(v_opts_1533_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__1(lean_object* v_toPure_1541_, lean_object* v_ex_1542_){
_start:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1543_, 0, v_ex_1542_);
v___x_1544_ = lean_apply_2(v_toPure_1541_, lean_box(0), v___x_1543_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__2(lean_object* v_toPure_1545_, lean_object* v_a_1546_){
_start:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1547_, 0, v_a_1546_);
v___x_1548_ = lean_apply_2(v_toPure_1545_, lean_box(0), v___x_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3(lean_object* v_start_1549_, lean_object* v_a_1550_, lean_object* v_toPure_1551_, lean_object* v_stop_1552_){
_start:
{
double v___x_1553_; double v___x_1554_; double v___x_1555_; double v___x_1556_; double v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1553_ = lean_float_of_nat(v_start_1549_);
v___x_1554_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1555_ = lean_float_div(v___x_1553_, v___x_1554_);
v___x_1556_ = lean_float_of_nat(v_stop_1552_);
v___x_1557_ = lean_float_div(v___x_1556_, v___x_1554_);
v___x_1558_ = lean_box_float(v___x_1555_);
v___x_1559_ = lean_box_float(v___x_1557_);
v___x_1560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___x_1558_);
lean_ctor_set(v___x_1560_, 1, v___x_1559_);
v___x_1561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1561_, 0, v_a_1550_);
lean_ctor_set(v___x_1561_, 1, v___x_1560_);
v___x_1562_ = lean_apply_2(v_toPure_1551_, lean_box(0), v___x_1561_);
return v___x_1562_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3___boxed(lean_object* v_start_1563_, lean_object* v_a_1564_, lean_object* v_toPure_1565_, lean_object* v_stop_1566_){
_start:
{
lean_object* v_res_1567_; 
v_res_1567_ = l_Lean_withTraceNode___redArg___lam__3(v_start_1563_, v_a_1564_, v_toPure_1565_, v_stop_1566_);
lean_dec(v_stop_1566_);
lean_dec(v_start_1563_);
return v_res_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__4(lean_object* v_start_1568_, lean_object* v_toPure_1569_, lean_object* v_toBind_1570_, lean_object* v___x_1571_, lean_object* v_a_1572_){
_start:
{
lean_object* v___f_1573_; lean_object* v___x_1574_; 
v___f_1573_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1573_, 0, v_start_1568_);
lean_closure_set(v___f_1573_, 1, v_a_1572_);
lean_closure_set(v___f_1573_, 2, v_toPure_1569_);
v___x_1574_ = lean_apply_4(v_toBind_1570_, lean_box(0), lean_box(0), v___x_1571_, v___f_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__5(lean_object* v_toPure_1575_, lean_object* v_toBind_1576_, lean_object* v___x_1577_, lean_object* v___x_1578_, lean_object* v_start_1579_){
_start:
{
lean_object* v___f_1580_; lean_object* v___x_1581_; 
lean_inc(v_toBind_1576_);
v___f_1580_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1580_, 0, v_start_1579_);
lean_closure_set(v___f_1580_, 1, v_toPure_1575_);
lean_closure_set(v___f_1580_, 2, v_toBind_1576_);
lean_closure_set(v___f_1580_, 3, v___x_1577_);
v___x_1581_ = lean_apply_4(v_toBind_1576_, lean_box(0), lean_box(0), v___x_1578_, v___f_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6(lean_object* v_start_1582_, lean_object* v_a_1583_, lean_object* v_toPure_1584_, lean_object* v_stop_1585_){
_start:
{
double v___x_1586_; double v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1586_ = lean_float_of_nat(v_start_1582_);
v___x_1587_ = lean_float_of_nat(v_stop_1585_);
v___x_1588_ = lean_box_float(v___x_1586_);
v___x_1589_ = lean_box_float(v___x_1587_);
v___x_1590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1588_);
lean_ctor_set(v___x_1590_, 1, v___x_1589_);
v___x_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1591_, 0, v_a_1583_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v___x_1592_ = lean_apply_2(v_toPure_1584_, lean_box(0), v___x_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6___boxed(lean_object* v_start_1593_, lean_object* v_a_1594_, lean_object* v_toPure_1595_, lean_object* v_stop_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Lean_withTraceNode___redArg___lam__6(v_start_1593_, v_a_1594_, v_toPure_1595_, v_stop_1596_);
lean_dec(v_stop_1596_);
lean_dec(v_start_1593_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__7(lean_object* v_start_1598_, lean_object* v_toPure_1599_, lean_object* v_toBind_1600_, lean_object* v___x_1601_, lean_object* v_a_1602_){
_start:
{
lean_object* v___f_1603_; lean_object* v___x_1604_; 
v___f_1603_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__6___boxed), 4, 3);
lean_closure_set(v___f_1603_, 0, v_start_1598_);
lean_closure_set(v___f_1603_, 1, v_a_1602_);
lean_closure_set(v___f_1603_, 2, v_toPure_1599_);
v___x_1604_ = lean_apply_4(v_toBind_1600_, lean_box(0), lean_box(0), v___x_1601_, v___f_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__8(lean_object* v_toPure_1605_, lean_object* v_toBind_1606_, lean_object* v___x_1607_, lean_object* v___x_1608_, lean_object* v_start_1609_){
_start:
{
lean_object* v___f_1610_; lean_object* v___x_1611_; 
lean_inc(v_toBind_1606_);
v___f_1610_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__7), 5, 4);
lean_closure_set(v___f_1610_, 0, v_start_1609_);
lean_closure_set(v___f_1610_, 1, v_toPure_1605_);
lean_closure_set(v___f_1610_, 2, v_toBind_1606_);
lean_closure_set(v___f_1610_, 3, v___x_1607_);
v___x_1611_ = lean_apply_4(v_toBind_1606_, lean_box(0), lean_box(0), v___x_1608_, v___f_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9(lean_object* v_always_1612_, lean_object* v_inst_1613_, lean_object* v_inst_1614_, lean_object* v_inst_1615_, lean_object* v_inst_1616_, lean_object* v_inst_1617_, lean_object* v_cls_1618_, uint8_t v_collapsed_1619_, lean_object* v_tag_1620_, lean_object* v_opts_1621_, uint8_t v_clsEnabled_1622_, lean_object* v_msg_1623_, lean_object* v_toPure_1624_, lean_object* v_toBind_1625_, lean_object* v_k_1626_, lean_object* v___x_1627_, lean_object* v_inst_1628_, lean_object* v_oldTraces_1629_){
_start:
{
lean_object* v_tryCatch_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___f_1633_; lean_object* v___f_1634_; lean_object* v___f_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; uint8_t v___x_1640_; 
v_tryCatch_1630_ = lean_ctor_get(v_always_1612_, 1);
lean_inc(v_tryCatch_1630_);
v___x_1631_ = lean_box(v_collapsed_1619_);
v___x_1632_ = lean_box(v_clsEnabled_1622_);
lean_inc_ref(v_opts_1621_);
v___f_1633_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__0___boxed), 14, 13);
lean_closure_set(v___f_1633_, 0, v_inst_1613_);
lean_closure_set(v___f_1633_, 1, v_inst_1614_);
lean_closure_set(v___f_1633_, 2, v_inst_1615_);
lean_closure_set(v___f_1633_, 3, v_inst_1616_);
lean_closure_set(v___f_1633_, 4, v_always_1612_);
lean_closure_set(v___f_1633_, 5, v_inst_1617_);
lean_closure_set(v___f_1633_, 6, v_cls_1618_);
lean_closure_set(v___f_1633_, 7, v___x_1631_);
lean_closure_set(v___f_1633_, 8, v_tag_1620_);
lean_closure_set(v___f_1633_, 9, v_opts_1621_);
lean_closure_set(v___f_1633_, 10, v___x_1632_);
lean_closure_set(v___f_1633_, 11, v_oldTraces_1629_);
lean_closure_set(v___f_1633_, 12, v_msg_1623_);
lean_inc_n(v_toPure_1624_, 2);
v___f_1634_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1634_, 0, v_toPure_1624_);
v___f_1635_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1635_, 0, v_toPure_1624_);
lean_inc(v_toBind_1625_);
v___x_1636_ = lean_apply_4(v_toBind_1625_, lean_box(0), lean_box(0), v_k_1626_, v___f_1635_);
v___x_1637_ = lean_apply_3(v_tryCatch_1630_, lean_box(0), v___x_1636_, v___f_1634_);
v___x_1638_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1639_ = l_Lean_Option_get___redArg(v___x_1627_, v_opts_1621_, v___x_1638_);
lean_dec_ref(v_opts_1621_);
v___x_1640_ = lean_unbox(v___x_1639_);
lean_dec(v___x_1639_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___f_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1641_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1642_ = lean_apply_2(v_inst_1628_, lean_box(0), v___x_1641_);
lean_inc(v___x_1642_);
lean_inc_n(v_toBind_1625_, 2);
v___f_1643_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1643_, 0, v_toPure_1624_);
lean_closure_set(v___f_1643_, 1, v_toBind_1625_);
lean_closure_set(v___f_1643_, 2, v___x_1642_);
lean_closure_set(v___f_1643_, 3, v___x_1637_);
v___x_1644_ = lean_apply_4(v_toBind_1625_, lean_box(0), lean_box(0), v___x_1642_, v___f_1643_);
v___x_1645_ = lean_apply_4(v_toBind_1625_, lean_box(0), lean_box(0), v___x_1644_, v___f_1633_);
return v___x_1645_;
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___f_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1646_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1647_ = lean_apply_2(v_inst_1628_, lean_box(0), v___x_1646_);
lean_inc(v___x_1647_);
lean_inc_n(v_toBind_1625_, 2);
v___f_1648_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__8), 5, 4);
lean_closure_set(v___f_1648_, 0, v_toPure_1624_);
lean_closure_set(v___f_1648_, 1, v_toBind_1625_);
lean_closure_set(v___f_1648_, 2, v___x_1647_);
lean_closure_set(v___f_1648_, 3, v___x_1637_);
v___x_1649_ = lean_apply_4(v_toBind_1625_, lean_box(0), lean_box(0), v___x_1647_, v___f_1648_);
v___x_1650_ = lean_apply_4(v_toBind_1625_, lean_box(0), lean_box(0), v___x_1649_, v___f_1633_);
return v___x_1650_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9___boxed(lean_object** _args){
lean_object* v_always_1651_ = _args[0];
lean_object* v_inst_1652_ = _args[1];
lean_object* v_inst_1653_ = _args[2];
lean_object* v_inst_1654_ = _args[3];
lean_object* v_inst_1655_ = _args[4];
lean_object* v_inst_1656_ = _args[5];
lean_object* v_cls_1657_ = _args[6];
lean_object* v_collapsed_1658_ = _args[7];
lean_object* v_tag_1659_ = _args[8];
lean_object* v_opts_1660_ = _args[9];
lean_object* v_clsEnabled_1661_ = _args[10];
lean_object* v_msg_1662_ = _args[11];
lean_object* v_toPure_1663_ = _args[12];
lean_object* v_toBind_1664_ = _args[13];
lean_object* v_k_1665_ = _args[14];
lean_object* v___x_1666_ = _args[15];
lean_object* v_inst_1667_ = _args[16];
lean_object* v_oldTraces_1668_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_1669_; uint8_t v_clsEnabled_boxed_1670_; lean_object* v_res_1671_; 
v_collapsed_boxed_1669_ = lean_unbox(v_collapsed_1658_);
v_clsEnabled_boxed_1670_ = lean_unbox(v_clsEnabled_1661_);
v_res_1671_ = l_Lean_withTraceNode___redArg___lam__9(v_always_1651_, v_inst_1652_, v_inst_1653_, v_inst_1654_, v_inst_1655_, v_inst_1656_, v_cls_1657_, v_collapsed_boxed_1669_, v_tag_1659_, v_opts_1660_, v_clsEnabled_boxed_1670_, v_msg_1662_, v_toPure_1663_, v_toBind_1664_, v_k_1665_, v___x_1666_, v_inst_1667_, v_oldTraces_1668_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10(lean_object* v_always_1672_, lean_object* v_inst_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_cls_1678_, uint8_t v_collapsed_1679_, lean_object* v_tag_1680_, lean_object* v_opts_1681_, lean_object* v_msg_1682_, lean_object* v_toPure_1683_, lean_object* v_toBind_1684_, lean_object* v_k_1685_, lean_object* v___x_1686_, lean_object* v_inst_1687_, uint8_t v_clsEnabled_1688_){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___f_1691_; 
v___x_1689_ = lean_box(v_collapsed_1679_);
v___x_1690_ = lean_box(v_clsEnabled_1688_);
lean_inc_ref(v___x_1686_);
lean_inc(v_k_1685_);
lean_inc(v_toBind_1684_);
lean_inc_ref(v_opts_1681_);
lean_inc_ref(v_inst_1674_);
lean_inc_ref(v_inst_1673_);
v___f_1691_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__9___boxed), 18, 17);
lean_closure_set(v___f_1691_, 0, v_always_1672_);
lean_closure_set(v___f_1691_, 1, v_inst_1673_);
lean_closure_set(v___f_1691_, 2, v_inst_1674_);
lean_closure_set(v___f_1691_, 3, v_inst_1675_);
lean_closure_set(v___f_1691_, 4, v_inst_1676_);
lean_closure_set(v___f_1691_, 5, v_inst_1677_);
lean_closure_set(v___f_1691_, 6, v_cls_1678_);
lean_closure_set(v___f_1691_, 7, v___x_1689_);
lean_closure_set(v___f_1691_, 8, v_tag_1680_);
lean_closure_set(v___f_1691_, 9, v_opts_1681_);
lean_closure_set(v___f_1691_, 10, v___x_1690_);
lean_closure_set(v___f_1691_, 11, v_msg_1682_);
lean_closure_set(v___f_1691_, 12, v_toPure_1683_);
lean_closure_set(v___f_1691_, 13, v_toBind_1684_);
lean_closure_set(v___f_1691_, 14, v_k_1685_);
lean_closure_set(v___f_1691_, 15, v___x_1686_);
lean_closure_set(v___f_1691_, 16, v_inst_1687_);
if (v_clsEnabled_1688_ == 0)
{
lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
v___x_1695_ = l_Lean_trace_profiler;
v___x_1696_ = l_Lean_Option_get___redArg(v___x_1686_, v_opts_1681_, v___x_1695_);
lean_dec_ref(v_opts_1681_);
v___x_1697_ = lean_unbox(v___x_1696_);
lean_dec(v___x_1696_);
if (v___x_1697_ == 0)
{
lean_dec_ref(v___f_1691_);
lean_dec(v_toBind_1684_);
lean_dec_ref(v_inst_1674_);
lean_dec_ref(v_inst_1673_);
return v_k_1685_;
}
else
{
lean_dec(v_k_1685_);
goto v___jp_1692_;
}
}
else
{
lean_dec_ref(v___x_1686_);
lean_dec(v_k_1685_);
lean_dec_ref(v_opts_1681_);
goto v___jp_1692_;
}
v___jp_1692_:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_1673_, v_inst_1674_);
v___x_1694_ = lean_apply_4(v_toBind_1684_, lean_box(0), lean_box(0), v___x_1693_, v___f_1691_);
return v___x_1694_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_always_1698_ = _args[0];
lean_object* v_inst_1699_ = _args[1];
lean_object* v_inst_1700_ = _args[2];
lean_object* v_inst_1701_ = _args[3];
lean_object* v_inst_1702_ = _args[4];
lean_object* v_inst_1703_ = _args[5];
lean_object* v_cls_1704_ = _args[6];
lean_object* v_collapsed_1705_ = _args[7];
lean_object* v_tag_1706_ = _args[8];
lean_object* v_opts_1707_ = _args[9];
lean_object* v_msg_1708_ = _args[10];
lean_object* v_toPure_1709_ = _args[11];
lean_object* v_toBind_1710_ = _args[12];
lean_object* v_k_1711_ = _args[13];
lean_object* v___x_1712_ = _args[14];
lean_object* v_inst_1713_ = _args[15];
lean_object* v_clsEnabled_1714_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1715_; uint8_t v_clsEnabled_boxed_1716_; lean_object* v_res_1717_; 
v_collapsed_boxed_1715_ = lean_unbox(v_collapsed_1705_);
v_clsEnabled_boxed_1716_ = lean_unbox(v_clsEnabled_1714_);
v_res_1717_ = l_Lean_withTraceNode___redArg___lam__10(v_always_1698_, v_inst_1699_, v_inst_1700_, v_inst_1701_, v_inst_1702_, v_inst_1703_, v_cls_1704_, v_collapsed_boxed_1715_, v_tag_1706_, v_opts_1707_, v_msg_1708_, v_toPure_1709_, v_toBind_1710_, v_k_1711_, v___x_1712_, v_inst_1713_, v_clsEnabled_boxed_1716_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__12(lean_object* v_toPure_1718_, lean_object* v_cls_1719_, lean_object* v_toBind_1720_, lean_object* v_getOptionsUnrestricted_1721_, lean_object* v_____do__lift_1722_){
_start:
{
lean_object* v___f_1723_; lean_object* v___x_1724_; 
v___f_1723_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1723_, 0, v_toPure_1718_);
lean_closure_set(v___f_1723_, 1, v_cls_1719_);
lean_closure_set(v___f_1723_, 2, v_____do__lift_1722_);
v___x_1724_ = lean_apply_4(v_toBind_1720_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1721_, v___f_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11(lean_object* v_k_1725_, lean_object* v_inst_1726_, lean_object* v_toApplicative_1727_, lean_object* v_always_1728_, lean_object* v_inst_1729_, lean_object* v_inst_1730_, lean_object* v_inst_1731_, lean_object* v_inst_1732_, lean_object* v_cls_1733_, uint8_t v_collapsed_1734_, lean_object* v_tag_1735_, lean_object* v_msg_1736_, lean_object* v_toBind_1737_, lean_object* v___x_1738_, lean_object* v_inst_1739_, lean_object* v_getOptionsUnrestricted_1740_, lean_object* v_opts_1741_){
_start:
{
uint8_t v_hasTrace_1742_; 
v_hasTrace_1742_ = lean_ctor_get_uint8(v_opts_1741_, sizeof(void*)*1);
if (v_hasTrace_1742_ == 0)
{
lean_dec_ref(v_opts_1741_);
lean_dec(v_getOptionsUnrestricted_1740_);
lean_dec(v_inst_1739_);
lean_dec_ref(v___x_1738_);
lean_dec(v_toBind_1737_);
lean_dec(v_msg_1736_);
lean_dec_ref(v_tag_1735_);
lean_dec(v_cls_1733_);
lean_dec_ref(v_inst_1732_);
lean_dec(v_inst_1731_);
lean_dec_ref(v_inst_1730_);
lean_dec_ref(v_inst_1729_);
lean_dec_ref(v_always_1728_);
lean_dec_ref(v_toApplicative_1727_);
lean_dec_ref(v_inst_1726_);
return v_k_1725_;
}
else
{
lean_object* v_getInheritedTraceOptions_1743_; lean_object* v_toPure_1744_; lean_object* v___x_1745_; lean_object* v___f_1746_; lean_object* v___f_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v_getInheritedTraceOptions_1743_ = lean_ctor_get(v_inst_1726_, 2);
lean_inc(v_getInheritedTraceOptions_1743_);
v_toPure_1744_ = lean_ctor_get(v_toApplicative_1727_, 1);
lean_inc_n(v_toPure_1744_, 2);
lean_dec_ref(v_toApplicative_1727_);
v___x_1745_ = lean_box(v_collapsed_1734_);
lean_inc_n(v_toBind_1737_, 3);
lean_inc(v_cls_1733_);
v___f_1746_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1746_, 0, v_always_1728_);
lean_closure_set(v___f_1746_, 1, v_inst_1729_);
lean_closure_set(v___f_1746_, 2, v_inst_1726_);
lean_closure_set(v___f_1746_, 3, v_inst_1730_);
lean_closure_set(v___f_1746_, 4, v_inst_1731_);
lean_closure_set(v___f_1746_, 5, v_inst_1732_);
lean_closure_set(v___f_1746_, 6, v_cls_1733_);
lean_closure_set(v___f_1746_, 7, v___x_1745_);
lean_closure_set(v___f_1746_, 8, v_tag_1735_);
lean_closure_set(v___f_1746_, 9, v_opts_1741_);
lean_closure_set(v___f_1746_, 10, v_msg_1736_);
lean_closure_set(v___f_1746_, 11, v_toPure_1744_);
lean_closure_set(v___f_1746_, 12, v_toBind_1737_);
lean_closure_set(v___f_1746_, 13, v_k_1725_);
lean_closure_set(v___f_1746_, 14, v___x_1738_);
lean_closure_set(v___f_1746_, 15, v_inst_1739_);
v___f_1747_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_1747_, 0, v_toPure_1744_);
lean_closure_set(v___f_1747_, 1, v_cls_1733_);
lean_closure_set(v___f_1747_, 2, v_toBind_1737_);
lean_closure_set(v___f_1747_, 3, v_getOptionsUnrestricted_1740_);
v___x_1748_ = lean_apply_4(v_toBind_1737_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_1743_, v___f_1747_);
v___x_1749_ = lean_apply_4(v_toBind_1737_, lean_box(0), lean_box(0), v___x_1748_, v___f_1746_);
return v___x_1749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_k_1750_ = _args[0];
lean_object* v_inst_1751_ = _args[1];
lean_object* v_toApplicative_1752_ = _args[2];
lean_object* v_always_1753_ = _args[3];
lean_object* v_inst_1754_ = _args[4];
lean_object* v_inst_1755_ = _args[5];
lean_object* v_inst_1756_ = _args[6];
lean_object* v_inst_1757_ = _args[7];
lean_object* v_cls_1758_ = _args[8];
lean_object* v_collapsed_1759_ = _args[9];
lean_object* v_tag_1760_ = _args[10];
lean_object* v_msg_1761_ = _args[11];
lean_object* v_toBind_1762_ = _args[12];
lean_object* v___x_1763_ = _args[13];
lean_object* v_inst_1764_ = _args[14];
lean_object* v_getOptionsUnrestricted_1765_ = _args[15];
lean_object* v_opts_1766_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1767_; lean_object* v_res_1768_; 
v_collapsed_boxed_1767_ = lean_unbox(v_collapsed_1759_);
v_res_1768_ = l_Lean_withTraceNode___redArg___lam__11(v_k_1750_, v_inst_1751_, v_toApplicative_1752_, v_always_1753_, v_inst_1754_, v_inst_1755_, v_inst_1756_, v_inst_1757_, v_cls_1758_, v_collapsed_boxed_1767_, v_tag_1760_, v_msg_1761_, v_toBind_1762_, v___x_1763_, v_inst_1764_, v_getOptionsUnrestricted_1765_, v_opts_1766_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg(lean_object* v_inst_1769_, lean_object* v_inst_1770_, lean_object* v_inst_1771_, lean_object* v_inst_1772_, lean_object* v_inst_1773_, lean_object* v_always_1774_, lean_object* v_inst_1775_, lean_object* v_inst_1776_, lean_object* v_cls_1777_, lean_object* v_msg_1778_, lean_object* v_k_1779_, uint8_t v_collapsed_1780_, lean_object* v_tag_1781_){
_start:
{
lean_object* v___x_1782_; lean_object* v_toApplicative_1783_; lean_object* v_toBind_1784_; lean_object* v_getOptionsUnrestricted_1785_; lean_object* v___x_1786_; lean_object* v___f_1787_; lean_object* v___x_1788_; 
v___x_1782_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1783_ = lean_ctor_get(v_inst_1769_, 0);
lean_inc_ref(v_toApplicative_1783_);
v_toBind_1784_ = lean_ctor_get(v_inst_1769_, 1);
lean_inc_n(v_toBind_1784_, 2);
v_getOptionsUnrestricted_1785_ = lean_ctor_get(v_inst_1773_, 1);
lean_inc_n(v_getOptionsUnrestricted_1785_, 2);
lean_dec_ref(v_inst_1773_);
v___x_1786_ = lean_box(v_collapsed_1780_);
v___f_1787_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_1787_, 0, v_k_1779_);
lean_closure_set(v___f_1787_, 1, v_inst_1770_);
lean_closure_set(v___f_1787_, 2, v_toApplicative_1783_);
lean_closure_set(v___f_1787_, 3, v_always_1774_);
lean_closure_set(v___f_1787_, 4, v_inst_1769_);
lean_closure_set(v___f_1787_, 5, v_inst_1771_);
lean_closure_set(v___f_1787_, 6, v_inst_1772_);
lean_closure_set(v___f_1787_, 7, v_inst_1776_);
lean_closure_set(v___f_1787_, 8, v_cls_1777_);
lean_closure_set(v___f_1787_, 9, v___x_1786_);
lean_closure_set(v___f_1787_, 10, v_tag_1781_);
lean_closure_set(v___f_1787_, 11, v_msg_1778_);
lean_closure_set(v___f_1787_, 12, v_toBind_1784_);
lean_closure_set(v___f_1787_, 13, v___x_1782_);
lean_closure_set(v___f_1787_, 14, v_inst_1775_);
lean_closure_set(v___f_1787_, 15, v_getOptionsUnrestricted_1785_);
v___x_1788_ = lean_apply_4(v_toBind_1784_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1785_, v___f_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___boxed(lean_object* v_inst_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_inst_1792_, lean_object* v_inst_1793_, lean_object* v_always_1794_, lean_object* v_inst_1795_, lean_object* v_inst_1796_, lean_object* v_cls_1797_, lean_object* v_msg_1798_, lean_object* v_k_1799_, lean_object* v_collapsed_1800_, lean_object* v_tag_1801_){
_start:
{
uint8_t v_collapsed_boxed_1802_; lean_object* v_res_1803_; 
v_collapsed_boxed_1802_ = lean_unbox(v_collapsed_1800_);
v_res_1803_ = l_Lean_withTraceNode___redArg(v_inst_1789_, v_inst_1790_, v_inst_1791_, v_inst_1792_, v_inst_1793_, v_always_1794_, v_inst_1795_, v_inst_1796_, v_cls_1797_, v_msg_1798_, v_k_1799_, v_collapsed_boxed_1802_, v_tag_1801_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode(lean_object* v_00_u03b1_1804_, lean_object* v_m_1805_, lean_object* v_inst_1806_, lean_object* v_inst_1807_, lean_object* v_inst_1808_, lean_object* v_inst_1809_, lean_object* v_inst_1810_, lean_object* v_00_u03b5_1811_, lean_object* v_always_1812_, lean_object* v_inst_1813_, lean_object* v_inst_1814_, lean_object* v_cls_1815_, lean_object* v_msg_1816_, lean_object* v_k_1817_, uint8_t v_collapsed_1818_, lean_object* v_tag_1819_){
_start:
{
lean_object* v___x_1820_; lean_object* v_toApplicative_1821_; lean_object* v_toBind_1822_; lean_object* v_getOptionsUnrestricted_1823_; lean_object* v___x_1824_; lean_object* v___f_1825_; lean_object* v___x_1826_; 
v___x_1820_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1821_ = lean_ctor_get(v_inst_1806_, 0);
lean_inc_ref(v_toApplicative_1821_);
v_toBind_1822_ = lean_ctor_get(v_inst_1806_, 1);
lean_inc_n(v_toBind_1822_, 2);
v_getOptionsUnrestricted_1823_ = lean_ctor_get(v_inst_1810_, 1);
lean_inc_n(v_getOptionsUnrestricted_1823_, 2);
lean_dec_ref(v_inst_1810_);
v___x_1824_ = lean_box(v_collapsed_1818_);
v___f_1825_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_1825_, 0, v_k_1817_);
lean_closure_set(v___f_1825_, 1, v_inst_1807_);
lean_closure_set(v___f_1825_, 2, v_toApplicative_1821_);
lean_closure_set(v___f_1825_, 3, v_always_1812_);
lean_closure_set(v___f_1825_, 4, v_inst_1806_);
lean_closure_set(v___f_1825_, 5, v_inst_1808_);
lean_closure_set(v___f_1825_, 6, v_inst_1809_);
lean_closure_set(v___f_1825_, 7, v_inst_1814_);
lean_closure_set(v___f_1825_, 8, v_cls_1815_);
lean_closure_set(v___f_1825_, 9, v___x_1824_);
lean_closure_set(v___f_1825_, 10, v_tag_1819_);
lean_closure_set(v___f_1825_, 11, v_msg_1816_);
lean_closure_set(v___f_1825_, 12, v_toBind_1822_);
lean_closure_set(v___f_1825_, 13, v___x_1820_);
lean_closure_set(v___f_1825_, 14, v_inst_1813_);
lean_closure_set(v___f_1825_, 15, v_getOptionsUnrestricted_1823_);
v___x_1826_ = lean_apply_4(v_toBind_1822_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1823_, v___f_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___boxed(lean_object* v_00_u03b1_1827_, lean_object* v_m_1828_, lean_object* v_inst_1829_, lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_inst_1832_, lean_object* v_inst_1833_, lean_object* v_00_u03b5_1834_, lean_object* v_always_1835_, lean_object* v_inst_1836_, lean_object* v_inst_1837_, lean_object* v_cls_1838_, lean_object* v_msg_1839_, lean_object* v_k_1840_, lean_object* v_collapsed_1841_, lean_object* v_tag_1842_){
_start:
{
uint8_t v_collapsed_boxed_1843_; lean_object* v_res_1844_; 
v_collapsed_boxed_1843_ = lean_unbox(v_collapsed_1841_);
v_res_1844_ = l_Lean_withTraceNode(v_00_u03b1_1827_, v_m_1828_, v_inst_1829_, v_inst_1830_, v_inst_1831_, v_inst_1832_, v_inst_1833_, v_00_u03b5_1834_, v_always_1835_, v_inst_1836_, v_inst_1837_, v_cls_1838_, v_msg_1839_, v_k_1840_, v_collapsed_boxed_1843_, v_tag_1842_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0(lean_object* v_self_1845_){
_start:
{
lean_object* v_fst_1846_; 
v_fst_1846_ = lean_ctor_get(v_self_1845_, 0);
lean_inc(v_fst_1846_);
return v_fst_1846_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0___boxed(lean_object* v_self_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l_Lean_withTraceNode_x27___redArg___lam__0(v_self_1847_);
lean_dec_ref(v_self_1847_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__1(lean_object* v_toPure_1849_, lean_object* v_a_1850_){
_start:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1851_, 0, v_a_1850_);
v___x_1852_ = lean_apply_2(v_toPure_1849_, lean_box(0), v___x_1851_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__2(lean_object* v_toPure_1853_, lean_object* v_ex_1854_){
_start:
{
lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1855_, 0, v_ex_1854_);
v___x_1856_ = lean_apply_2(v_toPure_1853_, lean_box(0), v___x_1855_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__3(lean_object* v_toPure_1857_, lean_object* v_x_1858_){
_start:
{
if (lean_ptr_tag(v_x_1858_) == 0)
{
lean_object* v_a_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v_a_1859_ = lean_ctor_get(v_x_1858_, 0);
lean_inc(v_a_1859_);
lean_dec_ref_known(v_x_1858_, 1);
v___x_1860_ = l_Lean_Exception_toMessageData(v_a_1859_);
lean_dec(v_a_1859_);
v___x_1861_ = lean_apply_2(v_toPure_1857_, lean_box(0), v___x_1860_);
return v___x_1861_;
}
else
{
lean_object* v_a_1862_; lean_object* v_snd_1863_; lean_object* v___x_1864_; 
v_a_1862_ = lean_ctor_get(v_x_1858_, 0);
lean_inc(v_a_1862_);
lean_dec_ref_known(v_x_1858_, 1);
v_snd_1863_ = lean_ctor_get(v_a_1862_, 1);
lean_inc(v_snd_1863_);
lean_dec(v_a_1862_);
v___x_1864_ = lean_apply_2(v_toPure_1857_, lean_box(0), v_snd_1863_);
return v___x_1864_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6(lean_object* v_inst_1865_, lean_object* v_inst_1866_, lean_object* v_inst_1867_, lean_object* v_inst_1868_, lean_object* v_inst_1869_, lean_object* v___f_1870_, lean_object* v_cls_1871_, uint8_t v_collapsed_1872_, lean_object* v_tag_1873_, lean_object* v_opts_1874_, uint8_t v_clsEnabled_1875_, lean_object* v_oldTraces_1876_, lean_object* v_msg_1877_, lean_object* v_resStartStop_1878_){
_start:
{
lean_object* v___x_1879_; 
v___x_1879_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1865_, v_inst_1866_, v_inst_1867_, v_inst_1868_, v_inst_1869_, v___f_1870_, v_cls_1871_, v_collapsed_1872_, v_tag_1873_, v_opts_1874_, v_clsEnabled_1875_, v_oldTraces_1876_, v_msg_1877_, v_resStartStop_1878_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6___boxed(lean_object* v_inst_1880_, lean_object* v_inst_1881_, lean_object* v_inst_1882_, lean_object* v_inst_1883_, lean_object* v_inst_1884_, lean_object* v___f_1885_, lean_object* v_cls_1886_, lean_object* v_collapsed_1887_, lean_object* v_tag_1888_, lean_object* v_opts_1889_, lean_object* v_clsEnabled_1890_, lean_object* v_oldTraces_1891_, lean_object* v_msg_1892_, lean_object* v_resStartStop_1893_){
_start:
{
uint8_t v_collapsed_boxed_1894_; uint8_t v_clsEnabled_boxed_1895_; lean_object* v_res_1896_; 
v_collapsed_boxed_1894_ = lean_unbox(v_collapsed_1887_);
v_clsEnabled_boxed_1895_ = lean_unbox(v_clsEnabled_1890_);
v_res_1896_ = l_Lean_withTraceNode_x27___redArg___lam__6(v_inst_1880_, v_inst_1881_, v_inst_1882_, v_inst_1883_, v_inst_1884_, v___f_1885_, v_cls_1886_, v_collapsed_boxed_1894_, v_tag_1888_, v_opts_1889_, v_clsEnabled_boxed_1895_, v_oldTraces_1891_, v_msg_1892_, v_resStartStop_1893_);
lean_dec_ref(v_opts_1889_);
return v_res_1896_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4(lean_object* v_start_1897_, lean_object* v_a_1898_, lean_object* v_toPure_1899_, lean_object* v_stop_1900_){
_start:
{
double v___x_1901_; double v___x_1902_; double v___x_1903_; double v___x_1904_; double v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1901_ = lean_float_of_nat(v_start_1897_);
v___x_1902_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1903_ = lean_float_div(v___x_1901_, v___x_1902_);
v___x_1904_ = lean_float_of_nat(v_stop_1900_);
v___x_1905_ = lean_float_div(v___x_1904_, v___x_1902_);
v___x_1906_ = lean_box_float(v___x_1903_);
v___x_1907_ = lean_box_float(v___x_1905_);
v___x_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1906_);
lean_ctor_set(v___x_1908_, 1, v___x_1907_);
v___x_1909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1909_, 0, v_a_1898_);
lean_ctor_set(v___x_1909_, 1, v___x_1908_);
v___x_1910_ = lean_apply_2(v_toPure_1899_, lean_box(0), v___x_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4___boxed(lean_object* v_start_1911_, lean_object* v_a_1912_, lean_object* v_toPure_1913_, lean_object* v_stop_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Lean_withTraceNode_x27___redArg___lam__4(v_start_1911_, v_a_1912_, v_toPure_1913_, v_stop_1914_);
lean_dec(v_stop_1914_);
lean_dec(v_start_1911_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__5(lean_object* v_start_1916_, lean_object* v_toPure_1917_, lean_object* v_toBind_1918_, lean_object* v___x_1919_, lean_object* v_a_1920_){
_start:
{
lean_object* v___f_1921_; lean_object* v___x_1922_; 
v___f_1921_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_1921_, 0, v_start_1916_);
lean_closure_set(v___f_1921_, 1, v_a_1920_);
lean_closure_set(v___f_1921_, 2, v_toPure_1917_);
v___x_1922_ = lean_apply_4(v_toBind_1918_, lean_box(0), lean_box(0), v___x_1919_, v___f_1921_);
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__7(lean_object* v_toPure_1923_, lean_object* v_toBind_1924_, lean_object* v___x_1925_, lean_object* v___x_1926_, lean_object* v_start_1927_){
_start:
{
lean_object* v___f_1928_; lean_object* v___x_1929_; 
lean_inc(v_toBind_1924_);
v___f_1928_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1928_, 0, v_start_1927_);
lean_closure_set(v___f_1928_, 1, v_toPure_1923_);
lean_closure_set(v___f_1928_, 2, v_toBind_1924_);
lean_closure_set(v___f_1928_, 3, v___x_1925_);
v___x_1929_ = lean_apply_4(v_toBind_1924_, lean_box(0), lean_box(0), v___x_1926_, v___f_1928_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8(lean_object* v_start_1930_, lean_object* v_a_1931_, lean_object* v_toPure_1932_, lean_object* v_stop_1933_){
_start:
{
double v___x_1934_; double v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; 
v___x_1934_ = lean_float_of_nat(v_start_1930_);
v___x_1935_ = lean_float_of_nat(v_stop_1933_);
v___x_1936_ = lean_box_float(v___x_1934_);
v___x_1937_ = lean_box_float(v___x_1935_);
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1936_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1939_, 0, v_a_1931_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___x_1940_ = lean_apply_2(v_toPure_1932_, lean_box(0), v___x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8___boxed(lean_object* v_start_1941_, lean_object* v_a_1942_, lean_object* v_toPure_1943_, lean_object* v_stop_1944_){
_start:
{
lean_object* v_res_1945_; 
v_res_1945_ = l_Lean_withTraceNode_x27___redArg___lam__8(v_start_1941_, v_a_1942_, v_toPure_1943_, v_stop_1944_);
lean_dec(v_stop_1944_);
lean_dec(v_start_1941_);
return v_res_1945_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__9(lean_object* v_start_1946_, lean_object* v_toPure_1947_, lean_object* v_toBind_1948_, lean_object* v___x_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v___f_1951_; lean_object* v___x_1952_; 
v___f_1951_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__8___boxed), 4, 3);
lean_closure_set(v___f_1951_, 0, v_start_1946_);
lean_closure_set(v___f_1951_, 1, v_a_1950_);
lean_closure_set(v___f_1951_, 2, v_toPure_1947_);
v___x_1952_ = lean_apply_4(v_toBind_1948_, lean_box(0), lean_box(0), v___x_1949_, v___f_1951_);
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__10(lean_object* v_toPure_1953_, lean_object* v_toBind_1954_, lean_object* v___x_1955_, lean_object* v___x_1956_, lean_object* v_start_1957_){
_start:
{
lean_object* v___f_1958_; lean_object* v___x_1959_; 
lean_inc(v_toBind_1954_);
v___f_1958_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__9), 5, 4);
lean_closure_set(v___f_1958_, 0, v_start_1957_);
lean_closure_set(v___f_1958_, 1, v_toPure_1953_);
lean_closure_set(v___f_1958_, 2, v_toBind_1954_);
lean_closure_set(v___f_1958_, 3, v___x_1955_);
v___x_1959_ = lean_apply_4(v_toBind_1954_, lean_box(0), lean_box(0), v___x_1956_, v___f_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11(lean_object* v_inst_1960_, lean_object* v_inst_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_inst_1964_, lean_object* v___f_1965_, lean_object* v_cls_1966_, uint8_t v_collapsed_1967_, lean_object* v_tag_1968_, lean_object* v_opts_1969_, uint8_t v_clsEnabled_1970_, lean_object* v_msg_1971_, lean_object* v_toBind_1972_, lean_object* v_k_1973_, lean_object* v___f_1974_, lean_object* v___f_1975_, lean_object* v___x_1976_, lean_object* v_inst_1977_, lean_object* v_toPure_1978_, lean_object* v_oldTraces_1979_){
_start:
{
lean_object* v_tryCatch_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___f_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; uint8_t v___x_1988_; 
v_tryCatch_1980_ = lean_ctor_get(v_inst_1960_, 1);
lean_inc(v_tryCatch_1980_);
v___x_1981_ = lean_box(v_collapsed_1967_);
v___x_1982_ = lean_box(v_clsEnabled_1970_);
lean_inc_ref(v_opts_1969_);
v___f_1983_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__6___boxed), 14, 13);
lean_closure_set(v___f_1983_, 0, v_inst_1961_);
lean_closure_set(v___f_1983_, 1, v_inst_1962_);
lean_closure_set(v___f_1983_, 2, v_inst_1963_);
lean_closure_set(v___f_1983_, 3, v_inst_1964_);
lean_closure_set(v___f_1983_, 4, v_inst_1960_);
lean_closure_set(v___f_1983_, 5, v___f_1965_);
lean_closure_set(v___f_1983_, 6, v_cls_1966_);
lean_closure_set(v___f_1983_, 7, v___x_1981_);
lean_closure_set(v___f_1983_, 8, v_tag_1968_);
lean_closure_set(v___f_1983_, 9, v_opts_1969_);
lean_closure_set(v___f_1983_, 10, v___x_1982_);
lean_closure_set(v___f_1983_, 11, v_oldTraces_1979_);
lean_closure_set(v___f_1983_, 12, v_msg_1971_);
lean_inc(v_toBind_1972_);
v___x_1984_ = lean_apply_4(v_toBind_1972_, lean_box(0), lean_box(0), v_k_1973_, v___f_1974_);
v___x_1985_ = lean_apply_3(v_tryCatch_1980_, lean_box(0), v___x_1984_, v___f_1975_);
v___x_1986_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1987_ = l_Lean_Option_get___redArg(v___x_1976_, v_opts_1969_, v___x_1986_);
lean_dec_ref(v_opts_1969_);
v___x_1988_ = lean_unbox(v___x_1987_);
lean_dec(v___x_1987_);
if (v___x_1988_ == 0)
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___f_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___x_1989_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1990_ = lean_apply_2(v_inst_1977_, lean_box(0), v___x_1989_);
lean_inc(v___x_1990_);
lean_inc_n(v_toBind_1972_, 2);
v___f_1991_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__7), 5, 4);
lean_closure_set(v___f_1991_, 0, v_toPure_1978_);
lean_closure_set(v___f_1991_, 1, v_toBind_1972_);
lean_closure_set(v___f_1991_, 2, v___x_1990_);
lean_closure_set(v___f_1991_, 3, v___x_1985_);
v___x_1992_ = lean_apply_4(v_toBind_1972_, lean_box(0), lean_box(0), v___x_1990_, v___f_1991_);
v___x_1993_ = lean_apply_4(v_toBind_1972_, lean_box(0), lean_box(0), v___x_1992_, v___f_1983_);
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___f_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1994_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1995_ = lean_apply_2(v_inst_1977_, lean_box(0), v___x_1994_);
lean_inc(v___x_1995_);
lean_inc_n(v_toBind_1972_, 2);
v___f_1996_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__10), 5, 4);
lean_closure_set(v___f_1996_, 0, v_toPure_1978_);
lean_closure_set(v___f_1996_, 1, v_toBind_1972_);
lean_closure_set(v___f_1996_, 2, v___x_1995_);
lean_closure_set(v___f_1996_, 3, v___x_1985_);
v___x_1997_ = lean_apply_4(v_toBind_1972_, lean_box(0), lean_box(0), v___x_1995_, v___f_1996_);
v___x_1998_ = lean_apply_4(v_toBind_1972_, lean_box(0), lean_box(0), v___x_1997_, v___f_1983_);
return v___x_1998_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_1999_ = _args[0];
lean_object* v_inst_2000_ = _args[1];
lean_object* v_inst_2001_ = _args[2];
lean_object* v_inst_2002_ = _args[3];
lean_object* v_inst_2003_ = _args[4];
lean_object* v___f_2004_ = _args[5];
lean_object* v_cls_2005_ = _args[6];
lean_object* v_collapsed_2006_ = _args[7];
lean_object* v_tag_2007_ = _args[8];
lean_object* v_opts_2008_ = _args[9];
lean_object* v_clsEnabled_2009_ = _args[10];
lean_object* v_msg_2010_ = _args[11];
lean_object* v_toBind_2011_ = _args[12];
lean_object* v_k_2012_ = _args[13];
lean_object* v___f_2013_ = _args[14];
lean_object* v___f_2014_ = _args[15];
lean_object* v___x_2015_ = _args[16];
lean_object* v_inst_2016_ = _args[17];
lean_object* v_toPure_2017_ = _args[18];
lean_object* v_oldTraces_2018_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2019_; uint8_t v_clsEnabled_boxed_2020_; lean_object* v_res_2021_; 
v_collapsed_boxed_2019_ = lean_unbox(v_collapsed_2006_);
v_clsEnabled_boxed_2020_ = lean_unbox(v_clsEnabled_2009_);
v_res_2021_ = l_Lean_withTraceNode_x27___redArg___lam__11(v_inst_1999_, v_inst_2000_, v_inst_2001_, v_inst_2002_, v_inst_2003_, v___f_2004_, v_cls_2005_, v_collapsed_boxed_2019_, v_tag_2007_, v_opts_2008_, v_clsEnabled_boxed_2020_, v_msg_2010_, v_toBind_2011_, v_k_2012_, v___f_2013_, v___f_2014_, v___x_2015_, v_inst_2016_, v_toPure_2017_, v_oldTraces_2018_);
return v_res_2021_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12(lean_object* v_inst_2022_, lean_object* v_inst_2023_, lean_object* v_inst_2024_, lean_object* v_inst_2025_, lean_object* v_inst_2026_, lean_object* v___f_2027_, lean_object* v_cls_2028_, uint8_t v_collapsed_2029_, lean_object* v_tag_2030_, lean_object* v_opts_2031_, lean_object* v_msg_2032_, lean_object* v_toBind_2033_, lean_object* v_k_2034_, lean_object* v___f_2035_, lean_object* v___f_2036_, lean_object* v___x_2037_, lean_object* v_inst_2038_, lean_object* v_toPure_2039_, uint8_t v_clsEnabled_2040_){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___f_2043_; 
v___x_2041_ = lean_box(v_collapsed_2029_);
v___x_2042_ = lean_box(v_clsEnabled_2040_);
lean_inc_ref(v___x_2037_);
lean_inc(v_k_2034_);
lean_inc(v_toBind_2033_);
lean_inc_ref(v_opts_2031_);
lean_inc_ref(v_inst_2024_);
lean_inc_ref(v_inst_2023_);
v___f_2043_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__11___boxed), 20, 19);
lean_closure_set(v___f_2043_, 0, v_inst_2022_);
lean_closure_set(v___f_2043_, 1, v_inst_2023_);
lean_closure_set(v___f_2043_, 2, v_inst_2024_);
lean_closure_set(v___f_2043_, 3, v_inst_2025_);
lean_closure_set(v___f_2043_, 4, v_inst_2026_);
lean_closure_set(v___f_2043_, 5, v___f_2027_);
lean_closure_set(v___f_2043_, 6, v_cls_2028_);
lean_closure_set(v___f_2043_, 7, v___x_2041_);
lean_closure_set(v___f_2043_, 8, v_tag_2030_);
lean_closure_set(v___f_2043_, 9, v_opts_2031_);
lean_closure_set(v___f_2043_, 10, v___x_2042_);
lean_closure_set(v___f_2043_, 11, v_msg_2032_);
lean_closure_set(v___f_2043_, 12, v_toBind_2033_);
lean_closure_set(v___f_2043_, 13, v_k_2034_);
lean_closure_set(v___f_2043_, 14, v___f_2035_);
lean_closure_set(v___f_2043_, 15, v___f_2036_);
lean_closure_set(v___f_2043_, 16, v___x_2037_);
lean_closure_set(v___f_2043_, 17, v_inst_2038_);
lean_closure_set(v___f_2043_, 18, v_toPure_2039_);
if (v_clsEnabled_2040_ == 0)
{
lean_object* v___x_2047_; lean_object* v___x_2048_; uint8_t v___x_2049_; 
v___x_2047_ = l_Lean_trace_profiler;
v___x_2048_ = l_Lean_Option_get___redArg(v___x_2037_, v_opts_2031_, v___x_2047_);
lean_dec_ref(v_opts_2031_);
v___x_2049_ = lean_unbox(v___x_2048_);
lean_dec(v___x_2048_);
if (v___x_2049_ == 0)
{
lean_dec_ref(v___f_2043_);
lean_dec(v_toBind_2033_);
lean_dec_ref(v_inst_2024_);
lean_dec_ref(v_inst_2023_);
return v_k_2034_;
}
else
{
lean_dec(v_k_2034_);
goto v___jp_2044_;
}
}
else
{
lean_dec_ref(v___x_2037_);
lean_dec(v_k_2034_);
lean_dec_ref(v_opts_2031_);
goto v___jp_2044_;
}
v___jp_2044_:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2045_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_2023_, v_inst_2024_);
v___x_2046_ = lean_apply_4(v_toBind_2033_, lean_box(0), lean_box(0), v___x_2045_, v___f_2043_);
return v___x_2046_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_inst_2050_ = _args[0];
lean_object* v_inst_2051_ = _args[1];
lean_object* v_inst_2052_ = _args[2];
lean_object* v_inst_2053_ = _args[3];
lean_object* v_inst_2054_ = _args[4];
lean_object* v___f_2055_ = _args[5];
lean_object* v_cls_2056_ = _args[6];
lean_object* v_collapsed_2057_ = _args[7];
lean_object* v_tag_2058_ = _args[8];
lean_object* v_opts_2059_ = _args[9];
lean_object* v_msg_2060_ = _args[10];
lean_object* v_toBind_2061_ = _args[11];
lean_object* v_k_2062_ = _args[12];
lean_object* v___f_2063_ = _args[13];
lean_object* v___f_2064_ = _args[14];
lean_object* v___x_2065_ = _args[15];
lean_object* v_inst_2066_ = _args[16];
lean_object* v_toPure_2067_ = _args[17];
lean_object* v_clsEnabled_2068_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_2069_; uint8_t v_clsEnabled_boxed_2070_; lean_object* v_res_2071_; 
v_collapsed_boxed_2069_ = lean_unbox(v_collapsed_2057_);
v_clsEnabled_boxed_2070_ = lean_unbox(v_clsEnabled_2068_);
v_res_2071_ = l_Lean_withTraceNode_x27___redArg___lam__12(v_inst_2050_, v_inst_2051_, v_inst_2052_, v_inst_2053_, v_inst_2054_, v___f_2055_, v_cls_2056_, v_collapsed_boxed_2069_, v_tag_2058_, v_opts_2059_, v_msg_2060_, v_toBind_2061_, v_k_2062_, v___f_2063_, v___f_2064_, v___x_2065_, v_inst_2066_, v_toPure_2067_, v_clsEnabled_boxed_2070_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13(lean_object* v_k_2072_, lean_object* v_inst_2073_, lean_object* v_inst_2074_, lean_object* v_inst_2075_, lean_object* v_inst_2076_, lean_object* v_inst_2077_, lean_object* v___f_2078_, lean_object* v_cls_2079_, uint8_t v_collapsed_2080_, lean_object* v_tag_2081_, lean_object* v_msg_2082_, lean_object* v_toBind_2083_, lean_object* v___f_2084_, lean_object* v___f_2085_, lean_object* v___x_2086_, lean_object* v_inst_2087_, lean_object* v_toPure_2088_, lean_object* v___f_2089_, lean_object* v_opts_2090_){
_start:
{
uint8_t v_hasTrace_2091_; 
v_hasTrace_2091_ = lean_ctor_get_uint8(v_opts_2090_, sizeof(void*)*1);
if (v_hasTrace_2091_ == 0)
{
lean_dec_ref(v_opts_2090_);
lean_dec(v___f_2089_);
lean_dec(v_toPure_2088_);
lean_dec(v_inst_2087_);
lean_dec_ref(v___x_2086_);
lean_dec(v___f_2085_);
lean_dec(v___f_2084_);
lean_dec(v_toBind_2083_);
lean_dec(v_msg_2082_);
lean_dec_ref(v_tag_2081_);
lean_dec(v_cls_2079_);
lean_dec_ref(v___f_2078_);
lean_dec(v_inst_2077_);
lean_dec_ref(v_inst_2076_);
lean_dec_ref(v_inst_2075_);
lean_dec_ref(v_inst_2074_);
lean_dec_ref(v_inst_2073_);
return v_k_2072_;
}
else
{
lean_object* v_getInheritedTraceOptions_2092_; lean_object* v___x_2093_; lean_object* v___f_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v_getInheritedTraceOptions_2092_ = lean_ctor_get(v_inst_2073_, 2);
lean_inc(v_getInheritedTraceOptions_2092_);
v___x_2093_ = lean_box(v_collapsed_2080_);
lean_inc_n(v_toBind_2083_, 2);
v___f_2094_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__12___boxed), 19, 18);
lean_closure_set(v___f_2094_, 0, v_inst_2074_);
lean_closure_set(v___f_2094_, 1, v_inst_2075_);
lean_closure_set(v___f_2094_, 2, v_inst_2073_);
lean_closure_set(v___f_2094_, 3, v_inst_2076_);
lean_closure_set(v___f_2094_, 4, v_inst_2077_);
lean_closure_set(v___f_2094_, 5, v___f_2078_);
lean_closure_set(v___f_2094_, 6, v_cls_2079_);
lean_closure_set(v___f_2094_, 7, v___x_2093_);
lean_closure_set(v___f_2094_, 8, v_tag_2081_);
lean_closure_set(v___f_2094_, 9, v_opts_2090_);
lean_closure_set(v___f_2094_, 10, v_msg_2082_);
lean_closure_set(v___f_2094_, 11, v_toBind_2083_);
lean_closure_set(v___f_2094_, 12, v_k_2072_);
lean_closure_set(v___f_2094_, 13, v___f_2084_);
lean_closure_set(v___f_2094_, 14, v___f_2085_);
lean_closure_set(v___f_2094_, 15, v___x_2086_);
lean_closure_set(v___f_2094_, 16, v_inst_2087_);
lean_closure_set(v___f_2094_, 17, v_toPure_2088_);
v___x_2095_ = lean_apply_4(v_toBind_2083_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_2092_, v___f_2089_);
v___x_2096_ = lean_apply_4(v_toBind_2083_, lean_box(0), lean_box(0), v___x_2095_, v___f_2094_);
return v___x_2096_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13___boxed(lean_object** _args){
lean_object* v_k_2097_ = _args[0];
lean_object* v_inst_2098_ = _args[1];
lean_object* v_inst_2099_ = _args[2];
lean_object* v_inst_2100_ = _args[3];
lean_object* v_inst_2101_ = _args[4];
lean_object* v_inst_2102_ = _args[5];
lean_object* v___f_2103_ = _args[6];
lean_object* v_cls_2104_ = _args[7];
lean_object* v_collapsed_2105_ = _args[8];
lean_object* v_tag_2106_ = _args[9];
lean_object* v_msg_2107_ = _args[10];
lean_object* v_toBind_2108_ = _args[11];
lean_object* v___f_2109_ = _args[12];
lean_object* v___f_2110_ = _args[13];
lean_object* v___x_2111_ = _args[14];
lean_object* v_inst_2112_ = _args[15];
lean_object* v_toPure_2113_ = _args[16];
lean_object* v___f_2114_ = _args[17];
lean_object* v_opts_2115_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_2116_; lean_object* v_res_2117_; 
v_collapsed_boxed_2116_ = lean_unbox(v_collapsed_2105_);
v_res_2117_ = l_Lean_withTraceNode_x27___redArg___lam__13(v_k_2097_, v_inst_2098_, v_inst_2099_, v_inst_2100_, v_inst_2101_, v_inst_2102_, v___f_2103_, v_cls_2104_, v_collapsed_boxed_2116_, v_tag_2106_, v_msg_2107_, v_toBind_2108_, v___f_2109_, v___f_2110_, v___x_2111_, v_inst_2112_, v_toPure_2113_, v___f_2114_, v_opts_2115_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg(lean_object* v_inst_2119_, lean_object* v_inst_2120_, lean_object* v_inst_2121_, lean_object* v_inst_2122_, lean_object* v_inst_2123_, lean_object* v_inst_2124_, lean_object* v_inst_2125_, lean_object* v_cls_2126_, lean_object* v_k_2127_, uint8_t v_collapsed_2128_, lean_object* v_tag_2129_){
_start:
{
lean_object* v_toApplicative_2130_; lean_object* v_toFunctor_2131_; lean_object* v_toBind_2132_; lean_object* v_toPure_2133_; lean_object* v_map_2134_; lean_object* v___x_2135_; lean_object* v_getOptionsUnrestricted_2136_; lean_object* v___f_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v_msg_2140_; lean_object* v___f_2141_; lean_object* v___f_2142_; lean_object* v___x_2143_; lean_object* v___f_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v_toApplicative_2130_ = lean_ctor_get(v_inst_2119_, 0);
v_toFunctor_2131_ = lean_ctor_get(v_toApplicative_2130_, 0);
v_toBind_2132_ = lean_ctor_get(v_inst_2119_, 1);
lean_inc_n(v_toBind_2132_, 3);
v_toPure_2133_ = lean_ctor_get(v_toApplicative_2130_, 1);
lean_inc_n(v_toPure_2133_, 5);
v_map_2134_ = lean_ctor_get(v_toFunctor_2131_, 0);
lean_inc(v_map_2134_);
v___x_2135_ = l_Lean_KVMap_instValueBool;
v_getOptionsUnrestricted_2136_ = lean_ctor_get(v_inst_2123_, 1);
lean_inc_n(v_getOptionsUnrestricted_2136_, 2);
lean_dec_ref(v_inst_2123_);
v___f_2137_ = ((lean_object*)(l_Lean_withTraceNode_x27___redArg___closed__0));
v___f_2138_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2138_, 0, v_toPure_2133_);
v___f_2139_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2139_, 0, v_toPure_2133_);
v_msg_2140_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__3), 2, 1);
lean_closure_set(v_msg_2140_, 0, v_toPure_2133_);
v___f_2141_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
lean_inc(v_cls_2126_);
v___f_2142_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_2142_, 0, v_toPure_2133_);
lean_closure_set(v___f_2142_, 1, v_cls_2126_);
lean_closure_set(v___f_2142_, 2, v_toBind_2132_);
lean_closure_set(v___f_2142_, 3, v_getOptionsUnrestricted_2136_);
v___x_2143_ = lean_box(v_collapsed_2128_);
v___f_2144_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_2144_, 0, v_k_2127_);
lean_closure_set(v___f_2144_, 1, v_inst_2120_);
lean_closure_set(v___f_2144_, 2, v_inst_2124_);
lean_closure_set(v___f_2144_, 3, v_inst_2119_);
lean_closure_set(v___f_2144_, 4, v_inst_2121_);
lean_closure_set(v___f_2144_, 5, v_inst_2122_);
lean_closure_set(v___f_2144_, 6, v___f_2141_);
lean_closure_set(v___f_2144_, 7, v_cls_2126_);
lean_closure_set(v___f_2144_, 8, v___x_2143_);
lean_closure_set(v___f_2144_, 9, v_tag_2129_);
lean_closure_set(v___f_2144_, 10, v_msg_2140_);
lean_closure_set(v___f_2144_, 11, v_toBind_2132_);
lean_closure_set(v___f_2144_, 12, v___f_2138_);
lean_closure_set(v___f_2144_, 13, v___f_2139_);
lean_closure_set(v___f_2144_, 14, v___x_2135_);
lean_closure_set(v___f_2144_, 15, v_inst_2125_);
lean_closure_set(v___f_2144_, 16, v_toPure_2133_);
lean_closure_set(v___f_2144_, 17, v___f_2142_);
v___x_2145_ = lean_apply_4(v_toBind_2132_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2136_, v___f_2144_);
v___x_2146_ = lean_apply_4(v_map_2134_, lean_box(0), lean_box(0), v___f_2137_, v___x_2145_);
return v___x_2146_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___boxed(lean_object* v_inst_2147_, lean_object* v_inst_2148_, lean_object* v_inst_2149_, lean_object* v_inst_2150_, lean_object* v_inst_2151_, lean_object* v_inst_2152_, lean_object* v_inst_2153_, lean_object* v_cls_2154_, lean_object* v_k_2155_, lean_object* v_collapsed_2156_, lean_object* v_tag_2157_){
_start:
{
uint8_t v_collapsed_boxed_2158_; lean_object* v_res_2159_; 
v_collapsed_boxed_2158_ = lean_unbox(v_collapsed_2156_);
v_res_2159_ = l_Lean_withTraceNode_x27___redArg(v_inst_2147_, v_inst_2148_, v_inst_2149_, v_inst_2150_, v_inst_2151_, v_inst_2152_, v_inst_2153_, v_cls_2154_, v_k_2155_, v_collapsed_boxed_2158_, v_tag_2157_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27(lean_object* v_00_u03b1_2160_, lean_object* v_m_2161_, lean_object* v_inst_2162_, lean_object* v_inst_2163_, lean_object* v_inst_2164_, lean_object* v_inst_2165_, lean_object* v_inst_2166_, lean_object* v_inst_2167_, lean_object* v_inst_2168_, lean_object* v_cls_2169_, lean_object* v_k_2170_, uint8_t v_collapsed_2171_, lean_object* v_tag_2172_){
_start:
{
lean_object* v_toApplicative_2173_; lean_object* v_toFunctor_2174_; lean_object* v_toBind_2175_; lean_object* v_toPure_2176_; lean_object* v_map_2177_; lean_object* v___x_2178_; lean_object* v_getOptionsUnrestricted_2179_; lean_object* v___f_2180_; lean_object* v___f_2181_; lean_object* v___f_2182_; lean_object* v_msg_2183_; lean_object* v___f_2184_; lean_object* v___f_2185_; lean_object* v___x_2186_; lean_object* v___f_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; 
v_toApplicative_2173_ = lean_ctor_get(v_inst_2162_, 0);
v_toFunctor_2174_ = lean_ctor_get(v_toApplicative_2173_, 0);
v_toBind_2175_ = lean_ctor_get(v_inst_2162_, 1);
lean_inc_n(v_toBind_2175_, 3);
v_toPure_2176_ = lean_ctor_get(v_toApplicative_2173_, 1);
lean_inc_n(v_toPure_2176_, 5);
v_map_2177_ = lean_ctor_get(v_toFunctor_2174_, 0);
lean_inc(v_map_2177_);
v___x_2178_ = l_Lean_KVMap_instValueBool;
v_getOptionsUnrestricted_2179_ = lean_ctor_get(v_inst_2166_, 1);
lean_inc_n(v_getOptionsUnrestricted_2179_, 2);
lean_dec_ref(v_inst_2166_);
v___f_2180_ = ((lean_object*)(l_Lean_withTraceNode_x27___redArg___closed__0));
v___f_2181_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2181_, 0, v_toPure_2176_);
v___f_2182_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2182_, 0, v_toPure_2176_);
v_msg_2183_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__3), 2, 1);
lean_closure_set(v_msg_2183_, 0, v_toPure_2176_);
v___f_2184_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
lean_inc(v_cls_2169_);
v___f_2185_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_2185_, 0, v_toPure_2176_);
lean_closure_set(v___f_2185_, 1, v_cls_2169_);
lean_closure_set(v___f_2185_, 2, v_toBind_2175_);
lean_closure_set(v___f_2185_, 3, v_getOptionsUnrestricted_2179_);
v___x_2186_ = lean_box(v_collapsed_2171_);
v___f_2187_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_2187_, 0, v_k_2170_);
lean_closure_set(v___f_2187_, 1, v_inst_2163_);
lean_closure_set(v___f_2187_, 2, v_inst_2167_);
lean_closure_set(v___f_2187_, 3, v_inst_2162_);
lean_closure_set(v___f_2187_, 4, v_inst_2164_);
lean_closure_set(v___f_2187_, 5, v_inst_2165_);
lean_closure_set(v___f_2187_, 6, v___f_2184_);
lean_closure_set(v___f_2187_, 7, v_cls_2169_);
lean_closure_set(v___f_2187_, 8, v___x_2186_);
lean_closure_set(v___f_2187_, 9, v_tag_2172_);
lean_closure_set(v___f_2187_, 10, v_msg_2183_);
lean_closure_set(v___f_2187_, 11, v_toBind_2175_);
lean_closure_set(v___f_2187_, 12, v___f_2181_);
lean_closure_set(v___f_2187_, 13, v___f_2182_);
lean_closure_set(v___f_2187_, 14, v___x_2178_);
lean_closure_set(v___f_2187_, 15, v_inst_2168_);
lean_closure_set(v___f_2187_, 16, v_toPure_2176_);
lean_closure_set(v___f_2187_, 17, v___f_2185_);
v___x_2188_ = lean_apply_4(v_toBind_2175_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2179_, v___f_2187_);
v___x_2189_ = lean_apply_4(v_map_2177_, lean_box(0), lean_box(0), v___f_2180_, v___x_2188_);
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___boxed(lean_object* v_00_u03b1_2190_, lean_object* v_m_2191_, lean_object* v_inst_2192_, lean_object* v_inst_2193_, lean_object* v_inst_2194_, lean_object* v_inst_2195_, lean_object* v_inst_2196_, lean_object* v_inst_2197_, lean_object* v_inst_2198_, lean_object* v_cls_2199_, lean_object* v_k_2200_, lean_object* v_collapsed_2201_, lean_object* v_tag_2202_){
_start:
{
uint8_t v_collapsed_boxed_2203_; lean_object* v_res_2204_; 
v_collapsed_boxed_2203_ = lean_unbox(v_collapsed_2201_);
v_res_2204_ = l_Lean_withTraceNode_x27(v_00_u03b1_2190_, v_m_2191_, v_inst_2192_, v_inst_2193_, v_inst_2194_, v_inst_2195_, v_inst_2196_, v_inst_2197_, v_inst_2198_, v_cls_2199_, v_k_2200_, v_collapsed_boxed_2203_, v_tag_2202_);
return v_res_2204_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__4(void){
_start:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2213_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__3));
v___x_2214_ = l_Lean_mkAtom(v___x_2213_);
return v___x_2214_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__5(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2215_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__4, &l_Lean_registerTraceClass___auto__1___closed__4_once, _init_l_Lean_registerTraceClass___auto__1___closed__4);
v___x_2216_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2217_ = lean_array_push(v___x_2216_, v___x_2215_);
return v___x_2217_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__6(void){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2218_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__5, &l_Lean_registerTraceClass___auto__1___closed__5_once, _init_l_Lean_registerTraceClass___auto__1___closed__5);
v___x_2219_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__2));
v___x_2220_ = lean_box(2);
v___x_2221_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2221_, 0, v___x_2220_);
lean_ctor_set(v___x_2221_, 1, v___x_2219_);
lean_ctor_set(v___x_2221_, 2, v___x_2218_);
return v___x_2221_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__7(void){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; 
v___x_2222_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__6, &l_Lean_registerTraceClass___auto__1___closed__6_once, _init_l_Lean_registerTraceClass___auto__1___closed__6);
v___x_2223_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13);
v___x_2224_ = lean_array_push(v___x_2223_, v___x_2222_);
return v___x_2224_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__8(void){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___x_2225_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__7, &l_Lean_registerTraceClass___auto__1___closed__7_once, _init_l_Lean_registerTraceClass___auto__1___closed__7);
v___x_2226_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11));
v___x_2227_ = lean_box(2);
v___x_2228_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2227_);
lean_ctor_set(v___x_2228_, 1, v___x_2226_);
lean_ctor_set(v___x_2228_, 2, v___x_2225_);
return v___x_2228_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__9(void){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2229_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__8, &l_Lean_registerTraceClass___auto__1___closed__8_once, _init_l_Lean_registerTraceClass___auto__1___closed__8);
v___x_2230_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2231_ = lean_array_push(v___x_2230_, v___x_2229_);
return v___x_2231_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__10(void){
_start:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2232_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__9, &l_Lean_registerTraceClass___auto__1___closed__9_once, _init_l_Lean_registerTraceClass___auto__1___closed__9);
v___x_2233_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2234_ = lean_box(2);
v___x_2235_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2234_);
lean_ctor_set(v___x_2235_, 1, v___x_2233_);
lean_ctor_set(v___x_2235_, 2, v___x_2232_);
return v___x_2235_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__11(void){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2236_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__10, &l_Lean_registerTraceClass___auto__1___closed__10_once, _init_l_Lean_registerTraceClass___auto__1___closed__10);
v___x_2237_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2238_ = lean_array_push(v___x_2237_, v___x_2236_);
return v___x_2238_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__12(void){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2239_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__11, &l_Lean_registerTraceClass___auto__1___closed__11_once, _init_l_Lean_registerTraceClass___auto__1___closed__11);
v___x_2240_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7));
v___x_2241_ = lean_box(2);
v___x_2242_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2242_, 0, v___x_2241_);
lean_ctor_set(v___x_2242_, 1, v___x_2240_);
lean_ctor_set(v___x_2242_, 2, v___x_2239_);
return v___x_2242_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__13(void){
_start:
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2243_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__12, &l_Lean_registerTraceClass___auto__1___closed__12_once, _init_l_Lean_registerTraceClass___auto__1___closed__12);
v___x_2244_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2245_ = lean_array_push(v___x_2244_, v___x_2243_);
return v___x_2245_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__14(void){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2246_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__13, &l_Lean_registerTraceClass___auto__1___closed__13_once, _init_l_Lean_registerTraceClass___auto__1___closed__13);
v___x_2247_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4));
v___x_2248_ = lean_box(2);
v___x_2249_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2248_);
lean_ctor_set(v___x_2249_, 1, v___x_2247_);
lean_ctor_set(v___x_2249_, 2, v___x_2246_);
return v___x_2249_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1(void){
_start:
{
lean_object* v___x_2250_; 
v___x_2250_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__14, &l_Lean_registerTraceClass___auto__1___closed__14_once, _init_l_Lean_registerTraceClass___auto__1___closed__14);
return v___x_2250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2251_, lean_object* v_x_2252_){
_start:
{
if (!lean_is_scalar(v_x_2252_))
{
lean_object* v_key_2253_; lean_object* v_value_2254_; lean_object* v_tail_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2281_; 
v_key_2253_ = lean_ctor_get(v_x_2252_, 0);
v_value_2254_ = lean_ctor_get(v_x_2252_, 1);
v_tail_2255_ = lean_ctor_get(v_x_2252_, 2);
v_isSharedCheck_2281_ = !lean_is_exclusive(v_x_2252_);
if (v_isSharedCheck_2281_ == 0)
{
v___x_2257_ = v_x_2252_;
v_isShared_2258_ = v_isSharedCheck_2281_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_tail_2255_);
lean_inc(v_value_2254_);
lean_inc(v_key_2253_);
lean_dec(v_x_2252_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2281_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2259_; uint64_t v___y_2261_; 
v___x_2259_ = lean_array_get_size(v_x_2251_);
if (lean_obj_tag(v_key_2253_) == 0)
{
uint64_t v___x_2279_; 
v___x_2279_ = 1723ULL;
v___y_2261_ = v___x_2279_;
goto v___jp_2260_;
}
else
{
uint64_t v_hash_2280_; 
v_hash_2280_ = lean_ctor_get_uint64(v_key_2253_, sizeof(void*)*2);
v___y_2261_ = v_hash_2280_;
goto v___jp_2260_;
}
v___jp_2260_:
{
uint64_t v___x_2262_; uint64_t v___x_2263_; uint64_t v_fold_2264_; uint64_t v___x_2265_; uint64_t v___x_2266_; uint64_t v___x_2267_; size_t v___x_2268_; size_t v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; size_t v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2275_; 
v___x_2262_ = 32ULL;
v___x_2263_ = lean_uint64_shift_right(v___y_2261_, v___x_2262_);
v_fold_2264_ = lean_uint64_xor(v___y_2261_, v___x_2263_);
v___x_2265_ = 16ULL;
v___x_2266_ = lean_uint64_shift_right(v_fold_2264_, v___x_2265_);
v___x_2267_ = lean_uint64_xor(v_fold_2264_, v___x_2266_);
v___x_2268_ = lean_uint64_to_usize(v___x_2267_);
v___x_2269_ = lean_usize_of_nat(v___x_2259_);
v___x_2270_ = ((size_t)1ULL);
v___x_2271_ = lean_usize_sub(v___x_2269_, v___x_2270_);
v___x_2272_ = lean_usize_land(v___x_2268_, v___x_2271_);
v___x_2273_ = lean_array_uget_borrowed(v_x_2251_, v___x_2272_);
lean_inc(v___x_2273_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 2, v___x_2273_);
v___x_2275_ = v___x_2257_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v_key_2253_);
lean_ctor_set(v_reuseFailAlloc_2278_, 1, v_value_2254_);
lean_ctor_set(v_reuseFailAlloc_2278_, 2, v___x_2273_);
v___x_2275_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_array_uset(v_x_2251_, v___x_2272_, v___x_2275_);
v_x_2251_ = v___x_2276_;
v_x_2252_ = v_tail_2255_;
goto _start;
}
}
}
}
else
{
return v_x_2251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(lean_object* v_i_2282_, lean_object* v_source_2283_, lean_object* v_target_2284_){
_start:
{
lean_object* v___x_2285_; uint8_t v___x_2286_; 
v___x_2285_ = lean_array_get_size(v_source_2283_);
v___x_2286_ = lean_nat_dec_lt(v_i_2282_, v___x_2285_);
if (v___x_2286_ == 0)
{
lean_dec_ref(v_source_2283_);
lean_dec(v_i_2282_);
return v_target_2284_;
}
else
{
lean_object* v_xs_2287_; lean_object* v_es_2288_; lean_object* v___x_2289_; lean_object* v_source_2290_; lean_object* v_target_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; 
v_xs_2287_ = lean_ensure_exclusive_array(v_source_2283_);
v_es_2288_ = lean_array_fget_borrowed(v_xs_2287_, v_i_2282_);
v___x_2289_ = lean_box(0);
v_source_2290_ = lean_array_fset_exclusive_no_dec(v_xs_2287_, v_i_2282_, v___x_2289_);
v_target_2291_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(v_target_2284_, v_es_2288_);
v___x_2292_ = lean_unsigned_to_nat(1u);
v___x_2293_ = lean_nat_add(v_i_2282_, v___x_2292_);
lean_dec(v_i_2282_);
v_i_2282_ = v___x_2293_;
v_source_2283_ = v_source_2290_;
v_target_2284_ = v_target_2291_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(lean_object* v_data_2295_){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v_nbuckets_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2296_ = lean_array_get_size(v_data_2295_);
v___x_2297_ = lean_unsigned_to_nat(2u);
v_nbuckets_2298_ = lean_nat_mul(v___x_2296_, v___x_2297_);
v___x_2299_ = lean_unsigned_to_nat(0u);
v___x_2300_ = lean_box(0);
v___x_2301_ = lean_mk_array(v_nbuckets_2298_, v___x_2300_);
v___x_2302_ = lean_array_propagate_mark(v_data_2295_, v___x_2301_);
v___x_2303_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(v___x_2299_, v_data_2295_, v___x_2302_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(lean_object* v_m_2304_, lean_object* v_a_2305_, lean_object* v_b_2306_){
_start:
{
lean_object* v_size_2307_; lean_object* v_buckets_2308_; lean_object* v___x_2309_; uint64_t v___y_2311_; 
v_size_2307_ = lean_ctor_get(v_m_2304_, 0);
v_buckets_2308_ = lean_ctor_get(v_m_2304_, 1);
v___x_2309_ = lean_array_get_size(v_buckets_2308_);
if (lean_obj_tag(v_a_2305_) == 0)
{
uint64_t v___x_2348_; 
v___x_2348_ = 1723ULL;
v___y_2311_ = v___x_2348_;
goto v___jp_2310_;
}
else
{
uint64_t v_hash_2349_; 
v_hash_2349_ = lean_ctor_get_uint64(v_a_2305_, sizeof(void*)*2);
v___y_2311_ = v_hash_2349_;
goto v___jp_2310_;
}
v___jp_2310_:
{
uint64_t v___x_2312_; uint64_t v___x_2313_; uint64_t v_fold_2314_; uint64_t v___x_2315_; uint64_t v___x_2316_; uint64_t v___x_2317_; size_t v___x_2318_; size_t v___x_2319_; size_t v___x_2320_; size_t v___x_2321_; size_t v___x_2322_; lean_object* v_bkt_2323_; uint8_t v___x_2324_; 
v___x_2312_ = 32ULL;
v___x_2313_ = lean_uint64_shift_right(v___y_2311_, v___x_2312_);
v_fold_2314_ = lean_uint64_xor(v___y_2311_, v___x_2313_);
v___x_2315_ = 16ULL;
v___x_2316_ = lean_uint64_shift_right(v_fold_2314_, v___x_2315_);
v___x_2317_ = lean_uint64_xor(v_fold_2314_, v___x_2316_);
v___x_2318_ = lean_uint64_to_usize(v___x_2317_);
v___x_2319_ = lean_usize_of_nat(v___x_2309_);
v___x_2320_ = ((size_t)1ULL);
v___x_2321_ = lean_usize_sub(v___x_2319_, v___x_2320_);
v___x_2322_ = lean_usize_land(v___x_2318_, v___x_2321_);
v_bkt_2323_ = lean_array_uget_borrowed(v_buckets_2308_, v___x_2322_);
v___x_2324_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(v_a_2305_, v_bkt_2323_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2345_; 
lean_inc_ref(v_buckets_2308_);
lean_inc(v_size_2307_);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_m_2304_);
if (v_isSharedCheck_2345_ == 0)
{
lean_object* v_unused_2346_; lean_object* v_unused_2347_; 
v_unused_2346_ = lean_ctor_get(v_m_2304_, 1);
lean_dec(v_unused_2346_);
v_unused_2347_ = lean_ctor_get(v_m_2304_, 0);
lean_dec(v_unused_2347_);
v___x_2326_ = v_m_2304_;
v_isShared_2327_ = v_isSharedCheck_2345_;
goto v_resetjp_2325_;
}
else
{
lean_dec(v_m_2304_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2345_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; lean_object* v_size_x27_2329_; lean_object* v___x_2330_; lean_object* v_buckets_x27_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; uint8_t v___x_2337_; 
v___x_2328_ = lean_unsigned_to_nat(1u);
v_size_x27_2329_ = lean_nat_add(v_size_2307_, v___x_2328_);
lean_dec(v_size_2307_);
lean_inc(v_bkt_2323_);
v___x_2330_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2330_, 0, v_a_2305_);
lean_ctor_set(v___x_2330_, 1, v_b_2306_);
lean_ctor_set(v___x_2330_, 2, v_bkt_2323_);
v_buckets_x27_2331_ = lean_array_uset(v_buckets_2308_, v___x_2322_, v___x_2330_);
v___x_2332_ = lean_unsigned_to_nat(4u);
v___x_2333_ = lean_nat_mul(v_size_x27_2329_, v___x_2332_);
v___x_2334_ = lean_unsigned_to_nat(3u);
v___x_2335_ = lean_nat_div(v___x_2333_, v___x_2334_);
lean_dec(v___x_2333_);
v___x_2336_ = lean_array_get_size(v_buckets_x27_2331_);
v___x_2337_ = lean_nat_dec_le(v___x_2335_, v___x_2336_);
lean_dec(v___x_2335_);
if (v___x_2337_ == 0)
{
lean_object* v_val_2338_; lean_object* v___x_2340_; 
v_val_2338_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(v_buckets_x27_2331_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v_val_2338_);
lean_ctor_set(v___x_2326_, 0, v_size_x27_2329_);
v___x_2340_ = v___x_2326_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v_size_x27_2329_);
lean_ctor_set(v_reuseFailAlloc_2341_, 1, v_val_2338_);
v___x_2340_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
return v___x_2340_;
}
}
else
{
lean_object* v___x_2343_; 
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v_buckets_x27_2331_);
lean_ctor_set(v___x_2326_, 0, v_size_x27_2329_);
v___x_2343_ = v___x_2326_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_size_x27_2329_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_buckets_x27_2331_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
else
{
lean_dec(v_b_2306_);
lean_dec(v_a_2305_);
return v_m_2304_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerTraceClass(lean_object* v_traceClassName_2353_, uint8_t v_inherited_2354_, lean_object* v_ref_2355_){
_start:
{
lean_object* v___x_2357_; lean_object* v_optionName_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2357_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v_optionName_2358_ = l_Lean_Name_append(v___x_2357_, v_traceClassName_2353_);
v___x_2359_ = ((lean_object*)(l_Lean_registerTraceClass___closed__0));
v___x_2360_ = ((lean_object*)(l_Lean_registerTraceClass___closed__1));
v___x_2361_ = lean_box(0);
lean_inc_n(v_optionName_2358_, 2);
v___x_2362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2362_, 0, v_optionName_2358_);
lean_ctor_set(v___x_2362_, 1, v_ref_2355_);
lean_ctor_set(v___x_2362_, 2, v___x_2359_);
lean_ctor_set(v___x_2362_, 3, v___x_2360_);
lean_ctor_set(v___x_2362_, 4, v___x_2361_);
v___x_2363_ = lean_register_option(v_optionName_2358_, v___x_2362_);
if (lean_ptr_tag(v___x_2363_) == 0)
{
lean_dec_ref_known(v___x_2363_, 1);
if (v_inherited_2354_ == 0)
{
lean_object* v___x_2364_; uint8_t v_tag_2365_; 
lean_dec(v_optionName_2358_);
v___x_2364_ = lean_box(0);
v_tag_2365_ = 0;
struct lean_results_1 _res = {v___x_2364_, v_tag_2365_};
return _res;
}
else
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; uint8_t v_tag_2371_; 
v___x_2366_ = l_Lean_inheritedTraceOptions;
v___x_2367_ = lean_st_ref_take(v___x_2366_);
v___x_2368_ = lean_box(0);
v___x_2369_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(v___x_2367_, v_optionName_2358_, v___x_2368_);
v___x_2370_ = lean_st_ref_put(v___x_2366_, v___x_2369_);
v_tag_2371_ = 0;
struct lean_results_1 _res = {v___x_2370_, v_tag_2371_};
return _res;
}
}
else
{
lean_dec(v_optionName_2358_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2363_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2363_);
lean_dec_ref(v___x_2363_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTraceClass___boxed(lean_object* v_traceClassName_2372_, lean_object* v_inherited_2373_, lean_object* v_ref_2374_, lean_object* v_a_2375_){
_start:
{
uint8_t v_inherited_boxed_2376_; lean_object* v_res_2377_; 
v_inherited_boxed_2376_ = lean_unbox(v_inherited_2373_);
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v_traceClassName_2372_, v_inherited_boxed_2376_, v_ref_2374_);
v_res_2377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2377_, 0, _res.v0);
}
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0(lean_object* v_00_u03b2_2378_, lean_object* v_m_2379_, lean_object* v_a_2380_, lean_object* v_b_2381_){
_start:
{
lean_object* v___x_2382_; 
v___x_2382_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(v_m_2379_, v_a_2380_, v_b_2381_);
return v___x_2382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0(lean_object* v_00_u03b2_2383_, lean_object* v_data_2384_){
_start:
{
lean_object* v___x_2385_; 
v___x_2385_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(v_data_2384_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2386_, lean_object* v_i_2387_, lean_object* v_source_2388_, lean_object* v_target_2389_){
_start:
{
lean_object* v___x_2390_; 
v___x_2390_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(v_i_2387_, v_source_2388_, v_target_2389_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2391_, lean_object* v_x_2392_, lean_object* v_x_2393_){
_start:
{
lean_object* v___x_2394_; 
v___x_2394_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2392_, v_x_2393_);
return v___x_2394_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8(void){
_start:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__0));
v___x_2405_ = l_String_toRawSubstring_x27(v___x_2404_);
return v___x_2405_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14(void){
_start:
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___x_2411_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__13));
v___x_2412_ = l_String_toRawSubstring_x27(v___x_2411_);
return v___x_2412_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19(void){
_start:
{
lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___x_2417_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__18));
v___x_2418_ = l_String_toRawSubstring_x27(v___x_2417_);
return v___x_2418_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31(void){
_start:
{
lean_object* v___x_2446_; 
v___x_2446_ = l_Array_mkArray0___redArg();
return v___x_2446_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41(void){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40));
v___x_2473_ = l_String_toRawSubstring_x27(v___x_2472_);
return v___x_2473_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58(void){
_start:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2508_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57));
v___x_2509_ = l_String_toRawSubstring_x27(v___x_2508_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(lean_object* v_id_2531_, lean_object* v_s_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_){
_start:
{
lean_object* v___y_2536_; lean_object* v___y_2537_; lean_object* v___y_2538_; lean_object* v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___y_2542_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v_msg_2632_; lean_object* v_quotContext_2633_; lean_object* v_currMacroScope_2634_; lean_object* v_ref_2635_; lean_object* v___y_2636_; lean_object* v___x_2682_; lean_object* v___x_2683_; uint8_t v___x_2684_; 
lean_inc(v_s_2532_);
v___x_2682_ = l_Lean_Syntax_getKind(v_s_2532_);
v___x_2683_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__49));
v___x_2684_ = lean_name_eq(v___x_2682_, v___x_2683_);
lean_dec(v___x_2682_);
if (v___x_2684_ == 0)
{
lean_object* v_quotContext_2685_; lean_object* v_currMacroScope_2686_; lean_object* v_ref_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; 
v_quotContext_2685_ = lean_ctor_get(v_a_2533_, 1);
v_currMacroScope_2686_ = lean_ctor_get(v_a_2533_, 2);
v_ref_2687_ = lean_ctor_get(v_a_2533_, 5);
v___x_2688_ = l_Lean_SourceInfo_fromRef(v_ref_2687_, v___x_2684_);
v___x_2689_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51));
v___x_2690_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52));
v___x_2691_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5));
lean_inc_n(v___x_2688_, 8);
v___x_2692_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2692_, 0, v___x_2688_);
lean_ctor_set(v___x_2692_, 1, v___x_2691_);
v___x_2693_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7));
v___x_2694_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8);
v___x_2695_ = lean_box(0);
lean_inc_n(v_currMacroScope_2686_, 3);
lean_inc_n(v_quotContext_2685_, 3);
v___x_2696_ = l_Lean_addMacroScope(v_quotContext_2685_, v___x_2695_, v_currMacroScope_2686_);
v___x_2697_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__55));
v___x_2698_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2688_);
lean_ctor_set(v___x_2698_, 1, v___x_2694_);
lean_ctor_set(v___x_2698_, 2, v___x_2696_);
lean_ctor_set(v___x_2698_, 3, v___x_2697_);
v___x_2699_ = l_Lean_Syntax_node1(v___x_2688_, v___x_2693_, v___x_2698_);
v___x_2700_ = l_Lean_Syntax_node2(v___x_2688_, v___x_2690_, v___x_2692_, v___x_2699_);
v___x_2701_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__56));
v___x_2702_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2688_);
lean_ctor_set(v___x_2702_, 1, v___x_2701_);
v___x_2703_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2704_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58);
v___x_2705_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__59));
v___x_2706_ = l_Lean_addMacroScope(v_quotContext_2685_, v___x_2705_, v_currMacroScope_2686_);
v___x_2707_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__64));
v___x_2708_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2708_, 0, v___x_2688_);
lean_ctor_set(v___x_2708_, 1, v___x_2704_);
lean_ctor_set(v___x_2708_, 2, v___x_2706_);
lean_ctor_set(v___x_2708_, 3, v___x_2707_);
v___x_2709_ = l_Lean_Syntax_node1(v___x_2688_, v___x_2703_, v___x_2708_);
v___x_2710_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16));
v___x_2711_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2688_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
v___x_2712_ = l_Lean_Syntax_node5(v___x_2688_, v___x_2689_, v___x_2700_, v_s_2532_, v___x_2702_, v___x_2709_, v___x_2711_);
v_msg_2632_ = v___x_2712_;
v_quotContext_2633_ = v_quotContext_2685_;
v_currMacroScope_2634_ = v_currMacroScope_2686_;
v_ref_2635_ = v_ref_2687_;
v___y_2636_ = v_a_2534_;
goto v___jp_2631_;
}
else
{
lean_object* v_quotContext_2713_; lean_object* v_currMacroScope_2714_; lean_object* v_ref_2715_; uint8_t v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; 
v_quotContext_2713_ = lean_ctor_get(v_a_2533_, 1);
v_currMacroScope_2714_ = lean_ctor_get(v_a_2533_, 2);
v_ref_2715_ = lean_ctor_get(v_a_2533_, 5);
v___x_2716_ = 0;
v___x_2717_ = l_Lean_SourceInfo_fromRef(v_ref_2715_, v___x_2716_);
v___x_2718_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66));
v___x_2719_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__67));
lean_inc(v___x_2717_);
v___x_2720_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2720_, 0, v___x_2717_);
lean_ctor_set(v___x_2720_, 1, v___x_2719_);
v___x_2721_ = l_Lean_Syntax_node2(v___x_2717_, v___x_2718_, v___x_2720_, v_s_2532_);
lean_inc(v_currMacroScope_2714_);
lean_inc(v_quotContext_2713_);
v_msg_2632_ = v___x_2721_;
v_quotContext_2633_ = v_quotContext_2713_;
v_currMacroScope_2634_ = v_currMacroScope_2714_;
v_ref_2635_ = v_ref_2715_;
v___y_2636_ = v_a_2534_;
goto v___jp_2631_;
}
v___jp_2535_:
{
lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
lean_inc_n(v___y_2558_, 8);
lean_inc(v___y_2544_);
lean_inc_n(v___y_2555_, 30);
v___x_2560_ = l_Lean_Syntax_node5(v___y_2555_, v___y_2544_, v___y_2546_, v___y_2558_, v___y_2558_, v___y_2537_, v___y_2559_);
lean_inc(v___y_2539_);
v___x_2561_ = l_Lean_Syntax_node1(v___y_2555_, v___y_2539_, v___x_2560_);
lean_inc(v___y_2540_);
v___x_2562_ = l_Lean_Syntax_node4(v___y_2555_, v___y_2540_, v___y_2551_, v___y_2558_, v___y_2553_, v___x_2561_);
lean_inc_n(v___y_2538_, 3);
v___x_2563_ = l_Lean_Syntax_node2(v___y_2555_, v___y_2538_, v___x_2562_, v___y_2558_);
v___x_2564_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__0));
lean_inc_ref_n(v___y_2550_, 7);
lean_inc_ref_n(v___y_2557_, 7);
lean_inc_ref_n(v___y_2556_, 10);
v___x_2565_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2564_);
v___x_2566_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__1));
v___x_2567_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___y_2555_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
v___x_2568_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__2));
v___x_2569_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2568_);
v___x_2570_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__3));
v___x_2571_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2570_);
v___x_2572_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4));
v___x_2573_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2572_);
v___x_2574_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5));
v___x_2575_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___y_2555_);
lean_ctor_set(v___x_2575_, 1, v___x_2574_);
v___x_2576_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7));
v___x_2577_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8);
v___x_2578_ = lean_box(0);
lean_inc_n(v___y_2547_, 2);
lean_inc_n(v___y_2548_, 2);
v___x_2579_ = l_Lean_addMacroScope(v___y_2548_, v___x_2578_, v___y_2547_);
v___x_2580_ = l_Lean_Name_mkStr1(v___y_2556_);
v___x_2581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2580_);
lean_inc_n(v___y_2552_, 2);
v___x_2582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2582_, 0, v___x_2581_);
lean_ctor_set(v___x_2582_, 1, v___y_2552_);
v___x_2583_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2583_, 0, v___y_2555_);
lean_ctor_set(v___x_2583_, 1, v___x_2577_);
lean_ctor_set(v___x_2583_, 2, v___x_2579_);
lean_ctor_set(v___x_2583_, 3, v___x_2582_);
v___x_2584_ = l_Lean_Syntax_node1(v___y_2555_, v___x_2576_, v___x_2583_);
v___x_2585_ = l_Lean_Syntax_node2(v___y_2555_, v___x_2573_, v___x_2575_, v___x_2584_);
v___x_2586_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__9));
v___x_2587_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2586_);
v___x_2588_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__10));
v___x_2589_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2589_, 0, v___y_2555_);
lean_ctor_set(v___x_2589_, 1, v___x_2588_);
v___x_2590_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__11));
v___x_2591_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2590_);
v___x_2592_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__12));
v___x_2593_ = l_Lean_Name_mkStr4(v___y_2556_, v___y_2557_, v___y_2550_, v___x_2592_);
v___x_2594_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14);
v___x_2595_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__15));
v___x_2596_ = l_Lean_Name_mkStr2(v___y_2556_, v___x_2595_);
lean_inc(v___x_2596_);
v___x_2597_ = l_Lean_addMacroScope(v___y_2548_, v___x_2596_, v___y_2547_);
v___x_2598_ = lean_box(0);
v___x_2599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2599_, 0, v___x_2596_);
lean_ctor_set(v___x_2599_, 1, v___x_2598_);
v___x_2600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
lean_ctor_set(v___x_2600_, 1, v___y_2552_);
v___x_2601_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2601_, 0, v___y_2555_);
lean_ctor_set(v___x_2601_, 1, v___x_2594_);
lean_ctor_set(v___x_2601_, 2, v___x_2597_);
lean_ctor_set(v___x_2601_, 3, v___x_2600_);
lean_inc(v___y_2543_);
lean_inc_n(v___y_2554_, 4);
v___x_2602_ = l_Lean_Syntax_node1(v___y_2555_, v___y_2554_, v___y_2543_);
lean_inc(v___x_2593_);
v___x_2603_ = l_Lean_Syntax_node2(v___y_2555_, v___x_2593_, v___x_2601_, v___x_2602_);
lean_inc(v___x_2591_);
v___x_2604_ = l_Lean_Syntax_node1(v___y_2555_, v___x_2591_, v___x_2603_);
v___x_2605_ = l_Lean_Syntax_node2(v___y_2555_, v___x_2587_, v___x_2589_, v___x_2604_);
v___x_2606_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16));
v___x_2607_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2607_, 0, v___y_2555_);
lean_ctor_set(v___x_2607_, 1, v___x_2606_);
v___x_2608_ = l_Lean_Syntax_node3(v___y_2555_, v___x_2571_, v___x_2585_, v___x_2605_, v___x_2607_);
v___x_2609_ = l_Lean_Syntax_node2(v___y_2555_, v___x_2569_, v___y_2558_, v___x_2608_);
v___x_2610_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__17));
v___x_2611_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___y_2555_);
lean_ctor_set(v___x_2611_, 1, v___x_2610_);
v___x_2612_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19);
v___x_2613_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__20));
v___x_2614_ = l_Lean_Name_mkStr2(v___y_2556_, v___x_2613_);
lean_inc(v___x_2614_);
v___x_2615_ = l_Lean_addMacroScope(v___y_2548_, v___x_2614_, v___y_2547_);
v___x_2616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2614_);
lean_ctor_set(v___x_2616_, 1, v___x_2598_);
v___x_2617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2616_);
lean_ctor_set(v___x_2617_, 1, v___y_2552_);
v___x_2618_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2618_, 0, v___y_2555_);
lean_ctor_set(v___x_2618_, 1, v___x_2612_);
lean_ctor_set(v___x_2618_, 2, v___x_2615_);
lean_ctor_set(v___x_2618_, 3, v___x_2617_);
v___x_2619_ = l_Lean_Syntax_node2(v___y_2555_, v___y_2554_, v___y_2543_, v___y_2549_);
v___x_2620_ = l_Lean_Syntax_node2(v___y_2555_, v___x_2593_, v___x_2618_, v___x_2619_);
v___x_2621_ = l_Lean_Syntax_node1(v___y_2555_, v___x_2591_, v___x_2620_);
v___x_2622_ = l_Lean_Syntax_node2(v___y_2555_, v___y_2538_, v___x_2621_, v___y_2558_);
v___x_2623_ = l_Lean_Syntax_node1(v___y_2555_, v___y_2554_, v___x_2622_);
lean_inc_n(v___y_2541_, 2);
v___x_2624_ = l_Lean_Syntax_node1(v___y_2555_, v___y_2541_, v___x_2623_);
v___x_2625_ = l_Lean_Syntax_node6(v___y_2555_, v___x_2565_, v___x_2567_, v___x_2609_, v___x_2611_, v___x_2624_, v___y_2558_, v___y_2558_);
v___x_2626_ = l_Lean_Syntax_node2(v___y_2555_, v___y_2538_, v___x_2625_, v___y_2558_);
v___x_2627_ = l_Lean_Syntax_node2(v___y_2555_, v___y_2554_, v___x_2563_, v___x_2626_);
v___x_2628_ = l_Lean_Syntax_node1(v___y_2555_, v___y_2541_, v___x_2627_);
lean_inc(v___y_2536_);
v___x_2629_ = l_Lean_Syntax_node2(v___y_2555_, v___y_2536_, v___y_2545_, v___x_2628_);
v___x_2630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2629_);
lean_ctor_set(v___x_2630_, 1, v___y_2542_);
return v___x_2630_;
}
v___jp_2631_:
{
uint8_t v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
v___x_2637_ = 0;
v___x_2638_ = l_Lean_SourceInfo_fromRef(v_ref_2635_, v___x_2637_);
v___x_2639_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0));
v___x_2640_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1));
v___x_2641_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__0));
v___x_2642_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22));
v___x_2643_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__23));
lean_inc_n(v___x_2638_, 7);
v___x_2644_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2638_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
v___x_2645_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25));
v___x_2646_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2647_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27));
v___x_2648_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29));
v___x_2649_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__30));
v___x_2650_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___x_2638_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
v___x_2651_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31);
v___x_2652_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2638_);
lean_ctor_set(v___x_2652_, 1, v___x_2646_);
lean_ctor_set(v___x_2652_, 2, v___x_2651_);
v___x_2653_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33));
lean_inc_ref(v___x_2652_);
v___x_2654_ = l_Lean_Syntax_node1(v___x_2638_, v___x_2653_, v___x_2652_);
v___x_2655_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35));
v___x_2656_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37));
v___x_2657_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39));
v___x_2658_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41);
v___x_2659_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__42));
lean_inc(v_currMacroScope_2634_);
lean_inc(v_quotContext_2633_);
v___x_2660_ = l_Lean_addMacroScope(v_quotContext_2633_, v___x_2659_, v_currMacroScope_2634_);
v___x_2661_ = lean_box(0);
v___x_2662_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2638_);
lean_ctor_set(v___x_2662_, 1, v___x_2658_);
lean_ctor_set(v___x_2662_, 2, v___x_2660_);
lean_ctor_set(v___x_2662_, 3, v___x_2661_);
lean_inc_ref(v___x_2662_);
v___x_2663_ = l_Lean_Syntax_node1(v___x_2638_, v___x_2657_, v___x_2662_);
v___x_2664_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__43));
v___x_2665_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2638_);
lean_ctor_set(v___x_2665_, 1, v___x_2664_);
v___x_2666_ = l_Lean_Syntax_getId(v_id_2531_);
v___x_2667_ = l_Lean_Name_eraseMacroScopes(v___x_2666_);
lean_dec(v___x_2666_);
lean_inc(v___x_2667_);
v___x_2668_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_2661_, v___x_2667_);
if (!lean_is_scalar(v___x_2668_))
{
lean_object* v_val_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; 
lean_dec(v___x_2667_);
v_val_2670_ = lean_ctor_get(v___x_2668_, 0);
lean_inc(v_val_2670_);
lean_dec_ref_known(v___x_2668_, 1);
v___x_2671_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45));
v___x_2672_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__46));
v___x_2673_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__47));
v___x_2674_ = lean_string_intercalate(v___x_2673_, v_val_2670_);
v___x_2675_ = lean_string_append(v___x_2672_, v___x_2674_);
lean_dec_ref(v___x_2674_);
v___x_2676_ = lean_box(2);
v___x_2677_ = l_Lean_Syntax_mkNameLit(v___x_2675_, v___x_2676_);
v___x_2678_ = lean_unsigned_to_nat(1u);
v___x_2679_ = lean_mk_empty_array_with_capacity(v___x_2678_);
v___x_2680_ = lean_array_push(v___x_2679_, v___x_2677_);
v___x_2681_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2676_);
lean_ctor_set(v___x_2681_, 1, v___x_2671_);
lean_ctor_set(v___x_2681_, 2, v___x_2680_);
v___y_2536_ = v___x_2642_;
v___y_2537_ = v___x_2665_;
v___y_2538_ = v___x_2647_;
v___y_2539_ = v___x_2655_;
v___y_2540_ = v___x_2648_;
v___y_2541_ = v___x_2645_;
v___y_2542_ = v___y_2636_;
v___y_2543_ = v___x_2662_;
v___y_2544_ = v___x_2656_;
v___y_2545_ = v___x_2644_;
v___y_2546_ = v___x_2663_;
v___y_2547_ = v_currMacroScope_2634_;
v___y_2548_ = v_quotContext_2633_;
v___y_2549_ = v_msg_2632_;
v___y_2550_ = v___x_2641_;
v___y_2551_ = v___x_2650_;
v___y_2552_ = v___x_2661_;
v___y_2553_ = v___x_2654_;
v___y_2554_ = v___x_2646_;
v___y_2555_ = v___x_2638_;
v___y_2556_ = v___x_2639_;
v___y_2557_ = v___x_2640_;
v___y_2558_ = v___x_2652_;
v___y_2559_ = v___x_2681_;
goto v___jp_2535_;
}
else
{
lean_object* v___x_2669_; 
v___x_2669_ = l_Lean_quoteNameMk(v___x_2667_);
v___y_2536_ = v___x_2642_;
v___y_2537_ = v___x_2665_;
v___y_2538_ = v___x_2647_;
v___y_2539_ = v___x_2655_;
v___y_2540_ = v___x_2648_;
v___y_2541_ = v___x_2645_;
v___y_2542_ = v___y_2636_;
v___y_2543_ = v___x_2662_;
v___y_2544_ = v___x_2656_;
v___y_2545_ = v___x_2644_;
v___y_2546_ = v___x_2663_;
v___y_2547_ = v_currMacroScope_2634_;
v___y_2548_ = v_quotContext_2633_;
v___y_2549_ = v_msg_2632_;
v___y_2550_ = v___x_2641_;
v___y_2551_ = v___x_2650_;
v___y_2552_ = v___x_2661_;
v___y_2553_ = v___x_2654_;
v___y_2554_ = v___x_2646_;
v___y_2555_ = v___x_2638_;
v___y_2556_ = v___x_2639_;
v___y_2557_ = v___x_2640_;
v___y_2558_ = v___x_2652_;
v___y_2559_ = v___x_2669_;
goto v___jp_2535_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___boxed(lean_object* v_id_2722_, lean_object* v_s_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(v_id_2722_, v_s_2723_, v_a_2724_, v_a_2725_);
lean_dec_ref(v_a_2724_);
lean_dec(v_id_2722_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(lean_object* v_x_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_){
_start:
{
lean_object* v___x_2784_; uint8_t v___x_2785_; 
v___x_2784_ = ((lean_object*)(l_Lean_doElemTrace_x5b___x5d_____00__closed__1));
lean_inc(v_x_2781_);
v___x_2785_ = l_Lean_Syntax_isOfKind(v_x_2781_, v___x_2784_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
lean_dec(v_x_2781_);
v___x_2786_ = lean_box(1);
v___x_2787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
lean_ctor_set(v___x_2787_, 1, v_a_2783_);
return v___x_2787_;
}
else
{
lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v_a_2793_; lean_object* v_a_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2801_; 
v___x_2788_ = lean_unsigned_to_nat(1u);
v___x_2789_ = l_Lean_Syntax_getArg(v_x_2781_, v___x_2788_);
v___x_2790_ = lean_unsigned_to_nat(3u);
v___x_2791_ = l_Lean_Syntax_getArg(v_x_2781_, v___x_2790_);
lean_dec(v_x_2781_);
v___x_2792_ = l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(v___x_2789_, v___x_2791_, v_a_2782_, v_a_2783_);
lean_dec(v___x_2789_);
v_a_2793_ = lean_ctor_get(v___x_2792_, 0);
v_a_2794_ = lean_ctor_get(v___x_2792_, 1);
v_isSharedCheck_2801_ = !lean_is_exclusive(v___x_2792_);
if (v_isSharedCheck_2801_ == 0)
{
v___x_2796_ = v___x_2792_;
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_a_2794_);
lean_inc(v_a_2793_);
lean_dec(v___x_2792_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___x_2799_; 
if (v_isShared_2797_ == 0)
{
v___x_2799_ = v___x_2796_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v_a_2793_);
lean_ctor_set(v_reuseFailAlloc_2800_, 1, v_a_2794_);
v___x_2799_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
return v___x_2799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1___boxed(lean_object* v_x_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_){
_start:
{
lean_object* v_res_2805_; 
v_res_2805_ = l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(v_x_2802_, v_a_2803_, v_a_2804_);
lean_dec_ref(v_a_2803_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(lean_object* v_inst_2806_, lean_object* v_inst_2807_, lean_object* v_inst_2808_, lean_object* v_inst_2809_, lean_object* v_always_2810_, lean_object* v_inst_2811_, lean_object* v_cls_2812_, uint8_t v_collapsed_2813_, lean_object* v_tag_2814_, lean_object* v_opts_2815_, uint8_t v_clsEnabled_2816_, lean_object* v_oldTraces_2817_, lean_object* v_ref_2818_, lean_object* v_msg_2819_, lean_object* v_resStartStop_2820_){
_start:
{
lean_object* v___x_2821_; lean_object* v_toBind_2822_; lean_object* v___x_2823_; lean_object* v_snd_2824_; lean_object* v_fst_2825_; lean_object* v_fst_2826_; lean_object* v_snd_2827_; lean_object* v___f_2828_; lean_object* v___f_2829_; lean_object* v_data_2831_; lean_object* v___x_2834_; lean_object* v___x_2835_; uint8_t v___y_2846_; double v___y_2851_; uint8_t v___x_2856_; 
v___x_2821_ = l_Lean_KVMap_instValueBool;
v_toBind_2822_ = lean_ctor_get(v_inst_2806_, 1);
lean_inc(v_toBind_2822_);
v___x_2823_ = l_instMonadExceptOfMonadExceptOf___redArg(v_always_2810_);
v_snd_2824_ = lean_ctor_get(v_resStartStop_2820_, 1);
lean_inc(v_snd_2824_);
v_fst_2825_ = lean_ctor_get(v_resStartStop_2820_, 0);
lean_inc_n(v_fst_2825_, 2);
lean_dec_ref(v_resStartStop_2820_);
v_fst_2826_ = lean_ctor_get(v_snd_2824_, 0);
lean_inc(v_fst_2826_);
v_snd_2827_ = lean_ctor_get(v_snd_2824_, 1);
lean_inc(v_snd_2827_);
lean_dec(v_snd_2824_);
lean_inc_ref(v_oldTraces_2817_);
v___f_2828_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2828_, 0, v_oldTraces_2817_);
lean_inc_ref(v_inst_2806_);
v___f_2829_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2829_, 0, v_inst_2806_);
lean_closure_set(v___f_2829_, 1, v___x_2823_);
lean_closure_set(v___f_2829_, 2, v_fst_2825_);
v___x_2834_ = l_Lean_trace_profiler;
v___x_2835_ = l_Lean_Option_get___redArg(v___x_2821_, v_opts_2815_, v___x_2834_);
v___x_2856_ = lean_unbox(v___x_2835_);
if (v___x_2856_ == 0)
{
uint8_t v___x_2857_; 
v___x_2857_ = lean_unbox(v___x_2835_);
v___y_2846_ = v___x_2857_;
goto v___jp_2845_;
}
else
{
lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; uint8_t v___x_2861_; 
v___x_2858_ = l_Lean_KVMap_instValueNat;
v___x_2859_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2860_ = l_Lean_Option_get___redArg(v___x_2821_, v_opts_2815_, v___x_2859_);
v___x_2861_ = lean_unbox(v___x_2860_);
lean_dec(v___x_2860_);
if (v___x_2861_ == 0)
{
lean_object* v___x_2862_; lean_object* v___x_2863_; double v___x_2864_; double v___x_2865_; double v___x_2866_; 
v___x_2862_ = l_Lean_trace_profiler_threshold;
v___x_2863_ = l_Lean_Option_get___redArg(v___x_2858_, v_opts_2815_, v___x_2862_);
v___x_2864_ = lean_float_of_nat(v___x_2863_);
lean_dec(v___x_2863_);
v___x_2865_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2866_ = lean_float_div(v___x_2864_, v___x_2865_);
v___y_2851_ = v___x_2866_;
goto v___jp_2850_;
}
else
{
lean_object* v___x_2867_; lean_object* v___x_2868_; double v___x_2869_; 
v___x_2867_ = l_Lean_trace_profiler_threshold;
v___x_2868_ = l_Lean_Option_get___redArg(v___x_2858_, v_opts_2815_, v___x_2867_);
v___x_2869_ = lean_float_of_nat(v___x_2868_);
lean_dec(v___x_2868_);
v___y_2851_ = v___x_2869_;
goto v___jp_2850_;
}
}
v___jp_2830_:
{
lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2832_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_2806_, v_inst_2807_, v_inst_2808_, v_inst_2809_, v_oldTraces_2817_, v_data_2831_, v_ref_2818_, v_msg_2819_);
v___x_2833_ = lean_apply_4(v_toBind_2822_, lean_box(0), lean_box(0), v___x_2832_, v___f_2829_);
return v___x_2833_;
}
v___jp_2836_:
{
lean_object* v_result_2837_; lean_object* v___x_2838_; double v___x_2839_; lean_object* v_data_2840_; uint8_t v___x_2841_; 
v_result_2837_ = lean_apply_1(v_inst_2811_, v_fst_2825_);
v___x_2838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2838_, 0, v_result_2837_);
v___x_2839_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2814_);
lean_inc_ref(v___x_2838_);
lean_inc(v_cls_2812_);
v_data_2840_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2840_, 0, v_cls_2812_);
lean_ctor_set(v_data_2840_, 1, v___x_2838_);
lean_ctor_set(v_data_2840_, 2, v_tag_2814_);
lean_ctor_set_float(v_data_2840_, sizeof(void*)*3, v___x_2839_);
lean_ctor_set_float(v_data_2840_, sizeof(void*)*3 + 8, v___x_2839_);
lean_ctor_set_uint8(v_data_2840_, sizeof(void*)*3 + 16, v_collapsed_2813_);
v___x_2841_ = lean_unbox(v___x_2835_);
lean_dec(v___x_2835_);
if (v___x_2841_ == 0)
{
lean_dec_ref_known(v___x_2838_, 1);
lean_dec(v_snd_2827_);
lean_dec(v_fst_2826_);
lean_dec_ref(v_tag_2814_);
lean_dec(v_cls_2812_);
v_data_2831_ = v_data_2840_;
goto v___jp_2830_;
}
else
{
lean_object* v_data_2842_; double v___x_2843_; double v___x_2844_; 
lean_dec_ref_known(v_data_2840_, 3);
v_data_2842_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2842_, 0, v_cls_2812_);
lean_ctor_set(v_data_2842_, 1, v___x_2838_);
lean_ctor_set(v_data_2842_, 2, v_tag_2814_);
v___x_2843_ = lean_unbox_float(v_fst_2826_);
lean_dec(v_fst_2826_);
lean_ctor_set_float(v_data_2842_, sizeof(void*)*3, v___x_2843_);
v___x_2844_ = lean_unbox_float(v_snd_2827_);
lean_dec(v_snd_2827_);
lean_ctor_set_float(v_data_2842_, sizeof(void*)*3 + 8, v___x_2844_);
lean_ctor_set_uint8(v_data_2842_, sizeof(void*)*3 + 16, v_collapsed_2813_);
v_data_2831_ = v_data_2842_;
goto v___jp_2830_;
}
}
v___jp_2845_:
{
if (v_clsEnabled_2816_ == 0)
{
if (v___y_2846_ == 0)
{
lean_object* v_modifyTraceState_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; 
lean_dec(v___x_2835_);
lean_dec(v_snd_2827_);
lean_dec(v_fst_2826_);
lean_dec(v_fst_2825_);
lean_dec_ref(v_msg_2819_);
lean_dec(v_ref_2818_);
lean_dec_ref(v_oldTraces_2817_);
lean_dec_ref(v_tag_2814_);
lean_dec(v_cls_2812_);
lean_dec_ref(v_inst_2811_);
lean_dec(v_inst_2809_);
lean_dec_ref(v_inst_2808_);
lean_dec_ref(v_inst_2806_);
v_modifyTraceState_2847_ = lean_ctor_get(v_inst_2807_, 0);
lean_inc(v_modifyTraceState_2847_);
lean_dec_ref(v_inst_2807_);
v___x_2848_ = lean_apply_1(v_modifyTraceState_2847_, v___f_2828_);
v___x_2849_ = lean_apply_4(v_toBind_2822_, lean_box(0), lean_box(0), v___x_2848_, v___f_2829_);
return v___x_2849_;
}
else
{
lean_dec_ref(v___f_2828_);
goto v___jp_2836_;
}
}
else
{
lean_dec_ref(v___f_2828_);
goto v___jp_2836_;
}
}
v___jp_2850_:
{
double v___x_2852_; double v___x_2853_; double v___x_2854_; uint8_t v___x_2855_; 
v___x_2852_ = lean_unbox_float(v_snd_2827_);
v___x_2853_ = lean_unbox_float(v_fst_2826_);
v___x_2854_ = lean_float_sub(v___x_2852_, v___x_2853_);
v___x_2855_ = lean_float_decLt(v___y_2851_, v___x_2854_);
v___y_2846_ = v___x_2855_;
goto v___jp_2845_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg___boxed(lean_object* v_inst_2870_, lean_object* v_inst_2871_, lean_object* v_inst_2872_, lean_object* v_inst_2873_, lean_object* v_always_2874_, lean_object* v_inst_2875_, lean_object* v_cls_2876_, lean_object* v_collapsed_2877_, lean_object* v_tag_2878_, lean_object* v_opts_2879_, lean_object* v_clsEnabled_2880_, lean_object* v_oldTraces_2881_, lean_object* v_ref_2882_, lean_object* v_msg_2883_, lean_object* v_resStartStop_2884_){
_start:
{
uint8_t v_collapsed_boxed_2885_; uint8_t v_clsEnabled_boxed_2886_; lean_object* v_res_2887_; 
v_collapsed_boxed_2885_ = lean_unbox(v_collapsed_2877_);
v_clsEnabled_boxed_2886_ = lean_unbox(v_clsEnabled_2880_);
v_res_2887_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2870_, v_inst_2871_, v_inst_2872_, v_inst_2873_, v_always_2874_, v_inst_2875_, v_cls_2876_, v_collapsed_boxed_2885_, v_tag_2878_, v_opts_2879_, v_clsEnabled_boxed_2886_, v_oldTraces_2881_, v_ref_2882_, v_msg_2883_, v_resStartStop_2884_);
lean_dec_ref(v_opts_2879_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(lean_object* v_00_u03b1_2888_, lean_object* v_m_2889_, lean_object* v_inst_2890_, lean_object* v_inst_2891_, lean_object* v_00_u03b5_2892_, lean_object* v_inst_2893_, lean_object* v_inst_2894_, lean_object* v_always_2895_, lean_object* v_inst_2896_, lean_object* v_cls_2897_, uint8_t v_collapsed_2898_, lean_object* v_tag_2899_, lean_object* v_opts_2900_, uint8_t v_clsEnabled_2901_, lean_object* v_oldTraces_2902_, lean_object* v_ref_2903_, lean_object* v_msg_2904_, lean_object* v_resStartStop_2905_){
_start:
{
lean_object* v___x_2906_; 
v___x_2906_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2890_, v_inst_2891_, v_inst_2893_, v_inst_2894_, v_always_2895_, v_inst_2896_, v_cls_2897_, v_collapsed_2898_, v_tag_2899_, v_opts_2900_, v_clsEnabled_2901_, v_oldTraces_2902_, v_ref_2903_, v_msg_2904_, v_resStartStop_2905_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___boxed(lean_object** _args){
lean_object* v_00_u03b1_2907_ = _args[0];
lean_object* v_m_2908_ = _args[1];
lean_object* v_inst_2909_ = _args[2];
lean_object* v_inst_2910_ = _args[3];
lean_object* v_00_u03b5_2911_ = _args[4];
lean_object* v_inst_2912_ = _args[5];
lean_object* v_inst_2913_ = _args[6];
lean_object* v_always_2914_ = _args[7];
lean_object* v_inst_2915_ = _args[8];
lean_object* v_cls_2916_ = _args[9];
lean_object* v_collapsed_2917_ = _args[10];
lean_object* v_tag_2918_ = _args[11];
lean_object* v_opts_2919_ = _args[12];
lean_object* v_clsEnabled_2920_ = _args[13];
lean_object* v_oldTraces_2921_ = _args[14];
lean_object* v_ref_2922_ = _args[15];
lean_object* v_msg_2923_ = _args[16];
lean_object* v_resStartStop_2924_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_2925_; uint8_t v_clsEnabled_boxed_2926_; lean_object* v_res_2927_; 
v_collapsed_boxed_2925_ = lean_unbox(v_collapsed_2917_);
v_clsEnabled_boxed_2926_ = lean_unbox(v_clsEnabled_2920_);
v_res_2927_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(v_00_u03b1_2907_, v_m_2908_, v_inst_2909_, v_inst_2910_, v_00_u03b5_2911_, v_inst_2912_, v_inst_2913_, v_always_2914_, v_inst_2915_, v_cls_2916_, v_collapsed_boxed_2925_, v_tag_2918_, v_opts_2919_, v_clsEnabled_boxed_2926_, v_oldTraces_2921_, v_ref_2922_, v_msg_2923_, v_resStartStop_2924_);
lean_dec_ref(v_opts_2919_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__0(lean_object* v_inst_2928_, lean_object* v_____do__lift_2929_){
_start:
{
lean_object* v___x_2930_; 
v___x_2930_ = lean_apply_1(v_inst_2928_, v_____do__lift_2929_);
return v___x_2930_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1(lean_object* v_inst_2931_, lean_object* v_inst_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_always_2935_, lean_object* v_inst_2936_, lean_object* v_cls_2937_, uint8_t v_collapsed_2938_, lean_object* v_tag_2939_, lean_object* v_opts_2940_, uint8_t v_clsEnabled_2941_, lean_object* v_oldTraces_2942_, lean_object* v_ref_2943_, lean_object* v_msg_2944_, lean_object* v_resStartStop_2945_){
_start:
{
lean_object* v___x_2946_; 
v___x_2946_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2931_, v_inst_2932_, v_inst_2933_, v_inst_2934_, v_always_2935_, v_inst_2936_, v_cls_2937_, v_collapsed_2938_, v_tag_2939_, v_opts_2940_, v_clsEnabled_2941_, v_oldTraces_2942_, v_ref_2943_, v_msg_2944_, v_resStartStop_2945_);
return v___x_2946_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1___boxed(lean_object* v_inst_2947_, lean_object* v_inst_2948_, lean_object* v_inst_2949_, lean_object* v_inst_2950_, lean_object* v_always_2951_, lean_object* v_inst_2952_, lean_object* v_cls_2953_, lean_object* v_collapsed_2954_, lean_object* v_tag_2955_, lean_object* v_opts_2956_, lean_object* v_clsEnabled_2957_, lean_object* v_oldTraces_2958_, lean_object* v_ref_2959_, lean_object* v_msg_2960_, lean_object* v_resStartStop_2961_){
_start:
{
uint8_t v_collapsed_boxed_2962_; uint8_t v_clsEnabled_boxed_2963_; lean_object* v_res_2964_; 
v_collapsed_boxed_2962_ = lean_unbox(v_collapsed_2954_);
v_clsEnabled_boxed_2963_ = lean_unbox(v_clsEnabled_2957_);
v_res_2964_ = l_Lean_withTraceNodeBefore___redArg___lam__1(v_inst_2947_, v_inst_2948_, v_inst_2949_, v_inst_2950_, v_always_2951_, v_inst_2952_, v_cls_2953_, v_collapsed_boxed_2962_, v_tag_2955_, v_opts_2956_, v_clsEnabled_boxed_2963_, v_oldTraces_2958_, v_ref_2959_, v_msg_2960_, v_resStartStop_2961_);
lean_dec_ref(v_opts_2956_);
return v_res_2964_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10(lean_object* v_always_2965_, lean_object* v_inst_2966_, lean_object* v_inst_2967_, lean_object* v_inst_2968_, lean_object* v_inst_2969_, lean_object* v_inst_2970_, lean_object* v_cls_2971_, uint8_t v_collapsed_2972_, lean_object* v_tag_2973_, lean_object* v_opts_2974_, uint8_t v_clsEnabled_2975_, lean_object* v_oldTraces_2976_, lean_object* v_ref_2977_, lean_object* v_toPure_2978_, lean_object* v_toBind_2979_, lean_object* v_k_2980_, lean_object* v___x_2981_, lean_object* v_inst_2982_, lean_object* v_msg_2983_){
_start:
{
lean_object* v_tryCatch_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___f_2987_; lean_object* v___f_2988_; lean_object* v___f_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; uint8_t v___x_2994_; 
v_tryCatch_2984_ = lean_ctor_get(v_always_2965_, 1);
lean_inc(v_tryCatch_2984_);
v___x_2985_ = lean_box(v_collapsed_2972_);
v___x_2986_ = lean_box(v_clsEnabled_2975_);
lean_inc_ref(v_opts_2974_);
v___f_2987_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__1___boxed), 15, 14);
lean_closure_set(v___f_2987_, 0, v_inst_2966_);
lean_closure_set(v___f_2987_, 1, v_inst_2967_);
lean_closure_set(v___f_2987_, 2, v_inst_2968_);
lean_closure_set(v___f_2987_, 3, v_inst_2969_);
lean_closure_set(v___f_2987_, 4, v_always_2965_);
lean_closure_set(v___f_2987_, 5, v_inst_2970_);
lean_closure_set(v___f_2987_, 6, v_cls_2971_);
lean_closure_set(v___f_2987_, 7, v___x_2985_);
lean_closure_set(v___f_2987_, 8, v_tag_2973_);
lean_closure_set(v___f_2987_, 9, v_opts_2974_);
lean_closure_set(v___f_2987_, 10, v___x_2986_);
lean_closure_set(v___f_2987_, 11, v_oldTraces_2976_);
lean_closure_set(v___f_2987_, 12, v_ref_2977_);
lean_closure_set(v___f_2987_, 13, v_msg_2983_);
lean_inc_n(v_toPure_2978_, 2);
v___f_2988_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2988_, 0, v_toPure_2978_);
v___f_2989_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2989_, 0, v_toPure_2978_);
lean_inc(v_toBind_2979_);
v___x_2990_ = lean_apply_4(v_toBind_2979_, lean_box(0), lean_box(0), v_k_2980_, v___f_2989_);
v___x_2991_ = lean_apply_3(v_tryCatch_2984_, lean_box(0), v___x_2990_, v___f_2988_);
v___x_2992_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2993_ = l_Lean_Option_get___redArg(v___x_2981_, v_opts_2974_, v___x_2992_);
lean_dec_ref(v_opts_2974_);
v___x_2994_ = lean_unbox(v___x_2993_);
lean_dec(v___x_2993_);
if (v___x_2994_ == 0)
{
lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___f_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
v___x_2995_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_2996_ = lean_apply_2(v_inst_2982_, lean_box(0), v___x_2995_);
lean_inc(v___x_2996_);
lean_inc_n(v_toBind_2979_, 2);
v___f_2997_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__5), 5, 4);
lean_closure_set(v___f_2997_, 0, v_toPure_2978_);
lean_closure_set(v___f_2997_, 1, v_toBind_2979_);
lean_closure_set(v___f_2997_, 2, v___x_2996_);
lean_closure_set(v___f_2997_, 3, v___x_2991_);
v___x_2998_ = lean_apply_4(v_toBind_2979_, lean_box(0), lean_box(0), v___x_2996_, v___f_2997_);
v___x_2999_ = lean_apply_4(v_toBind_2979_, lean_box(0), lean_box(0), v___x_2998_, v___f_2987_);
return v___x_2999_;
}
else
{
lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___f_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
v___x_3000_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_3001_ = lean_apply_2(v_inst_2982_, lean_box(0), v___x_3000_);
lean_inc(v___x_3001_);
lean_inc_n(v_toBind_2979_, 2);
v___f_3002_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__8), 5, 4);
lean_closure_set(v___f_3002_, 0, v_toPure_2978_);
lean_closure_set(v___f_3002_, 1, v_toBind_2979_);
lean_closure_set(v___f_3002_, 2, v___x_3001_);
lean_closure_set(v___f_3002_, 3, v___x_2991_);
v___x_3003_ = lean_apply_4(v_toBind_2979_, lean_box(0), lean_box(0), v___x_3001_, v___f_3002_);
v___x_3004_ = lean_apply_4(v_toBind_2979_, lean_box(0), lean_box(0), v___x_3003_, v___f_2987_);
return v___x_3004_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_always_3005_ = _args[0];
lean_object* v_inst_3006_ = _args[1];
lean_object* v_inst_3007_ = _args[2];
lean_object* v_inst_3008_ = _args[3];
lean_object* v_inst_3009_ = _args[4];
lean_object* v_inst_3010_ = _args[5];
lean_object* v_cls_3011_ = _args[6];
lean_object* v_collapsed_3012_ = _args[7];
lean_object* v_tag_3013_ = _args[8];
lean_object* v_opts_3014_ = _args[9];
lean_object* v_clsEnabled_3015_ = _args[10];
lean_object* v_oldTraces_3016_ = _args[11];
lean_object* v_ref_3017_ = _args[12];
lean_object* v_toPure_3018_ = _args[13];
lean_object* v_toBind_3019_ = _args[14];
lean_object* v_k_3020_ = _args[15];
lean_object* v___x_3021_ = _args[16];
lean_object* v_inst_3022_ = _args[17];
lean_object* v_msg_3023_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_3024_; uint8_t v_clsEnabled_boxed_3025_; lean_object* v_res_3026_; 
v_collapsed_boxed_3024_ = lean_unbox(v_collapsed_3012_);
v_clsEnabled_boxed_3025_ = lean_unbox(v_clsEnabled_3015_);
v_res_3026_ = l_Lean_withTraceNodeBefore___redArg___lam__10(v_always_3005_, v_inst_3006_, v_inst_3007_, v_inst_3008_, v_inst_3009_, v_inst_3010_, v_cls_3011_, v_collapsed_boxed_3024_, v_tag_3013_, v_opts_3014_, v_clsEnabled_boxed_3025_, v_oldTraces_3016_, v_ref_3017_, v_toPure_3018_, v_toBind_3019_, v_k_3020_, v___x_3021_, v_inst_3022_, v_msg_3023_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3(lean_object* v_always_3027_, lean_object* v_inst_3028_, lean_object* v_inst_3029_, lean_object* v_inst_3030_, lean_object* v_inst_3031_, lean_object* v_inst_3032_, lean_object* v_cls_3033_, uint8_t v_collapsed_3034_, lean_object* v_tag_3035_, lean_object* v_opts_3036_, uint8_t v_clsEnabled_3037_, lean_object* v_oldTraces_3038_, lean_object* v_toPure_3039_, lean_object* v_toBind_3040_, lean_object* v_k_3041_, lean_object* v___x_3042_, lean_object* v_inst_3043_, lean_object* v_msg_3044_, lean_object* v___f_3045_, lean_object* v_withRef_3046_, lean_object* v_getRef_3047_, lean_object* v_ref_3048_){
_start:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___f_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___f_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v___x_3049_ = lean_box(v_collapsed_3034_);
v___x_3050_ = lean_box(v_clsEnabled_3037_);
lean_inc_n(v_toBind_3040_, 3);
lean_inc(v_ref_3048_);
v___f_3051_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__10___boxed), 19, 18);
lean_closure_set(v___f_3051_, 0, v_always_3027_);
lean_closure_set(v___f_3051_, 1, v_inst_3028_);
lean_closure_set(v___f_3051_, 2, v_inst_3029_);
lean_closure_set(v___f_3051_, 3, v_inst_3030_);
lean_closure_set(v___f_3051_, 4, v_inst_3031_);
lean_closure_set(v___f_3051_, 5, v_inst_3032_);
lean_closure_set(v___f_3051_, 6, v_cls_3033_);
lean_closure_set(v___f_3051_, 7, v___x_3049_);
lean_closure_set(v___f_3051_, 8, v_tag_3035_);
lean_closure_set(v___f_3051_, 9, v_opts_3036_);
lean_closure_set(v___f_3051_, 10, v___x_3050_);
lean_closure_set(v___f_3051_, 11, v_oldTraces_3038_);
lean_closure_set(v___f_3051_, 12, v_ref_3048_);
lean_closure_set(v___f_3051_, 13, v_toPure_3039_);
lean_closure_set(v___f_3051_, 14, v_toBind_3040_);
lean_closure_set(v___f_3051_, 15, v_k_3041_);
lean_closure_set(v___f_3051_, 16, v___x_3042_);
lean_closure_set(v___f_3051_, 17, v_inst_3043_);
v___x_3052_ = lean_box(0);
v___x_3053_ = lean_apply_1(v_msg_3044_, v___x_3052_);
v___x_3054_ = lean_apply_4(v_toBind_3040_, lean_box(0), lean_box(0), v___x_3053_, v___f_3045_);
v___f_3055_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3055_, 0, v_ref_3048_);
lean_closure_set(v___f_3055_, 1, v_withRef_3046_);
lean_closure_set(v___f_3055_, 2, v___x_3054_);
v___x_3056_ = lean_apply_4(v_toBind_3040_, lean_box(0), lean_box(0), v_getRef_3047_, v___f_3055_);
v___x_3057_ = lean_apply_4(v_toBind_3040_, lean_box(0), lean_box(0), v___x_3056_, v___f_3051_);
return v___x_3057_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_always_3058_ = _args[0];
lean_object* v_inst_3059_ = _args[1];
lean_object* v_inst_3060_ = _args[2];
lean_object* v_inst_3061_ = _args[3];
lean_object* v_inst_3062_ = _args[4];
lean_object* v_inst_3063_ = _args[5];
lean_object* v_cls_3064_ = _args[6];
lean_object* v_collapsed_3065_ = _args[7];
lean_object* v_tag_3066_ = _args[8];
lean_object* v_opts_3067_ = _args[9];
lean_object* v_clsEnabled_3068_ = _args[10];
lean_object* v_oldTraces_3069_ = _args[11];
lean_object* v_toPure_3070_ = _args[12];
lean_object* v_toBind_3071_ = _args[13];
lean_object* v_k_3072_ = _args[14];
lean_object* v___x_3073_ = _args[15];
lean_object* v_inst_3074_ = _args[16];
lean_object* v_msg_3075_ = _args[17];
lean_object* v___f_3076_ = _args[18];
lean_object* v_withRef_3077_ = _args[19];
lean_object* v_getRef_3078_ = _args[20];
lean_object* v_ref_3079_ = _args[21];
_start:
{
uint8_t v_collapsed_boxed_3080_; uint8_t v_clsEnabled_boxed_3081_; lean_object* v_res_3082_; 
v_collapsed_boxed_3080_ = lean_unbox(v_collapsed_3065_);
v_clsEnabled_boxed_3081_ = lean_unbox(v_clsEnabled_3068_);
v_res_3082_ = l_Lean_withTraceNodeBefore___redArg___lam__3(v_always_3058_, v_inst_3059_, v_inst_3060_, v_inst_3061_, v_inst_3062_, v_inst_3063_, v_cls_3064_, v_collapsed_boxed_3080_, v_tag_3066_, v_opts_3067_, v_clsEnabled_boxed_3081_, v_oldTraces_3069_, v_toPure_3070_, v_toBind_3071_, v_k_3072_, v___x_3073_, v_inst_3074_, v_msg_3075_, v___f_3076_, v_withRef_3077_, v_getRef_3078_, v_ref_3079_);
return v_res_3082_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2(lean_object* v_inst_3083_, lean_object* v_always_3084_, lean_object* v_inst_3085_, lean_object* v_inst_3086_, lean_object* v_inst_3087_, lean_object* v_inst_3088_, lean_object* v_cls_3089_, uint8_t v_collapsed_3090_, lean_object* v_tag_3091_, lean_object* v_opts_3092_, uint8_t v_clsEnabled_3093_, lean_object* v_toPure_3094_, lean_object* v_toBind_3095_, lean_object* v_k_3096_, lean_object* v___x_3097_, lean_object* v_inst_3098_, lean_object* v_msg_3099_, lean_object* v___f_3100_, lean_object* v_oldTraces_3101_){
_start:
{
lean_object* v_getRef_3102_; lean_object* v_withRef_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___f_3106_; lean_object* v___x_3107_; 
v_getRef_3102_ = lean_ctor_get(v_inst_3083_, 0);
lean_inc_n(v_getRef_3102_, 2);
v_withRef_3103_ = lean_ctor_get(v_inst_3083_, 1);
lean_inc(v_withRef_3103_);
v___x_3104_ = lean_box(v_collapsed_3090_);
v___x_3105_ = lean_box(v_clsEnabled_3093_);
lean_inc(v_toBind_3095_);
v___f_3106_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__3___boxed), 22, 21);
lean_closure_set(v___f_3106_, 0, v_always_3084_);
lean_closure_set(v___f_3106_, 1, v_inst_3085_);
lean_closure_set(v___f_3106_, 2, v_inst_3086_);
lean_closure_set(v___f_3106_, 3, v_inst_3083_);
lean_closure_set(v___f_3106_, 4, v_inst_3087_);
lean_closure_set(v___f_3106_, 5, v_inst_3088_);
lean_closure_set(v___f_3106_, 6, v_cls_3089_);
lean_closure_set(v___f_3106_, 7, v___x_3104_);
lean_closure_set(v___f_3106_, 8, v_tag_3091_);
lean_closure_set(v___f_3106_, 9, v_opts_3092_);
lean_closure_set(v___f_3106_, 10, v___x_3105_);
lean_closure_set(v___f_3106_, 11, v_oldTraces_3101_);
lean_closure_set(v___f_3106_, 12, v_toPure_3094_);
lean_closure_set(v___f_3106_, 13, v_toBind_3095_);
lean_closure_set(v___f_3106_, 14, v_k_3096_);
lean_closure_set(v___f_3106_, 15, v___x_3097_);
lean_closure_set(v___f_3106_, 16, v_inst_3098_);
lean_closure_set(v___f_3106_, 17, v_msg_3099_);
lean_closure_set(v___f_3106_, 18, v___f_3100_);
lean_closure_set(v___f_3106_, 19, v_withRef_3103_);
lean_closure_set(v___f_3106_, 20, v_getRef_3102_);
v___x_3107_ = lean_apply_4(v_toBind_3095_, lean_box(0), lean_box(0), v_getRef_3102_, v___f_3106_);
return v___x_3107_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2___boxed(lean_object** _args){
lean_object* v_inst_3108_ = _args[0];
lean_object* v_always_3109_ = _args[1];
lean_object* v_inst_3110_ = _args[2];
lean_object* v_inst_3111_ = _args[3];
lean_object* v_inst_3112_ = _args[4];
lean_object* v_inst_3113_ = _args[5];
lean_object* v_cls_3114_ = _args[6];
lean_object* v_collapsed_3115_ = _args[7];
lean_object* v_tag_3116_ = _args[8];
lean_object* v_opts_3117_ = _args[9];
lean_object* v_clsEnabled_3118_ = _args[10];
lean_object* v_toPure_3119_ = _args[11];
lean_object* v_toBind_3120_ = _args[12];
lean_object* v_k_3121_ = _args[13];
lean_object* v___x_3122_ = _args[14];
lean_object* v_inst_3123_ = _args[15];
lean_object* v_msg_3124_ = _args[16];
lean_object* v___f_3125_ = _args[17];
lean_object* v_oldTraces_3126_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_3127_; uint8_t v_clsEnabled_boxed_3128_; lean_object* v_res_3129_; 
v_collapsed_boxed_3127_ = lean_unbox(v_collapsed_3115_);
v_clsEnabled_boxed_3128_ = lean_unbox(v_clsEnabled_3118_);
v_res_3129_ = l_Lean_withTraceNodeBefore___redArg___lam__2(v_inst_3108_, v_always_3109_, v_inst_3110_, v_inst_3111_, v_inst_3112_, v_inst_3113_, v_cls_3114_, v_collapsed_boxed_3127_, v_tag_3116_, v_opts_3117_, v_clsEnabled_boxed_3128_, v_toPure_3119_, v_toBind_3120_, v_k_3121_, v___x_3122_, v_inst_3123_, v_msg_3124_, v___f_3125_, v_oldTraces_3126_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4(lean_object* v_inst_3130_, lean_object* v_always_3131_, lean_object* v_inst_3132_, lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_inst_3135_, lean_object* v_cls_3136_, uint8_t v_collapsed_3137_, lean_object* v_tag_3138_, lean_object* v_opts_3139_, lean_object* v_toPure_3140_, lean_object* v_toBind_3141_, lean_object* v_k_3142_, lean_object* v___x_3143_, lean_object* v_inst_3144_, lean_object* v_msg_3145_, lean_object* v___f_3146_, uint8_t v_clsEnabled_3147_){
_start:
{
lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___f_3150_; 
v___x_3148_ = lean_box(v_collapsed_3137_);
v___x_3149_ = lean_box(v_clsEnabled_3147_);
lean_inc_ref(v___x_3143_);
lean_inc(v_k_3142_);
lean_inc(v_toBind_3141_);
lean_inc_ref(v_opts_3139_);
lean_inc_ref(v_inst_3133_);
lean_inc_ref(v_inst_3132_);
v___f_3150_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__2___boxed), 19, 18);
lean_closure_set(v___f_3150_, 0, v_inst_3130_);
lean_closure_set(v___f_3150_, 1, v_always_3131_);
lean_closure_set(v___f_3150_, 2, v_inst_3132_);
lean_closure_set(v___f_3150_, 3, v_inst_3133_);
lean_closure_set(v___f_3150_, 4, v_inst_3134_);
lean_closure_set(v___f_3150_, 5, v_inst_3135_);
lean_closure_set(v___f_3150_, 6, v_cls_3136_);
lean_closure_set(v___f_3150_, 7, v___x_3148_);
lean_closure_set(v___f_3150_, 8, v_tag_3138_);
lean_closure_set(v___f_3150_, 9, v_opts_3139_);
lean_closure_set(v___f_3150_, 10, v___x_3149_);
lean_closure_set(v___f_3150_, 11, v_toPure_3140_);
lean_closure_set(v___f_3150_, 12, v_toBind_3141_);
lean_closure_set(v___f_3150_, 13, v_k_3142_);
lean_closure_set(v___f_3150_, 14, v___x_3143_);
lean_closure_set(v___f_3150_, 15, v_inst_3144_);
lean_closure_set(v___f_3150_, 16, v_msg_3145_);
lean_closure_set(v___f_3150_, 17, v___f_3146_);
if (v_clsEnabled_3147_ == 0)
{
lean_object* v___x_3154_; lean_object* v___x_3155_; uint8_t v___x_3156_; 
v___x_3154_ = l_Lean_trace_profiler;
v___x_3155_ = l_Lean_Option_get___redArg(v___x_3143_, v_opts_3139_, v___x_3154_);
lean_dec_ref(v_opts_3139_);
v___x_3156_ = lean_unbox(v___x_3155_);
lean_dec(v___x_3155_);
if (v___x_3156_ == 0)
{
lean_dec_ref(v___f_3150_);
lean_dec(v_toBind_3141_);
lean_dec_ref(v_inst_3133_);
lean_dec_ref(v_inst_3132_);
return v_k_3142_;
}
else
{
lean_dec(v_k_3142_);
goto v___jp_3151_;
}
}
else
{
lean_dec_ref(v___x_3143_);
lean_dec(v_k_3142_);
lean_dec_ref(v_opts_3139_);
goto v___jp_3151_;
}
v___jp_3151_:
{
lean_object* v___x_3152_; lean_object* v___x_3153_; 
v___x_3152_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_3132_, v_inst_3133_);
v___x_3153_ = lean_apply_4(v_toBind_3141_, lean_box(0), lean_box(0), v___x_3152_, v___f_3150_);
return v___x_3153_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_inst_3157_ = _args[0];
lean_object* v_always_3158_ = _args[1];
lean_object* v_inst_3159_ = _args[2];
lean_object* v_inst_3160_ = _args[3];
lean_object* v_inst_3161_ = _args[4];
lean_object* v_inst_3162_ = _args[5];
lean_object* v_cls_3163_ = _args[6];
lean_object* v_collapsed_3164_ = _args[7];
lean_object* v_tag_3165_ = _args[8];
lean_object* v_opts_3166_ = _args[9];
lean_object* v_toPure_3167_ = _args[10];
lean_object* v_toBind_3168_ = _args[11];
lean_object* v_k_3169_ = _args[12];
lean_object* v___x_3170_ = _args[13];
lean_object* v_inst_3171_ = _args[14];
lean_object* v_msg_3172_ = _args[15];
lean_object* v___f_3173_ = _args[16];
lean_object* v_clsEnabled_3174_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_3175_; uint8_t v_clsEnabled_boxed_3176_; lean_object* v_res_3177_; 
v_collapsed_boxed_3175_ = lean_unbox(v_collapsed_3164_);
v_clsEnabled_boxed_3176_ = lean_unbox(v_clsEnabled_3174_);
v_res_3177_ = l_Lean_withTraceNodeBefore___redArg___lam__4(v_inst_3157_, v_always_3158_, v_inst_3159_, v_inst_3160_, v_inst_3161_, v_inst_3162_, v_cls_3163_, v_collapsed_boxed_3175_, v_tag_3165_, v_opts_3166_, v_toPure_3167_, v_toBind_3168_, v_k_3169_, v___x_3170_, v_inst_3171_, v_msg_3172_, v___f_3173_, v_clsEnabled_boxed_3176_);
return v_res_3177_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7(lean_object* v_k_3178_, lean_object* v_inst_3179_, lean_object* v_toApplicative_3180_, lean_object* v_inst_3181_, lean_object* v_always_3182_, lean_object* v_inst_3183_, lean_object* v_inst_3184_, lean_object* v_inst_3185_, lean_object* v_cls_3186_, uint8_t v_collapsed_3187_, lean_object* v_tag_3188_, lean_object* v_toBind_3189_, lean_object* v___x_3190_, lean_object* v_inst_3191_, lean_object* v_msg_3192_, lean_object* v___f_3193_, lean_object* v_getOptionsUnrestricted_3194_, lean_object* v_opts_3195_){
_start:
{
uint8_t v_hasTrace_3196_; 
v_hasTrace_3196_ = lean_ctor_get_uint8(v_opts_3195_, sizeof(void*)*1);
if (v_hasTrace_3196_ == 0)
{
lean_dec_ref(v_opts_3195_);
lean_dec(v_getOptionsUnrestricted_3194_);
lean_dec(v___f_3193_);
lean_dec(v_msg_3192_);
lean_dec(v_inst_3191_);
lean_dec_ref(v___x_3190_);
lean_dec(v_toBind_3189_);
lean_dec_ref(v_tag_3188_);
lean_dec(v_cls_3186_);
lean_dec_ref(v_inst_3185_);
lean_dec(v_inst_3184_);
lean_dec_ref(v_inst_3183_);
lean_dec_ref(v_always_3182_);
lean_dec_ref(v_inst_3181_);
lean_dec_ref(v_toApplicative_3180_);
lean_dec_ref(v_inst_3179_);
return v_k_3178_;
}
else
{
lean_object* v_getInheritedTraceOptions_3197_; lean_object* v_toPure_3198_; lean_object* v___x_3199_; lean_object* v___f_3200_; lean_object* v___f_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; 
v_getInheritedTraceOptions_3197_ = lean_ctor_get(v_inst_3179_, 2);
lean_inc(v_getInheritedTraceOptions_3197_);
v_toPure_3198_ = lean_ctor_get(v_toApplicative_3180_, 1);
lean_inc_n(v_toPure_3198_, 2);
lean_dec_ref(v_toApplicative_3180_);
v___x_3199_ = lean_box(v_collapsed_3187_);
lean_inc_n(v_toBind_3189_, 3);
lean_inc(v_cls_3186_);
v___f_3200_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__4___boxed), 18, 17);
lean_closure_set(v___f_3200_, 0, v_inst_3181_);
lean_closure_set(v___f_3200_, 1, v_always_3182_);
lean_closure_set(v___f_3200_, 2, v_inst_3183_);
lean_closure_set(v___f_3200_, 3, v_inst_3179_);
lean_closure_set(v___f_3200_, 4, v_inst_3184_);
lean_closure_set(v___f_3200_, 5, v_inst_3185_);
lean_closure_set(v___f_3200_, 6, v_cls_3186_);
lean_closure_set(v___f_3200_, 7, v___x_3199_);
lean_closure_set(v___f_3200_, 8, v_tag_3188_);
lean_closure_set(v___f_3200_, 9, v_opts_3195_);
lean_closure_set(v___f_3200_, 10, v_toPure_3198_);
lean_closure_set(v___f_3200_, 11, v_toBind_3189_);
lean_closure_set(v___f_3200_, 12, v_k_3178_);
lean_closure_set(v___f_3200_, 13, v___x_3190_);
lean_closure_set(v___f_3200_, 14, v_inst_3191_);
lean_closure_set(v___f_3200_, 15, v_msg_3192_);
lean_closure_set(v___f_3200_, 16, v___f_3193_);
v___f_3201_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_3201_, 0, v_toPure_3198_);
lean_closure_set(v___f_3201_, 1, v_cls_3186_);
lean_closure_set(v___f_3201_, 2, v_toBind_3189_);
lean_closure_set(v___f_3201_, 3, v_getOptionsUnrestricted_3194_);
v___x_3202_ = lean_apply_4(v_toBind_3189_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3197_, v___f_3201_);
v___x_3203_ = lean_apply_4(v_toBind_3189_, lean_box(0), lean_box(0), v___x_3202_, v___f_3200_);
return v___x_3203_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7___boxed(lean_object** _args){
lean_object* v_k_3204_ = _args[0];
lean_object* v_inst_3205_ = _args[1];
lean_object* v_toApplicative_3206_ = _args[2];
lean_object* v_inst_3207_ = _args[3];
lean_object* v_always_3208_ = _args[4];
lean_object* v_inst_3209_ = _args[5];
lean_object* v_inst_3210_ = _args[6];
lean_object* v_inst_3211_ = _args[7];
lean_object* v_cls_3212_ = _args[8];
lean_object* v_collapsed_3213_ = _args[9];
lean_object* v_tag_3214_ = _args[10];
lean_object* v_toBind_3215_ = _args[11];
lean_object* v___x_3216_ = _args[12];
lean_object* v_inst_3217_ = _args[13];
lean_object* v_msg_3218_ = _args[14];
lean_object* v___f_3219_ = _args[15];
lean_object* v_getOptionsUnrestricted_3220_ = _args[16];
lean_object* v_opts_3221_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_3222_; lean_object* v_res_3223_; 
v_collapsed_boxed_3222_ = lean_unbox(v_collapsed_3213_);
v_res_3223_ = l_Lean_withTraceNodeBefore___redArg___lam__7(v_k_3204_, v_inst_3205_, v_toApplicative_3206_, v_inst_3207_, v_always_3208_, v_inst_3209_, v_inst_3210_, v_inst_3211_, v_cls_3212_, v_collapsed_boxed_3222_, v_tag_3214_, v_toBind_3215_, v___x_3216_, v_inst_3217_, v_msg_3218_, v___f_3219_, v_getOptionsUnrestricted_3220_, v_opts_3221_);
return v_res_3223_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg(lean_object* v_inst_3224_, lean_object* v_inst_3225_, lean_object* v_inst_3226_, lean_object* v_inst_3227_, lean_object* v_inst_3228_, lean_object* v_always_3229_, lean_object* v_inst_3230_, lean_object* v_inst_3231_, lean_object* v_cls_3232_, lean_object* v_msg_3233_, lean_object* v_k_3234_, uint8_t v_collapsed_3235_, lean_object* v_tag_3236_){
_start:
{
lean_object* v___x_3237_; lean_object* v_toApplicative_3238_; lean_object* v_toBind_3239_; lean_object* v_getOptionsUnrestricted_3240_; lean_object* v___f_3241_; lean_object* v___x_3242_; lean_object* v___f_3243_; lean_object* v___x_3244_; 
v___x_3237_ = l_Lean_KVMap_instValueBool;
v_toApplicative_3238_ = lean_ctor_get(v_inst_3224_, 0);
lean_inc_ref(v_toApplicative_3238_);
v_toBind_3239_ = lean_ctor_get(v_inst_3224_, 1);
lean_inc_n(v_toBind_3239_, 2);
v_getOptionsUnrestricted_3240_ = lean_ctor_get(v_inst_3228_, 1);
lean_inc_n(v_getOptionsUnrestricted_3240_, 2);
lean_dec_ref(v_inst_3228_);
lean_inc(v_inst_3227_);
v___f_3241_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3241_, 0, v_inst_3227_);
v___x_3242_ = lean_box(v_collapsed_3235_);
v___f_3243_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_3243_, 0, v_k_3234_);
lean_closure_set(v___f_3243_, 1, v_inst_3225_);
lean_closure_set(v___f_3243_, 2, v_toApplicative_3238_);
lean_closure_set(v___f_3243_, 3, v_inst_3226_);
lean_closure_set(v___f_3243_, 4, v_always_3229_);
lean_closure_set(v___f_3243_, 5, v_inst_3224_);
lean_closure_set(v___f_3243_, 6, v_inst_3227_);
lean_closure_set(v___f_3243_, 7, v_inst_3231_);
lean_closure_set(v___f_3243_, 8, v_cls_3232_);
lean_closure_set(v___f_3243_, 9, v___x_3242_);
lean_closure_set(v___f_3243_, 10, v_tag_3236_);
lean_closure_set(v___f_3243_, 11, v_toBind_3239_);
lean_closure_set(v___f_3243_, 12, v___x_3237_);
lean_closure_set(v___f_3243_, 13, v_inst_3230_);
lean_closure_set(v___f_3243_, 14, v_msg_3233_);
lean_closure_set(v___f_3243_, 15, v___f_3241_);
lean_closure_set(v___f_3243_, 16, v_getOptionsUnrestricted_3240_);
v___x_3244_ = lean_apply_4(v_toBind_3239_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3240_, v___f_3243_);
return v___x_3244_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___boxed(lean_object* v_inst_3245_, lean_object* v_inst_3246_, lean_object* v_inst_3247_, lean_object* v_inst_3248_, lean_object* v_inst_3249_, lean_object* v_always_3250_, lean_object* v_inst_3251_, lean_object* v_inst_3252_, lean_object* v_cls_3253_, lean_object* v_msg_3254_, lean_object* v_k_3255_, lean_object* v_collapsed_3256_, lean_object* v_tag_3257_){
_start:
{
uint8_t v_collapsed_boxed_3258_; lean_object* v_res_3259_; 
v_collapsed_boxed_3258_ = lean_unbox(v_collapsed_3256_);
v_res_3259_ = l_Lean_withTraceNodeBefore___redArg(v_inst_3245_, v_inst_3246_, v_inst_3247_, v_inst_3248_, v_inst_3249_, v_always_3250_, v_inst_3251_, v_inst_3252_, v_cls_3253_, v_msg_3254_, v_k_3255_, v_collapsed_boxed_3258_, v_tag_3257_);
return v_res_3259_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore(lean_object* v_00_u03b1_3260_, lean_object* v_m_3261_, lean_object* v_inst_3262_, lean_object* v_inst_3263_, lean_object* v_00_u03b5_3264_, lean_object* v_inst_3265_, lean_object* v_inst_3266_, lean_object* v_inst_3267_, lean_object* v_always_3268_, lean_object* v_inst_3269_, lean_object* v_inst_3270_, lean_object* v_cls_3271_, lean_object* v_msg_3272_, lean_object* v_k_3273_, uint8_t v_collapsed_3274_, lean_object* v_tag_3275_){
_start:
{
lean_object* v___x_3276_; lean_object* v_toApplicative_3277_; lean_object* v_toBind_3278_; lean_object* v_getOptionsUnrestricted_3279_; lean_object* v___f_3280_; lean_object* v___x_3281_; lean_object* v___f_3282_; lean_object* v___x_3283_; 
v___x_3276_ = l_Lean_KVMap_instValueBool;
v_toApplicative_3277_ = lean_ctor_get(v_inst_3262_, 0);
lean_inc_ref(v_toApplicative_3277_);
v_toBind_3278_ = lean_ctor_get(v_inst_3262_, 1);
lean_inc_n(v_toBind_3278_, 2);
v_getOptionsUnrestricted_3279_ = lean_ctor_get(v_inst_3267_, 1);
lean_inc_n(v_getOptionsUnrestricted_3279_, 2);
lean_dec_ref(v_inst_3267_);
lean_inc(v_inst_3266_);
v___f_3280_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3280_, 0, v_inst_3266_);
v___x_3281_ = lean_box(v_collapsed_3274_);
v___f_3282_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_3282_, 0, v_k_3273_);
lean_closure_set(v___f_3282_, 1, v_inst_3263_);
lean_closure_set(v___f_3282_, 2, v_toApplicative_3277_);
lean_closure_set(v___f_3282_, 3, v_inst_3265_);
lean_closure_set(v___f_3282_, 4, v_always_3268_);
lean_closure_set(v___f_3282_, 5, v_inst_3262_);
lean_closure_set(v___f_3282_, 6, v_inst_3266_);
lean_closure_set(v___f_3282_, 7, v_inst_3270_);
lean_closure_set(v___f_3282_, 8, v_cls_3271_);
lean_closure_set(v___f_3282_, 9, v___x_3281_);
lean_closure_set(v___f_3282_, 10, v_tag_3275_);
lean_closure_set(v___f_3282_, 11, v_toBind_3278_);
lean_closure_set(v___f_3282_, 12, v___x_3276_);
lean_closure_set(v___f_3282_, 13, v_inst_3269_);
lean_closure_set(v___f_3282_, 14, v_msg_3272_);
lean_closure_set(v___f_3282_, 15, v___f_3280_);
lean_closure_set(v___f_3282_, 16, v_getOptionsUnrestricted_3279_);
v___x_3283_ = lean_apply_4(v_toBind_3278_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3279_, v___f_3282_);
return v___x_3283_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___boxed(lean_object* v_00_u03b1_3284_, lean_object* v_m_3285_, lean_object* v_inst_3286_, lean_object* v_inst_3287_, lean_object* v_00_u03b5_3288_, lean_object* v_inst_3289_, lean_object* v_inst_3290_, lean_object* v_inst_3291_, lean_object* v_always_3292_, lean_object* v_inst_3293_, lean_object* v_inst_3294_, lean_object* v_cls_3295_, lean_object* v_msg_3296_, lean_object* v_k_3297_, lean_object* v_collapsed_3298_, lean_object* v_tag_3299_){
_start:
{
uint8_t v_collapsed_boxed_3300_; lean_object* v_res_3301_; 
v_collapsed_boxed_3300_ = lean_unbox(v_collapsed_3298_);
v_res_3301_ = l_Lean_withTraceNodeBefore(v_00_u03b1_3284_, v_m_3285_, v_inst_3286_, v_inst_3287_, v_00_u03b5_3288_, v_inst_3289_, v_inst_3290_, v_inst_3291_, v_always_3292_, v_inst_3293_, v_inst_3294_, v_cls_3295_, v_msg_3296_, v_k_3297_, v_collapsed_boxed_3300_, v_tag_3299_);
return v_res_3301_;
}
}
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___redArg___lam__0(lean_object* v_x_3302_, lean_object* v_x_3303_){
_start:
{
lean_object* v_fst_3304_; lean_object* v_fst_3305_; lean_object* v_fst_3306_; lean_object* v_fst_3307_; uint8_t v___x_3308_; 
v_fst_3304_ = lean_ctor_get(v_x_3302_, 0);
v_fst_3305_ = lean_ctor_get(v_x_3303_, 0);
v_fst_3306_ = lean_ctor_get(v_fst_3304_, 0);
v_fst_3307_ = lean_ctor_get(v_fst_3305_, 0);
v___x_3308_ = lean_nat_dec_lt(v_fst_3306_, v_fst_3307_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__0___boxed(lean_object* v_x_3309_, lean_object* v_x_3310_){
_start:
{
uint8_t v_res_3311_; lean_object* v_r_3312_; 
v_res_3311_ = l_Lean_addTraceAsMessages___redArg___lam__0(v_x_3309_, v_x_3310_);
lean_dec_ref(v_x_3310_);
lean_dec_ref(v_x_3309_);
v_r_3312_ = lean_box(v_res_3311_);
return v_r_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__1(lean_object* v_x1_3313_, lean_object* v_x2_3314_, lean_object* v_x3_3315_){
_start:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3316_, 0, v_x2_3314_);
lean_ctor_set(v___x_3316_, 1, v_x3_3315_);
v___x_3317_ = lean_array_push(v_x1_3313_, v___x_3316_);
return v___x_3317_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4(lean_object* v_____do__lift_3318_, lean_object* v___x_3319_, lean_object* v_fst_3320_, lean_object* v_snd_3321_, lean_object* v_logMessage_3322_, lean_object* v_toBind_3323_, lean_object* v___f_3324_, lean_object* v_____do__lift_3325_){
_start:
{
uint8_t v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; 
v___x_3326_ = 0;
v___x_3327_ = l_Lean_Elab_mkMessageCore(v_____do__lift_3318_, v_____do__lift_3325_, v___x_3319_, v___x_3326_, v_fst_3320_, v_snd_3321_);
v___x_3328_ = lean_apply_1(v_logMessage_3322_, v___x_3327_);
v___x_3329_ = lean_apply_4(v_toBind_3323_, lean_box(0), lean_box(0), v___x_3328_, v___f_3324_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4___boxed(lean_object* v_____do__lift_3330_, lean_object* v___x_3331_, lean_object* v_fst_3332_, lean_object* v_snd_3333_, lean_object* v_logMessage_3334_, lean_object* v_toBind_3335_, lean_object* v___f_3336_, lean_object* v_____do__lift_3337_){
_start:
{
lean_object* v_res_3338_; 
v_res_3338_ = l_Lean_addTraceAsMessages___redArg___lam__4(v_____do__lift_3330_, v___x_3331_, v_fst_3332_, v_snd_3333_, v_logMessage_3334_, v_toBind_3335_, v___f_3336_, v_____do__lift_3337_);
lean_dec(v_snd_3333_);
lean_dec(v_fst_3332_);
return v_res_3338_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__2(lean_object* v___x_3339_, lean_object* v_fst_3340_, lean_object* v_snd_3341_, lean_object* v_logMessage_3342_, lean_object* v_toBind_3343_, lean_object* v___f_3344_, lean_object* v_toMonadFileMap_3345_, lean_object* v_____do__lift_3346_){
_start:
{
lean_object* v___f_3347_; lean_object* v___x_3348_; 
lean_inc(v_toBind_3343_);
v___f_3347_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__4___boxed), 8, 7);
lean_closure_set(v___f_3347_, 0, v_____do__lift_3346_);
lean_closure_set(v___f_3347_, 1, v___x_3339_);
lean_closure_set(v___f_3347_, 2, v_fst_3340_);
lean_closure_set(v___f_3347_, 3, v_snd_3341_);
lean_closure_set(v___f_3347_, 4, v_logMessage_3342_);
lean_closure_set(v___f_3347_, 5, v_toBind_3343_);
lean_closure_set(v___f_3347_, 6, v___f_3344_);
v___x_3348_ = lean_apply_4(v_toBind_3343_, lean_box(0), lean_box(0), v_toMonadFileMap_3345_, v___f_3347_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3(uint8_t v___x_3349_, lean_object* v_logMessage_3350_, lean_object* v_toBind_3351_, lean_object* v___f_3352_, lean_object* v_toMonadFileMap_3353_, lean_object* v_getFileName_3354_, lean_object* v_a_3355_, lean_object* v_x_3356_, lean_object* v___y_3357_){
_start:
{
lean_object* v_fst_3358_; lean_object* v_snd_3359_; lean_object* v_fst_3360_; lean_object* v_snd_3361_; lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3378_; 
v_fst_3358_ = lean_ctor_get(v_a_3355_, 0);
lean_inc(v_fst_3358_);
v_snd_3359_ = lean_ctor_get(v_a_3355_, 1);
lean_inc(v_snd_3359_);
lean_dec_ref(v_a_3355_);
v_fst_3360_ = lean_ctor_get(v_fst_3358_, 0);
v_snd_3361_ = lean_ctor_get(v_fst_3358_, 1);
v_isSharedCheck_3378_ = !lean_is_exclusive(v_fst_3358_);
if (v_isSharedCheck_3378_ == 0)
{
v___x_3363_ = v_fst_3358_;
v_isShared_3364_ = v_isSharedCheck_3378_;
goto v_resetjp_3362_;
}
else
{
lean_inc(v_snd_3361_);
lean_inc(v_fst_3360_);
lean_dec(v_fst_3358_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3378_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; double v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3374_; 
v___x_3365_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v___x_3366_ = lean_box(0);
v___x_3367_ = lean_box(0);
v___x_3368_ = lean_float_of_bits(0ULL);
v___x_3369_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__0));
v___x_3370_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3370_, 0, v___x_3366_);
lean_ctor_set(v___x_3370_, 1, v___x_3367_);
lean_ctor_set(v___x_3370_, 2, v___x_3369_);
lean_ctor_set_float(v___x_3370_, sizeof(void*)*3, v___x_3368_);
lean_ctor_set_float(v___x_3370_, sizeof(void*)*3 + 8, v___x_3368_);
lean_ctor_set_uint8(v___x_3370_, sizeof(void*)*3 + 16, v___x_3349_);
v___x_3371_ = l_Lean_MessageData_nil;
v___x_3372_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3372_, 0, v___x_3370_);
lean_ctor_set(v___x_3372_, 1, v___x_3371_);
lean_ctor_set(v___x_3372_, 2, v_snd_3359_);
if (v_isShared_3364_ == 0)
{
lean_ctor_set_tag(v___x_3363_, 9);
lean_ctor_set(v___x_3363_, 1, v___x_3372_);
lean_ctor_set(v___x_3363_, 0, v___x_3365_);
v___x_3374_ = v___x_3363_;
goto v_reusejp_3373_;
}
else
{
lean_object* v_reuseFailAlloc_3377_; 
v_reuseFailAlloc_3377_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3377_, 0, v___x_3365_);
lean_ctor_set(v_reuseFailAlloc_3377_, 1, v___x_3372_);
v___x_3374_ = v_reuseFailAlloc_3377_;
goto v_reusejp_3373_;
}
v_reusejp_3373_:
{
lean_object* v___f_3375_; lean_object* v___x_3376_; 
lean_inc(v_toBind_3351_);
v___f_3375_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__2), 8, 7);
lean_closure_set(v___f_3375_, 0, v___x_3374_);
lean_closure_set(v___f_3375_, 1, v_fst_3360_);
lean_closure_set(v___f_3375_, 2, v_snd_3361_);
lean_closure_set(v___f_3375_, 3, v_logMessage_3350_);
lean_closure_set(v___f_3375_, 4, v_toBind_3351_);
lean_closure_set(v___f_3375_, 5, v___f_3352_);
lean_closure_set(v___f_3375_, 6, v_toMonadFileMap_3353_);
v___x_3376_ = lean_apply_4(v_toBind_3351_, lean_box(0), lean_box(0), v_getFileName_3354_, v___f_3375_);
return v___x_3376_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3___boxed(lean_object* v___x_3379_, lean_object* v_logMessage_3380_, lean_object* v_toBind_3381_, lean_object* v___f_3382_, lean_object* v_toMonadFileMap_3383_, lean_object* v_getFileName_3384_, lean_object* v_a_3385_, lean_object* v_x_3386_, lean_object* v___y_3387_){
_start:
{
uint8_t v___x_919__boxed_3388_; lean_object* v_res_3389_; 
v___x_919__boxed_3388_ = lean_unbox(v___x_3379_);
v_res_3389_ = l_Lean_addTraceAsMessages___redArg___lam__3(v___x_919__boxed_3388_, v_logMessage_3380_, v_toBind_3381_, v___f_3382_, v_toMonadFileMap_3383_, v_getFileName_3384_, v_a_3385_, v_x_3386_, v___y_3387_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__5(lean_object* v___x_3390_, lean_object* v___f_3391_, lean_object* v_acc_3392_, lean_object* v_l_3393_){
_start:
{
lean_object* v___x_3394_; 
v___x_3394_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_3390_, v___f_3391_, v_acc_3392_, v_l_3393_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6(lean_object* v_toPure_3395_, uint8_t v___x_3396_, lean_object* v_logMessage_3397_, lean_object* v_toBind_3398_, lean_object* v_toMonadFileMap_3399_, lean_object* v_getFileName_3400_, lean_object* v_inst_3401_, lean_object* v___f_3402_, lean_object* v___f_3403_, lean_object* v___f_3404_, lean_object* v_____s_3405_){
_start:
{
lean_object* v___y_3407_; lean_object* v___y_3417_; lean_object* v___y_3418_; lean_object* v___y_3419_; lean_object* v___y_3420_; lean_object* v___y_3429_; lean_object* v___y_3430_; lean_object* v___y_3431_; lean_object* v___y_3432_; lean_object* v___y_3435_; lean_object* v_size_3442_; lean_object* v_buckets_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; uint8_t v___x_3448_; 
v_size_3442_ = lean_ctor_get(v_____s_3405_, 0);
lean_inc(v_size_3442_);
v_buckets_3443_ = lean_ctor_get(v_____s_3405_, 1);
lean_inc_ref(v_buckets_3443_);
lean_dec_ref(v_____s_3405_);
v___x_3444_ = lean_mk_empty_array_with_capacity(v_size_3442_);
lean_dec(v_size_3442_);
v___x_3445_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9));
v___x_3446_ = lean_unsigned_to_nat(0u);
v___x_3447_ = lean_array_get_size(v_buckets_3443_);
v___x_3448_ = lean_nat_dec_lt(v___x_3446_, v___x_3447_);
if (v___x_3448_ == 0)
{
lean_dec_ref(v_buckets_3443_);
lean_dec_ref(v___f_3404_);
v___y_3435_ = v___x_3444_;
goto v___jp_3434_;
}
else
{
lean_object* v___f_3449_; size_t v___x_3450_; size_t v___x_3451_; lean_object* v___x_3452_; 
v___f_3449_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__5), 4, 2);
lean_closure_set(v___f_3449_, 0, v___x_3445_);
lean_closure_set(v___f_3449_, 1, v___f_3404_);
v___x_3450_ = ((size_t)0ULL);
v___x_3451_ = lean_usize_of_nat(v___x_3447_);
v___x_3452_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3445_, v___f_3449_, v_buckets_3443_, v___x_3450_, v___x_3451_, v___x_3444_);
v___y_3435_ = v___x_3452_;
goto v___jp_3434_;
}
v___jp_3406_:
{
lean_object* v___x_3408_; lean_object* v___f_3409_; lean_object* v___x_3410_; lean_object* v___f_3411_; size_t v_sz_3412_; size_t v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
v___x_3408_ = lean_box(0);
v___f_3409_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3409_, 0, v___x_3408_);
lean_closure_set(v___f_3409_, 1, v_toPure_3395_);
v___x_3410_ = lean_box(v___x_3396_);
lean_inc(v_toBind_3398_);
v___f_3411_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__3___boxed), 9, 6);
lean_closure_set(v___f_3411_, 0, v___x_3410_);
lean_closure_set(v___f_3411_, 1, v_logMessage_3397_);
lean_closure_set(v___f_3411_, 2, v_toBind_3398_);
lean_closure_set(v___f_3411_, 3, v___f_3409_);
lean_closure_set(v___f_3411_, 4, v_toMonadFileMap_3399_);
lean_closure_set(v___f_3411_, 5, v_getFileName_3400_);
v_sz_3412_ = lean_array_size(v___y_3407_);
v___x_3413_ = ((size_t)0ULL);
v___x_3414_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3401_, v___y_3407_, v___f_3411_, v_sz_3412_, v___x_3413_, v___x_3408_);
v___x_3415_ = lean_apply_4(v_toBind_3398_, lean_box(0), lean_box(0), v___x_3414_, v___f_3402_);
return v___x_3415_;
}
v___jp_3416_:
{
size_t v___x_3421_; lean_object* v___x_3422_; uint8_t v___x_3423_; 
v___x_3421_ = lean_usize_of_nat(v___y_3419_);
v___x_3422_ = lean_usize_to_nat(v___x_3421_);
v___x_3423_ = lean_nat_dec_eq(v___x_3422_, v___y_3419_);
lean_dec(v___x_3422_);
if (v___x_3423_ == 0)
{
lean_object* v___x_3424_; 
v___x_3424_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3403_, v___y_3419_, v___y_3418_, v___y_3417_, v___y_3420_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3420_);
lean_dec(v___y_3419_);
v___y_3407_ = v___x_3424_;
goto v___jp_3406_;
}
else
{
size_t v_lo_3425_; size_t v_hi_3426_; lean_object* v___x_3427_; 
v_lo_3425_ = lean_usize_of_nat(v___y_3417_);
lean_dec(v___y_3417_);
v_hi_3426_ = lean_usize_of_nat(v___y_3420_);
lean_dec(v___y_3420_);
v___x_3427_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_3403_, v___y_3419_, v___y_3418_, v_lo_3425_, v_hi_3426_, v_lo_3425_, v_lo_3425_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3419_);
v___y_3407_ = v___x_3427_;
goto v___jp_3406_;
}
}
v___jp_3428_:
{
uint8_t v___x_3433_; 
v___x_3433_ = lean_nat_dec_le(v___y_3432_, v___y_3429_);
if (v___x_3433_ == 0)
{
lean_dec(v___y_3429_);
lean_inc(v___y_3432_);
v___y_3417_ = v___y_3432_;
v___y_3418_ = v___y_3430_;
v___y_3419_ = v___y_3431_;
v___y_3420_ = v___y_3432_;
goto v___jp_3416_;
}
else
{
v___y_3417_ = v___y_3432_;
v___y_3418_ = v___y_3430_;
v___y_3419_ = v___y_3431_;
v___y_3420_ = v___y_3429_;
goto v___jp_3416_;
}
}
v___jp_3434_:
{
lean_object* v___x_3436_; lean_object* v___x_3437_; uint8_t v___x_3438_; 
v___x_3436_ = lean_array_get_size(v___y_3435_);
v___x_3437_ = lean_unsigned_to_nat(0u);
v___x_3438_ = lean_nat_dec_eq(v___x_3436_, v___x_3437_);
if (v___x_3438_ == 0)
{
lean_object* v___x_3439_; lean_object* v___x_3440_; uint8_t v___x_3441_; 
v___x_3439_ = lean_unsigned_to_nat(1u);
v___x_3440_ = lean_nat_sub(v___x_3436_, v___x_3439_);
v___x_3441_ = lean_nat_dec_le(v___x_3437_, v___x_3440_);
if (v___x_3441_ == 0)
{
lean_inc(v___x_3440_);
v___y_3429_ = v___x_3440_;
v___y_3430_ = v___y_3435_;
v___y_3431_ = v___x_3436_;
v___y_3432_ = v___x_3440_;
goto v___jp_3428_;
}
else
{
v___y_3429_ = v___x_3440_;
v___y_3430_ = v___y_3435_;
v___y_3431_ = v___x_3436_;
v___y_3432_ = v___x_3437_;
goto v___jp_3428_;
}
}
else
{
lean_dec_ref(v___f_3403_);
v___y_3407_ = v___y_3435_;
goto v___jp_3406_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6___boxed(lean_object* v_toPure_3453_, lean_object* v___x_3454_, lean_object* v_logMessage_3455_, lean_object* v_toBind_3456_, lean_object* v_toMonadFileMap_3457_, lean_object* v_getFileName_3458_, lean_object* v_inst_3459_, lean_object* v___f_3460_, lean_object* v___f_3461_, lean_object* v___f_3462_, lean_object* v_____s_3463_){
_start:
{
uint8_t v___x_999__boxed_3464_; lean_object* v_res_3465_; 
v___x_999__boxed_3464_ = lean_unbox(v___x_3454_);
v_res_3465_ = l_Lean_addTraceAsMessages___redArg___lam__6(v_toPure_3453_, v___x_999__boxed_3464_, v_logMessage_3455_, v_toBind_3456_, v_toMonadFileMap_3457_, v_getFileName_3458_, v_inst_3459_, v___f_3460_, v___f_3461_, v___f_3462_, v_____s_3463_);
return v_res_3465_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7(lean_object* v_traceElem_3466_, lean_object* v___f_3467_, lean_object* v___f_3468_, lean_object* v_____s_3469_, lean_object* v_toPure_3470_, uint8_t v___x_3471_, lean_object* v_____do__lift_3472_){
_start:
{
lean_object* v_ref_3473_; lean_object* v_msg_3474_; lean_object* v___x_3476_; uint8_t v_isShared_3477_; uint8_t v_isSharedCheck_3498_; 
v_ref_3473_ = lean_ctor_get(v_traceElem_3466_, 0);
v_msg_3474_ = lean_ctor_get(v_traceElem_3466_, 1);
v_isSharedCheck_3498_ = !lean_is_exclusive(v_traceElem_3466_);
if (v_isSharedCheck_3498_ == 0)
{
v___x_3476_ = v_traceElem_3466_;
v_isShared_3477_ = v_isSharedCheck_3498_;
goto v_resetjp_3475_;
}
else
{
lean_inc(v_msg_3474_);
lean_inc(v_ref_3473_);
lean_dec(v_traceElem_3466_);
v___x_3476_ = lean_box(0);
v_isShared_3477_ = v_isSharedCheck_3498_;
goto v_resetjp_3475_;
}
v_resetjp_3475_:
{
lean_object* v___y_3479_; lean_object* v___y_3480_; lean_object* v_ref_3490_; lean_object* v___y_3492_; lean_object* v___x_3495_; 
v_ref_3490_ = l_Lean_replaceRef(v_ref_3473_, v_____do__lift_3472_);
lean_dec(v_ref_3473_);
v___x_3495_ = l_Lean_Syntax_getPos_x3f(v_ref_3490_, v___x_3471_);
if (!lean_is_scalar(v___x_3495_))
{
lean_object* v_val_3497_; 
v_val_3497_ = lean_ctor_get(v___x_3495_, 0);
lean_inc(v_val_3497_);
lean_dec_ref_known(v___x_3495_, 1);
v___y_3492_ = v_val_3497_;
goto v___jp_3491_;
}
else
{
lean_object* v___x_3496_; 
v___x_3496_ = lean_unsigned_to_nat(0u);
v___y_3492_ = v___x_3496_;
goto v___jp_3491_;
}
v___jp_3478_:
{
lean_object* v___x_3482_; 
if (v_isShared_3477_ == 0)
{
lean_ctor_set(v___x_3476_, 1, v___y_3480_);
lean_ctor_set(v___x_3476_, 0, v___y_3479_);
v___x_3482_ = v___x_3476_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v___y_3479_);
lean_ctor_set(v_reuseFailAlloc_3489_, 1, v___y_3480_);
v___x_3482_ = v_reuseFailAlloc_3489_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v_pos2traces_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; 
v___x_3483_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__1));
lean_inc_ref(v___x_3482_);
lean_inc_ref(v___f_3468_);
lean_inc_ref(v___f_3467_);
v___x_3484_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(v___f_3467_, v___f_3468_, v_____s_3469_, v___x_3482_, v___x_3483_);
v___x_3485_ = lean_array_push(v___x_3484_, v_msg_3474_);
v_pos2traces_3486_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_3467_, v___f_3468_, v_____s_3469_, v___x_3482_, v___x_3485_);
v___x_3487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3487_, 0, v_pos2traces_3486_);
v___x_3488_ = lean_apply_2(v_toPure_3470_, lean_box(0), v___x_3487_);
return v___x_3488_;
}
}
v___jp_3491_:
{
lean_object* v___x_3493_; 
v___x_3493_ = l_Lean_Syntax_getTailPos_x3f(v_ref_3490_, v___x_3471_);
lean_dec(v_ref_3490_);
if (!lean_is_scalar(v___x_3493_))
{
lean_object* v_val_3494_; 
v_val_3494_ = lean_ctor_get(v___x_3493_, 0);
lean_inc(v_val_3494_);
lean_dec_ref_known(v___x_3493_, 1);
v___y_3479_ = v___y_3492_;
v___y_3480_ = v_val_3494_;
goto v___jp_3478_;
}
else
{
lean_inc(v___y_3492_);
v___y_3479_ = v___y_3492_;
v___y_3480_ = v___y_3492_;
goto v___jp_3478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7___boxed(lean_object* v_traceElem_3499_, lean_object* v___f_3500_, lean_object* v___f_3501_, lean_object* v_____s_3502_, lean_object* v_toPure_3503_, lean_object* v___x_3504_, lean_object* v_____do__lift_3505_){
_start:
{
uint8_t v___x_1115__boxed_3506_; lean_object* v_res_3507_; 
v___x_1115__boxed_3506_ = lean_unbox(v___x_3504_);
v_res_3507_ = l_Lean_addTraceAsMessages___redArg___lam__7(v_traceElem_3499_, v___f_3500_, v___f_3501_, v_____s_3502_, v_toPure_3503_, v___x_1115__boxed_3506_, v_____do__lift_3505_);
lean_dec(v_____do__lift_3505_);
return v_res_3507_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8(lean_object* v_inst_3508_, lean_object* v___f_3509_, lean_object* v___f_3510_, lean_object* v_toPure_3511_, uint8_t v___x_3512_, lean_object* v_toBind_3513_, lean_object* v_traceElem_3514_, lean_object* v_____s_3515_){
_start:
{
lean_object* v_getRef_3516_; lean_object* v___x_3517_; lean_object* v___f_3518_; lean_object* v___x_3519_; 
v_getRef_3516_ = lean_ctor_get(v_inst_3508_, 0);
lean_inc(v_getRef_3516_);
lean_dec_ref(v_inst_3508_);
v___x_3517_ = lean_box(v___x_3512_);
v___f_3518_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__7___boxed), 7, 6);
lean_closure_set(v___f_3518_, 0, v_traceElem_3514_);
lean_closure_set(v___f_3518_, 1, v___f_3509_);
lean_closure_set(v___f_3518_, 2, v___f_3510_);
lean_closure_set(v___f_3518_, 3, v_____s_3515_);
lean_closure_set(v___f_3518_, 4, v_toPure_3511_);
lean_closure_set(v___f_3518_, 5, v___x_3517_);
v___x_3519_ = lean_apply_4(v_toBind_3513_, lean_box(0), lean_box(0), v_getRef_3516_, v___f_3518_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8___boxed(lean_object* v_inst_3520_, lean_object* v___f_3521_, lean_object* v___f_3522_, lean_object* v_toPure_3523_, lean_object* v___x_3524_, lean_object* v_toBind_3525_, lean_object* v_traceElem_3526_, lean_object* v_____s_3527_){
_start:
{
uint8_t v___x_1175__boxed_3528_; lean_object* v_res_3529_; 
v___x_1175__boxed_3528_ = lean_unbox(v___x_3524_);
v_res_3529_ = l_Lean_addTraceAsMessages___redArg___lam__8(v_inst_3520_, v___f_3521_, v___f_3522_, v_toPure_3523_, v___x_1175__boxed_3528_, v_toBind_3525_, v_traceElem_3526_, v_____s_3527_);
return v_res_3529_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__0(void){
_start:
{
lean_object* v___x_3530_; lean_object* v___f_3531_; 
v___x_3530_ = lean_alloc_closure((void*)(l_instDecidableEqRaw___boxed), 2, 0);
v___f_3531_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3531_, 0, v___x_3530_);
return v___f_3531_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__1(void){
_start:
{
lean_object* v___f_3532_; lean_object* v___f_3533_; 
v___f_3532_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__0, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__0_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__0);
v___f_3533_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3533_, 0, v___f_3532_);
lean_closure_set(v___f_3533_, 1, v___f_3532_);
return v___f_3533_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__2(void){
_start:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3534_ = lean_box(0);
v___x_3535_ = lean_unsigned_to_nat(16u);
v___x_3536_ = lean_mk_array(v___x_3535_, v___x_3534_);
return v___x_3536_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v_pos2traces_3539_; 
v___x_3537_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__2, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__2_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__2);
v___x_3538_ = lean_unsigned_to_nat(0u);
v_pos2traces_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_3539_, 0, v___x_3538_);
lean_ctor_set(v_pos2traces_3539_, 1, v___x_3537_);
return v_pos2traces_3539_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9(lean_object* v_inst_3540_, lean_object* v___f_3541_, lean_object* v_toPure_3542_, lean_object* v_toBind_3543_, lean_object* v_inst_3544_, lean_object* v___f_3545_, lean_object* v_traces_3546_){
_start:
{
uint8_t v___x_3547_; 
v___x_3547_ = l_Lean_PersistentArray_isEmpty___redArg(v_traces_3546_);
if (v___x_3547_ == 0)
{
lean_object* v___f_3548_; lean_object* v___x_3549_; lean_object* v___f_3550_; lean_object* v_pos2traces_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; 
v___f_3548_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__1, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__1_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__1);
v___x_3549_ = lean_box(v___x_3547_);
lean_inc(v_toBind_3543_);
v___f_3550_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__8___boxed), 8, 6);
lean_closure_set(v___f_3550_, 0, v_inst_3540_);
lean_closure_set(v___f_3550_, 1, v___f_3548_);
lean_closure_set(v___f_3550_, 2, v___f_3541_);
lean_closure_set(v___f_3550_, 3, v_toPure_3542_);
lean_closure_set(v___f_3550_, 4, v___x_3549_);
lean_closure_set(v___f_3550_, 5, v_toBind_3543_);
v_pos2traces_3551_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__3, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__3_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__3);
v___x_3552_ = l_Lean_PersistentArray_forIn___redArg(v_inst_3544_, v_traces_3546_, v_pos2traces_3551_, v___f_3550_);
v___x_3553_ = lean_apply_4(v_toBind_3543_, lean_box(0), lean_box(0), v___x_3552_, v___f_3545_);
return v___x_3553_;
}
else
{
lean_object* v___x_3554_; lean_object* v___x_3555_; 
lean_dec(v___f_3545_);
lean_dec_ref(v_inst_3544_);
lean_dec(v_toBind_3543_);
lean_dec_ref(v___f_3541_);
lean_dec_ref(v_inst_3540_);
v___x_3554_ = lean_box(0);
v___x_3555_ = lean_apply_2(v_toPure_3542_, lean_box(0), v___x_3554_);
return v___x_3555_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___boxed(lean_object* v_inst_3556_, lean_object* v___f_3557_, lean_object* v_toPure_3558_, lean_object* v_toBind_3559_, lean_object* v_inst_3560_, lean_object* v___f_3561_, lean_object* v_traces_3562_){
_start:
{
lean_object* v_res_3563_; 
v_res_3563_ = l_Lean_addTraceAsMessages___redArg___lam__9(v_inst_3556_, v___f_3557_, v_toPure_3558_, v_toBind_3559_, v_inst_3560_, v___f_3561_, v_traces_3562_);
lean_dec_ref(v_traces_3562_);
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10(lean_object* v_toPure_3564_, lean_object* v_logMessage_3565_, lean_object* v_toBind_3566_, lean_object* v_toMonadFileMap_3567_, lean_object* v_getFileName_3568_, lean_object* v_inst_3569_, lean_object* v___f_3570_, lean_object* v___f_3571_, lean_object* v___f_3572_, lean_object* v_inst_3573_, lean_object* v___f_3574_, lean_object* v_inst_3575_, lean_object* v_____do__lift_3576_){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3580_ = l_Lean_KVMap_instValueBool;
v___x_3581_ = l_Lean_KVMap_instValueString;
v___x_3582_ = l_Lean_trace_profiler_output;
v___x_3583_ = l_Lean_Option_get_x3f___redArg(v___x_3581_, v_____do__lift_3576_, v___x_3582_);
if (!lean_is_scalar(v___x_3583_))
{
lean_dec_ref_known(v___x_3583_, 1);
lean_dec_ref(v_inst_3575_);
lean_dec_ref(v___f_3574_);
lean_dec_ref(v_inst_3573_);
lean_dec_ref(v___f_3572_);
lean_dec_ref(v___f_3571_);
lean_dec(v___f_3570_);
lean_dec_ref(v_inst_3569_);
lean_dec(v_getFileName_3568_);
lean_dec(v_toMonadFileMap_3567_);
lean_dec(v_toBind_3566_);
lean_dec(v_logMessage_3565_);
goto v___jp_3577_;
}
else
{
lean_object* v___x_3584_; lean_object* v___x_3585_; uint8_t v___x_3586_; 
v___x_3584_ = l_Lean_trace_profiler_serve;
v___x_3585_ = l_Lean_Option_get___redArg(v___x_3580_, v_____do__lift_3576_, v___x_3584_);
v___x_3586_ = lean_unbox(v___x_3585_);
lean_dec(v___x_3585_);
if (v___x_3586_ == 0)
{
uint8_t v___x_3587_; lean_object* v___x_3588_; lean_object* v___f_3589_; lean_object* v___f_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v___x_3587_ = 1;
v___x_3588_ = lean_box(v___x_3587_);
lean_inc_ref_n(v_inst_3569_, 2);
lean_inc_n(v_toBind_3566_, 2);
lean_inc(v_toPure_3564_);
v___f_3589_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__6___boxed), 11, 10);
lean_closure_set(v___f_3589_, 0, v_toPure_3564_);
lean_closure_set(v___f_3589_, 1, v___x_3588_);
lean_closure_set(v___f_3589_, 2, v_logMessage_3565_);
lean_closure_set(v___f_3589_, 3, v_toBind_3566_);
lean_closure_set(v___f_3589_, 4, v_toMonadFileMap_3567_);
lean_closure_set(v___f_3589_, 5, v_getFileName_3568_);
lean_closure_set(v___f_3589_, 6, v_inst_3569_);
lean_closure_set(v___f_3589_, 7, v___f_3570_);
lean_closure_set(v___f_3589_, 8, v___f_3571_);
lean_closure_set(v___f_3589_, 9, v___f_3572_);
v___f_3590_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__9___boxed), 7, 6);
lean_closure_set(v___f_3590_, 0, v_inst_3573_);
lean_closure_set(v___f_3590_, 1, v___f_3574_);
lean_closure_set(v___f_3590_, 2, v_toPure_3564_);
lean_closure_set(v___f_3590_, 3, v_toBind_3566_);
lean_closure_set(v___f_3590_, 4, v_inst_3569_);
lean_closure_set(v___f_3590_, 5, v___f_3589_);
v___x_3591_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_3569_, v_inst_3575_);
v___x_3592_ = lean_apply_4(v_toBind_3566_, lean_box(0), lean_box(0), v___x_3591_, v___f_3590_);
return v___x_3592_;
}
else
{
lean_dec_ref(v_inst_3575_);
lean_dec_ref(v___f_3574_);
lean_dec_ref(v_inst_3573_);
lean_dec_ref(v___f_3572_);
lean_dec_ref(v___f_3571_);
lean_dec(v___f_3570_);
lean_dec_ref(v_inst_3569_);
lean_dec(v_getFileName_3568_);
lean_dec(v_toMonadFileMap_3567_);
lean_dec(v_toBind_3566_);
lean_dec(v_logMessage_3565_);
goto v___jp_3577_;
}
}
v___jp_3577_:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; 
v___x_3578_ = lean_box(0);
v___x_3579_ = lean_apply_2(v_toPure_3564_, lean_box(0), v___x_3578_);
return v___x_3579_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10___boxed(lean_object* v_toPure_3593_, lean_object* v_logMessage_3594_, lean_object* v_toBind_3595_, lean_object* v_toMonadFileMap_3596_, lean_object* v_getFileName_3597_, lean_object* v_inst_3598_, lean_object* v___f_3599_, lean_object* v___f_3600_, lean_object* v___f_3601_, lean_object* v_inst_3602_, lean_object* v___f_3603_, lean_object* v_inst_3604_, lean_object* v_____do__lift_3605_){
_start:
{
lean_object* v_res_3606_; 
v_res_3606_ = l_Lean_addTraceAsMessages___redArg___lam__10(v_toPure_3593_, v_logMessage_3594_, v_toBind_3595_, v_toMonadFileMap_3596_, v_getFileName_3597_, v_inst_3598_, v___f_3599_, v___f_3600_, v___f_3601_, v_inst_3602_, v___f_3603_, v_inst_3604_, v_____do__lift_3605_);
lean_dec_ref(v_____do__lift_3605_);
return v_res_3606_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg(lean_object* v_inst_3612_, lean_object* v_inst_3613_, lean_object* v_inst_3614_, lean_object* v_inst_3615_, lean_object* v_inst_3616_){
_start:
{
lean_object* v___f_3617_; lean_object* v_toApplicative_3618_; lean_object* v_toBind_3619_; lean_object* v_getOptionsUnrestricted_3620_; lean_object* v_toPure_3621_; lean_object* v_toMonadFileMap_3622_; lean_object* v_getFileName_3623_; lean_object* v_logMessage_3624_; lean_object* v___f_3625_; lean_object* v___f_3626_; lean_object* v___f_3627_; lean_object* v___f_3628_; lean_object* v___x_3629_; 
v___f_3617_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__1));
v_toApplicative_3618_ = lean_ctor_get(v_inst_3613_, 0);
v_toBind_3619_ = lean_ctor_get(v_inst_3613_, 1);
lean_inc_n(v_toBind_3619_, 2);
v_getOptionsUnrestricted_3620_ = lean_ctor_get(v_inst_3612_, 1);
lean_inc(v_getOptionsUnrestricted_3620_);
lean_dec_ref(v_inst_3612_);
v_toPure_3621_ = lean_ctor_get(v_toApplicative_3618_, 1);
lean_inc_n(v_toPure_3621_, 2);
v_toMonadFileMap_3622_ = lean_ctor_get(v_inst_3615_, 0);
lean_inc(v_toMonadFileMap_3622_);
v_getFileName_3623_ = lean_ctor_get(v_inst_3615_, 2);
lean_inc(v_getFileName_3623_);
v_logMessage_3624_ = lean_ctor_get(v_inst_3615_, 4);
lean_inc(v_logMessage_3624_);
lean_dec_ref(v_inst_3615_);
v___f_3625_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__2));
v___f_3626_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__3));
v___f_3627_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3627_, 0, v_toPure_3621_);
v___f_3628_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__10___boxed), 13, 12);
lean_closure_set(v___f_3628_, 0, v_toPure_3621_);
lean_closure_set(v___f_3628_, 1, v_logMessage_3624_);
lean_closure_set(v___f_3628_, 2, v_toBind_3619_);
lean_closure_set(v___f_3628_, 3, v_toMonadFileMap_3622_);
lean_closure_set(v___f_3628_, 4, v_getFileName_3623_);
lean_closure_set(v___f_3628_, 5, v_inst_3613_);
lean_closure_set(v___f_3628_, 6, v___f_3627_);
lean_closure_set(v___f_3628_, 7, v___f_3625_);
lean_closure_set(v___f_3628_, 8, v___f_3626_);
lean_closure_set(v___f_3628_, 9, v_inst_3614_);
lean_closure_set(v___f_3628_, 10, v___f_3617_);
lean_closure_set(v___f_3628_, 11, v_inst_3616_);
v___x_3629_ = lean_apply_4(v_toBind_3619_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3620_, v___f_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages(lean_object* v_m_3630_, lean_object* v_inst_3631_, lean_object* v_inst_3632_, lean_object* v_inst_3633_, lean_object* v_inst_3634_, lean_object* v_inst_3635_){
_start:
{
lean_object* v___x_3636_; 
v___x_3636_ = l_Lean_addTraceAsMessages___redArg(v_inst_3631_, v_inst_3632_, v_inst_3633_, v_inst_3634_, v_inst_3635_);
return v___x_3636_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; 
v___x_3678_ = lean_unsigned_to_nat(2826257906u);
v___x_3679_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__17_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3680_ = l_Lean_Name_num___override(v___x_3679_, v___x_3678_);
return v___x_3680_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3682_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__19_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3683_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3684_ = l_Lean_Name_str___override(v___x_3683_, v___x_3682_);
return v___x_3684_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3686_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__21_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3687_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3688_ = l_Lean_Name_str___override(v___x_3687_, v___x_3686_);
return v___x_3688_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; 
v___x_3689_ = lean_unsigned_to_nat(2u);
v___x_3690_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3691_ = l_Lean_Name_num___override(v___x_3690_, v___x_3689_);
return v___x_3691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3693_; uint8_t v___x_3694_; lean_object* v___x_3695_; 
v___x_3693_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3694_ = 0;
v___x_3695_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3693_, v___x_3694_, v___x_3695_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2____boxed(lean_object* v_a_3698_){
_start:
{
lean_object* v_res_3699_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_();
v_res_3699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3699_, 0, _res.v0);
}
return v_res_3699_;
}
}
lean_object* runtime_initialize_Lean_Elab_Exception(uint8_t builtin);
lean_object* runtime_initialize_Lean_Log(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_Trace(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedTraceElem_default = _init_l_Lean_instInhabitedTraceElem_default();
lean_mark_persistent(l_Lean_instInhabitedTraceElem_default);
l_Lean_instInhabitedTraceElem = _init_l_Lean_instInhabitedTraceElem();
lean_mark_persistent(l_Lean_instInhabitedTraceElem);
l_Lean_instInhabitedTraceState_default = _init_l_Lean_instInhabitedTraceState_default();
lean_mark_persistent(l_Lean_instInhabitedTraceState_default);
l_Lean_instInhabitedTraceState = _init_l_Lean_instInhabitedTraceState();
lean_mark_persistent(l_Lean_instInhabitedTraceState);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_inheritedTraceOptions = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_inheritedTraceOptions);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_threshold = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_threshold);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_useHeartbeats = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_useHeartbeats);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_output = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_output);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_serve = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_serve);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_output_pp = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_output_pp);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_Trace(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_MonadTrace_getInheritedTraceOptions___autoParam = _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam();
lean_mark_persistent(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam);
l_Lean_registerTraceClass___auto__1 = _init_l_Lean_registerTraceClass___auto__1();
lean_mark_persistent(l_Lean_registerTraceClass___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Exception(uint8_t builtin);
lean_object* initialize_Lean_Log(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_Trace(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_Trace(builtin);
}
#ifdef __cplusplus
}
#endif
