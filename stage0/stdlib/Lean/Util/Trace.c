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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler;
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trace_profiler_useHeartbeats;
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_);
v___x_28_ = lean_st_mk_ref(v___x_27_);
v___x_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2____boxed(lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(lean_object* v_name_785_, lean_object* v_decl_786_, lean_object* v_ref_787_){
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
lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_803_; 
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_803_ == 0)
{
lean_object* v_unused_804_; 
v_unused_804_ = lean_ctor_get(v___x_795_, 0);
lean_dec(v_unused_804_);
v___x_797_ = v___x_795_;
v_isShared_798_ = v_isSharedCheck_803_;
goto v_resetjp_796_;
}
else
{
lean_dec(v___x_795_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_803_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_799_; lean_object* v___x_801_; 
lean_inc(v_defValue_789_);
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v_name_785_);
lean_ctor_set(v___x_799_, 1, v_defValue_789_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 0, v___x_799_);
v___x_801_ = v___x_797_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_799_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
else
{
lean_object* v_a_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_812_; 
lean_dec(v_name_785_);
v_a_805_ = lean_ctor_get(v___x_795_, 0);
v_isSharedCheck_812_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_812_ == 0)
{
v___x_807_ = v___x_795_;
v_isShared_808_ = v_isSharedCheck_812_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_a_805_);
lean_dec(v___x_795_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_812_;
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
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_a_805_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_813_, lean_object* v_decl_814_, lean_object* v_ref_815_, lean_object* v_a_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v_name_813_, v_decl_814_, v_ref_815_);
lean_dec_ref(v_decl_814_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_833_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_834_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_835_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_836_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_833_, v___x_834_, v___x_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4____boxed(lean_object* v_a_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_();
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(lean_object* v_name_839_, lean_object* v_decl_840_, lean_object* v_ref_841_){
_start:
{
lean_object* v_defValue_843_; lean_object* v_descr_844_; lean_object* v_deprecation_x3f_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v_defValue_843_ = lean_ctor_get(v_decl_840_, 0);
v_descr_844_ = lean_ctor_get(v_decl_840_, 1);
v_deprecation_x3f_845_ = lean_ctor_get(v_decl_840_, 2);
lean_inc(v_defValue_843_);
v___x_846_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_846_, 0, v_defValue_843_);
lean_inc(v_deprecation_x3f_845_);
lean_inc_ref(v_descr_844_);
lean_inc_n(v_name_839_, 2);
v___x_847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_847_, 0, v_name_839_);
lean_ctor_set(v___x_847_, 1, v_ref_841_);
lean_ctor_set(v___x_847_, 2, v___x_846_);
lean_ctor_set(v___x_847_, 3, v_descr_844_);
lean_ctor_set(v___x_847_, 4, v_deprecation_x3f_845_);
v___x_848_ = lean_register_option(v_name_839_, v___x_847_);
if (lean_ptr_tag(v___x_848_) == 0)
{
lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_856_; 
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; 
v_unused_857_ = lean_ctor_get(v___x_848_, 0);
lean_dec(v_unused_857_);
v___x_850_ = v___x_848_;
v_isShared_851_ = v_isSharedCheck_856_;
goto v_resetjp_849_;
}
else
{
lean_dec(v___x_848_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_856_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_852_; lean_object* v___x_854_; 
lean_inc(v_defValue_843_);
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v_name_839_);
lean_ctor_set(v___x_852_, 1, v_defValue_843_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v___x_852_);
v___x_854_ = v___x_850_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_852_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
lean_dec(v_name_839_);
v_a_858_ = lean_ctor_get(v___x_848_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_865_ == 0)
{
v___x_860_ = v___x_848_;
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_848_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_866_, lean_object* v_decl_867_, lean_object* v_ref_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(v_name_866_, v_decl_867_, v_ref_868_);
lean_dec_ref(v_decl_867_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_887_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_888_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_889_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_890_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(v___x_887_, v___x_888_, v___x_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4____boxed(lean_object* v_a_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_();
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_910_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_911_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_912_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_913_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_910_, v___x_911_, v___x_912_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4____boxed(lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
v_res_915_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_();
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(lean_object* v_name_916_, lean_object* v_decl_917_, lean_object* v_ref_918_){
_start:
{
lean_object* v_defValue_920_; lean_object* v_descr_921_; lean_object* v_deprecation_x3f_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v_defValue_920_ = lean_ctor_get(v_decl_917_, 0);
v_descr_921_ = lean_ctor_get(v_decl_917_, 1);
v_deprecation_x3f_922_ = lean_ctor_get(v_decl_917_, 2);
lean_inc(v_defValue_920_);
v___x_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_923_, 0, v_defValue_920_);
lean_inc(v_deprecation_x3f_922_);
lean_inc_ref(v_descr_921_);
lean_inc_n(v_name_916_, 2);
v___x_924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_924_, 0, v_name_916_);
lean_ctor_set(v___x_924_, 1, v_ref_918_);
lean_ctor_set(v___x_924_, 2, v___x_923_);
lean_ctor_set(v___x_924_, 3, v_descr_921_);
lean_ctor_set(v___x_924_, 4, v_deprecation_x3f_922_);
v___x_925_ = lean_register_option(v_name_916_, v___x_924_);
if (lean_ptr_tag(v___x_925_) == 0)
{
lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_933_; 
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_933_ == 0)
{
lean_object* v_unused_934_; 
v_unused_934_ = lean_ctor_get(v___x_925_, 0);
lean_dec(v_unused_934_);
v___x_927_ = v___x_925_;
v_isShared_928_ = v_isSharedCheck_933_;
goto v_resetjp_926_;
}
else
{
lean_dec(v___x_925_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_933_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_929_; lean_object* v___x_931_; 
lean_inc(v_defValue_920_);
v___x_929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_929_, 0, v_name_916_);
lean_ctor_set(v___x_929_, 1, v_defValue_920_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_929_);
v___x_931_ = v___x_927_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_929_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
else
{
lean_object* v_a_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_942_; 
lean_dec(v_name_916_);
v_a_935_ = lean_ctor_get(v___x_925_, 0);
v_isSharedCheck_942_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_942_ == 0)
{
v___x_937_ = v___x_925_;
v_isShared_938_ = v_isSharedCheck_942_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_a_935_);
lean_dec(v___x_925_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_942_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_940_; 
if (v_isShared_938_ == 0)
{
v___x_940_ = v___x_937_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_a_935_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_943_, lean_object* v_decl_944_, lean_object* v_ref_945_, lean_object* v_a_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(v_name_943_, v_decl_944_, v_ref_945_);
lean_dec_ref(v_decl_944_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_964_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_965_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_966_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_967_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(v___x_964_, v___x_965_, v___x_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4____boxed(lean_object* v_a_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_();
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_987_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_988_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_989_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_990_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_987_, v___x_988_, v___x_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4____boxed(lean_object* v_a_991_){
_start:
{
lean_object* v_res_992_; 
v_res_992_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_();
return v_res_992_;
}
}
LEAN_EXPORT uint8_t l_Lean_trace_profiler_isExporting(lean_object* v_opts_993_){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_994_ = l_Lean_KVMap_instValueBool;
v___x_995_ = l_Lean_KVMap_instValueString;
v___x_996_ = l_Lean_trace_profiler_output;
v___x_997_ = l_Lean_Option_get_x3f___redArg(v___x_995_, v_opts_993_, v___x_996_);
if (!lean_is_scalar(v___x_997_))
{
uint8_t v___x_1001_; 
lean_dec_ref_known(v___x_997_, 1);
v___x_1001_ = 1;
return v___x_1001_;
}
else
{
lean_object* v___x_998_; lean_object* v___x_999_; uint8_t v___x_1000_; 
v___x_998_ = l_Lean_trace_profiler_serve;
v___x_999_ = l_Lean_Option_get___redArg(v___x_994_, v_opts_993_, v___x_998_);
v___x_1000_ = lean_unbox(v___x_999_);
lean_dec(v___x_999_);
return v___x_1000_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace_profiler_isExporting___boxed(lean_object* v_opts_1002_){
_start:
{
uint8_t v_res_1003_; lean_object* v_r_1004_; 
v_res_1003_ = l_Lean_trace_profiler_isExporting(v_opts_1002_);
lean_dec_ref(v_opts_1002_);
v_r_1004_ = lean_box(v_res_1003_);
return v_r_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1024_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_1025_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_1026_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_1027_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_1024_, v___x_1025_, v___x_1026_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4____boxed(lean_object* v_a_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_();
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(lean_object* v_start_1030_, lean_object* v_a_1031_, lean_object* v_toPure_1032_, lean_object* v_stop_1033_){
_start:
{
double v___x_1034_; double v___x_1035_; double v___x_1036_; double v___x_1037_; double v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1034_ = lean_float_of_nat(v_start_1030_);
v___x_1035_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1036_ = lean_float_div(v___x_1034_, v___x_1035_);
v___x_1037_ = lean_float_of_nat(v_stop_1033_);
v___x_1038_ = lean_float_div(v___x_1037_, v___x_1035_);
v___x_1039_ = lean_box_float(v___x_1036_);
v___x_1040_ = lean_box_float(v___x_1038_);
v___x_1041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1039_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v_a_1031_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = lean_apply_2(v_toPure_1032_, lean_box(0), v___x_1042_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed(lean_object* v_start_1044_, lean_object* v_a_1045_, lean_object* v_toPure_1046_, lean_object* v_stop_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(v_start_1044_, v_a_1045_, v_toPure_1046_, v_stop_1047_);
lean_dec(v_stop_1047_);
lean_dec(v_start_1044_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1(lean_object* v_start_1049_, lean_object* v_toPure_1050_, lean_object* v_toBind_1051_, lean_object* v___x_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v___f_1054_; lean_object* v___x_1055_; 
v___f_1054_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1054_, 0, v_start_1049_);
lean_closure_set(v___f_1054_, 1, v_a_1053_);
lean_closure_set(v___f_1054_, 2, v_toPure_1050_);
v___x_1055_ = lean_apply_4(v_toBind_1051_, lean_box(0), lean_box(0), v___x_1052_, v___f_1054_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2(lean_object* v_toPure_1056_, lean_object* v_toBind_1057_, lean_object* v___x_1058_, lean_object* v_act_1059_, lean_object* v_start_1060_){
_start:
{
lean_object* v___f_1061_; lean_object* v___x_1062_; 
lean_inc(v_toBind_1057_);
v___f_1061_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1061_, 0, v_start_1060_);
lean_closure_set(v___f_1061_, 1, v_toPure_1056_);
lean_closure_set(v___f_1061_, 2, v_toBind_1057_);
lean_closure_set(v___f_1061_, 3, v___x_1058_);
v___x_1062_ = lean_apply_4(v_toBind_1057_, lean_box(0), lean_box(0), v_act_1059_, v___f_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(lean_object* v_start_1063_, lean_object* v_a_1064_, lean_object* v_toPure_1065_, lean_object* v_stop_1066_){
_start:
{
double v___x_1067_; double v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1067_ = lean_float_of_nat(v_start_1063_);
v___x_1068_ = lean_float_of_nat(v_stop_1066_);
v___x_1069_ = lean_box_float(v___x_1067_);
v___x_1070_ = lean_box_float(v___x_1068_);
v___x_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1069_);
lean_ctor_set(v___x_1071_, 1, v___x_1070_);
v___x_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1072_, 0, v_a_1064_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = lean_apply_2(v_toPure_1065_, lean_box(0), v___x_1072_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed(lean_object* v_start_1074_, lean_object* v_a_1075_, lean_object* v_toPure_1076_, lean_object* v_stop_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(v_start_1074_, v_a_1075_, v_toPure_1076_, v_stop_1077_);
lean_dec(v_stop_1077_);
lean_dec(v_start_1074_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4(lean_object* v_start_1079_, lean_object* v_toPure_1080_, lean_object* v_toBind_1081_, lean_object* v___x_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v___f_1084_; lean_object* v___x_1085_; 
v___f_1084_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1084_, 0, v_start_1079_);
lean_closure_set(v___f_1084_, 1, v_a_1083_);
lean_closure_set(v___f_1084_, 2, v_toPure_1080_);
v___x_1085_ = lean_apply_4(v_toBind_1081_, lean_box(0), lean_box(0), v___x_1082_, v___f_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5(lean_object* v_toPure_1086_, lean_object* v_toBind_1087_, lean_object* v___x_1088_, lean_object* v_act_1089_, lean_object* v_start_1090_){
_start:
{
lean_object* v___f_1091_; lean_object* v___x_1092_; 
lean_inc(v_toBind_1087_);
v___f_1091_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1091_, 0, v_start_1090_);
lean_closure_set(v___f_1091_, 1, v_toPure_1086_);
lean_closure_set(v___f_1091_, 2, v_toBind_1087_);
lean_closure_set(v___f_1091_, 3, v___x_1088_);
v___x_1092_ = lean_apply_4(v_toBind_1087_, lean_box(0), lean_box(0), v_act_1089_, v___f_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_opts_1097_, lean_object* v_act_1098_){
_start:
{
lean_object* v___x_1099_; lean_object* v_toApplicative_1100_; lean_object* v_toBind_1101_; lean_object* v_toPure_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1099_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1100_ = lean_ctor_get(v_inst_1095_, 0);
lean_inc_ref(v_toApplicative_1100_);
v_toBind_1101_ = lean_ctor_get(v_inst_1095_, 1);
lean_inc(v_toBind_1101_);
lean_dec_ref(v_inst_1095_);
v_toPure_1102_ = lean_ctor_get(v_toApplicative_1100_, 1);
lean_inc(v_toPure_1102_);
lean_dec_ref(v_toApplicative_1100_);
v___x_1103_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1104_ = l_Lean_Option_get___redArg(v___x_1099_, v_opts_1097_, v___x_1103_);
v___x_1105_ = lean_unbox(v___x_1104_);
lean_dec(v___x_1104_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___f_1108_; lean_object* v___x_1109_; 
v___x_1106_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1107_ = lean_apply_2(v_inst_1096_, lean_box(0), v___x_1106_);
lean_inc(v___x_1107_);
lean_inc(v_toBind_1101_);
v___f_1108_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1108_, 0, v_toPure_1102_);
lean_closure_set(v___f_1108_, 1, v_toBind_1101_);
lean_closure_set(v___f_1108_, 2, v___x_1107_);
lean_closure_set(v___f_1108_, 3, v_act_1098_);
v___x_1109_ = lean_apply_4(v_toBind_1101_, lean_box(0), lean_box(0), v___x_1107_, v___f_1108_);
return v___x_1109_;
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___f_1112_; lean_object* v___x_1113_; 
v___x_1110_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1111_ = lean_apply_2(v_inst_1096_, lean_box(0), v___x_1110_);
lean_inc(v___x_1111_);
lean_inc(v_toBind_1101_);
v___f_1112_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1112_, 0, v_toPure_1102_);
lean_closure_set(v___f_1112_, 1, v_toBind_1101_);
lean_closure_set(v___f_1112_, 2, v___x_1111_);
lean_closure_set(v___f_1112_, 3, v_act_1098_);
v___x_1113_ = lean_apply_4(v_toBind_1101_, lean_box(0), lean_box(0), v___x_1111_, v___f_1112_);
return v___x_1113_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___boxed(lean_object* v_inst_1114_, lean_object* v_inst_1115_, lean_object* v_opts_1116_, lean_object* v_act_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(v_inst_1114_, v_inst_1115_, v_opts_1116_, v_act_1117_);
lean_dec_ref(v_opts_1116_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop(lean_object* v_00_u03b1_1119_, lean_object* v_m_1120_, lean_object* v_inst_1121_, lean_object* v_inst_1122_, lean_object* v_opts_1123_, lean_object* v_act_1124_){
_start:
{
lean_object* v___x_1125_; lean_object* v_toApplicative_1126_; lean_object* v_toBind_1127_; lean_object* v_toPure_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; uint8_t v___x_1131_; 
v___x_1125_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1126_ = lean_ctor_get(v_inst_1121_, 0);
lean_inc_ref(v_toApplicative_1126_);
v_toBind_1127_ = lean_ctor_get(v_inst_1121_, 1);
lean_inc(v_toBind_1127_);
lean_dec_ref(v_inst_1121_);
v_toPure_1128_ = lean_ctor_get(v_toApplicative_1126_, 1);
lean_inc(v_toPure_1128_);
lean_dec_ref(v_toApplicative_1126_);
v___x_1129_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1130_ = l_Lean_Option_get___redArg(v___x_1125_, v_opts_1123_, v___x_1129_);
v___x_1131_ = lean_unbox(v___x_1130_);
lean_dec(v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___f_1134_; lean_object* v___x_1135_; 
v___x_1132_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1133_ = lean_apply_2(v_inst_1122_, lean_box(0), v___x_1132_);
lean_inc(v___x_1133_);
lean_inc(v_toBind_1127_);
v___f_1134_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1134_, 0, v_toPure_1128_);
lean_closure_set(v___f_1134_, 1, v_toBind_1127_);
lean_closure_set(v___f_1134_, 2, v___x_1133_);
lean_closure_set(v___f_1134_, 3, v_act_1124_);
v___x_1135_ = lean_apply_4(v_toBind_1127_, lean_box(0), lean_box(0), v___x_1133_, v___f_1134_);
return v___x_1135_;
}
else
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___f_1138_; lean_object* v___x_1139_; 
v___x_1136_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1137_ = lean_apply_2(v_inst_1122_, lean_box(0), v___x_1136_);
lean_inc(v___x_1137_);
lean_inc(v_toBind_1127_);
v___f_1138_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1138_, 0, v_toPure_1128_);
lean_closure_set(v___f_1138_, 1, v_toBind_1127_);
lean_closure_set(v___f_1138_, 2, v___x_1137_);
lean_closure_set(v___f_1138_, 3, v_act_1124_);
v___x_1139_ = lean_apply_4(v_toBind_1127_, lean_box(0), lean_box(0), v___x_1137_, v___f_1138_);
return v___x_1139_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___boxed(lean_object* v_00_u03b1_1140_, lean_object* v_m_1141_, lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_opts_1144_, lean_object* v_act_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l___private_Lean_Util_Trace_0__Lean_withStartStop(v_00_u03b1_1140_, v_m_1141_, v_inst_1142_, v_inst_1143_, v_opts_1144_, v_act_1145_);
lean_dec_ref(v_opts_1144_);
return v_res_1146_;
}
}
LEAN_EXPORT double l_Lean_trace_profiler_threshold_unitAdjusted(lean_object* v_o_1147_){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v___x_1148_ = l_Lean_KVMap_instValueBool;
v___x_1149_ = l_Lean_KVMap_instValueNat;
v___x_1150_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1151_ = l_Lean_Option_get___redArg(v___x_1148_, v_o_1147_, v___x_1150_);
v___x_1152_ = lean_unbox(v___x_1151_);
lean_dec(v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; lean_object* v___x_1154_; double v___x_1155_; double v___x_1156_; double v___x_1157_; 
v___x_1153_ = l_Lean_trace_profiler_threshold;
v___x_1154_ = l_Lean_Option_get___redArg(v___x_1149_, v_o_1147_, v___x_1153_);
v___x_1155_ = lean_float_of_nat(v___x_1154_);
lean_dec(v___x_1154_);
v___x_1156_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1157_ = lean_float_div(v___x_1155_, v___x_1156_);
return v___x_1157_;
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; double v___x_1160_; 
v___x_1158_ = l_Lean_trace_profiler_threshold;
v___x_1159_ = l_Lean_Option_get___redArg(v___x_1149_, v_o_1147_, v___x_1158_);
v___x_1160_ = lean_float_of_nat(v___x_1159_);
lean_dec(v___x_1159_);
return v___x_1160_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace_profiler_threshold_unitAdjusted___boxed(lean_object* v_o_1161_){
_start:
{
double v_res_1162_; lean_object* v_r_1163_; 
v_res_1162_ = l_Lean_trace_profiler_threshold_unitAdjusted(v_o_1161_);
lean_dec_ref(v_o_1161_);
v_r_1163_ = lean_box_float(v_res_1162_);
return v_r_1163_;
}
}
static lean_object* _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0(void){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_instMonadExceptOfEIO___redArg();
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg(){
_start:
{
lean_object* v___x_1166_; 
v___x_1166_ = lean_obj_once(&l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0, &l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once, _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg___boxed(lean_object* v___dummy_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_instMonadAlwaysExceptEIO___redArg();
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO(lean_object* v_00_u03b5_1169_){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = lean_obj_once(&l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0, &l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once, _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT___redArg(lean_object* v_inst_1171_, lean_object* v_always_1172_){
_start:
{
lean_object* v___f_1173_; lean_object* v___f_1174_; lean_object* v___x_1175_; 
lean_inc_ref(v_always_1172_);
v___f_1173_ = lean_alloc_closure((void*)(l_StateT_instMonadExceptOf___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1173_, 0, v_always_1172_);
lean_closure_set(v___f_1173_, 1, v_inst_1171_);
v___f_1174_ = lean_alloc_closure((void*)(l_StateT_instMonadExceptOf___redArg___lam__3), 5, 1);
lean_closure_set(v___f_1174_, 0, v_always_1172_);
v___x_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___f_1173_);
lean_ctor_set(v___x_1175_, 1, v___f_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT(lean_object* v_m_1176_, lean_object* v_inst_1177_, lean_object* v_00_u03b5_1178_, lean_object* v_00_u03c3_1179_, lean_object* v_always_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Lean_instMonadAlwaysExceptStateT___redArg(v_inst_1177_, v_always_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(lean_object* v_always_1182_){
_start:
{
lean_object* v___f_1183_; lean_object* v___f_1184_; lean_object* v___x_1185_; 
lean_inc_ref(v_always_1182_);
v___f_1183_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1183_, 0, v_always_1182_);
v___f_1184_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1184_, 0, v_always_1182_);
v___x_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___f_1183_);
lean_ctor_set(v___x_1185_, 1, v___f_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27(lean_object* v_m_1186_, lean_object* v_00_u03b5_1187_, lean_object* v_00_u03c9_1188_, lean_object* v_00_u03c3_1189_, lean_object* v_always_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v_always_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT___redArg(lean_object* v_always_1192_){
_start:
{
lean_object* v___f_1193_; lean_object* v___f_1194_; lean_object* v___x_1195_; 
lean_inc_ref(v_always_1192_);
v___f_1193_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1193_, 0, v_always_1192_);
v___f_1194_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1194_, 0, v_always_1192_);
v___x_1195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___f_1193_);
lean_ctor_set(v___x_1195_, 1, v___f_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT(lean_object* v_m_1196_, lean_object* v_00_u03b5_1197_, lean_object* v_00_u03c1_1198_, lean_object* v_always_1199_){
_start:
{
lean_object* v___x_1200_; 
v___x_1200_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v_always_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT___redArg(lean_object* v_always_1201_, lean_object* v_inst_1202_, lean_object* v_inst_1203_, lean_object* v_inst_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_1202_, v_inst_1203_, v_inst_1204_, v_always_1201_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT(lean_object* v_00_u03b1_1206_, lean_object* v_m_1207_, lean_object* v_00_u03b5_1208_, lean_object* v_00_u03c9_1209_, lean_object* v_00_u03b2_1210_, lean_object* v_always_1211_, lean_object* v_inst_1212_, lean_object* v_inst_1213_, lean_object* v_inst_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_1212_, v_inst_1213_, v_inst_1214_, v_always_1211_);
return v___x_1215_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultBool___redArg___lam__0(lean_object* v_x_1222_){
_start:
{
if (lean_ptr_tag(v_x_1222_) == 0)
{
uint8_t v___x_1223_; 
v___x_1223_ = 2;
return v___x_1223_;
}
else
{
lean_object* v_a_1224_; uint8_t v___x_1225_; 
v_a_1224_ = lean_ctor_get(v_x_1222_, 0);
v___x_1225_ = lean_unbox(v_a_1224_);
if (v___x_1225_ == 0)
{
uint8_t v___x_1226_; 
v___x_1226_ = 1;
return v___x_1226_;
}
else
{
uint8_t v___x_1227_; 
v___x_1227_ = 0;
return v___x_1227_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed(lean_object* v_x_1228_){
_start:
{
uint8_t v_res_1229_; lean_object* v_r_1230_; 
v_res_1229_ = l_Lean_instExceptToTraceResultBool___redArg___lam__0(v_x_1228_);
lean_dec_ref(v_x_1228_);
v_r_1230_ = lean_box(v_res_1229_);
return v_r_1230_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg(){
_start:
{
lean_object* v___f_1233_; 
v___f_1233_ = ((lean_object*)(l_Lean_instExceptToTraceResultBool___redArg___closed__0));
return v___f_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___boxed(lean_object* v___dummy_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Lean_instExceptToTraceResultBool___redArg();
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool(lean_object* v_00_u03b5_1236_){
_start:
{
lean_object* v___f_1237_; 
v___f_1237_ = ((lean_object*)(l_Lean_instExceptToTraceResultBool___redArg___closed__0));
return v___f_1237_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultOption___redArg___lam__0(lean_object* v_x_1238_){
_start:
{
if (lean_ptr_tag(v_x_1238_) == 0)
{
uint8_t v___x_1239_; 
v___x_1239_ = 2;
return v___x_1239_;
}
else
{
lean_object* v_a_1240_; 
v_a_1240_ = lean_ctor_get(v_x_1238_, 0);
if (!lean_is_scalar(v_a_1240_))
{
uint8_t v___x_1242_; 
v___x_1242_ = 0;
return v___x_1242_;
}
else
{
uint8_t v___x_1241_; 
v___x_1241_ = 1;
return v___x_1241_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___lam__0___boxed(lean_object* v_x_1243_){
_start:
{
uint8_t v_res_1244_; lean_object* v_r_1245_; 
v_res_1244_ = l_Lean_instExceptToTraceResultOption___redArg___lam__0(v_x_1243_);
lean_dec_ref(v_x_1243_);
v_r_1245_ = lean_box(v_res_1244_);
return v_r_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg(){
_start:
{
lean_object* v___f_1248_; 
v___f_1248_ = ((lean_object*)(l_Lean_instExceptToTraceResultOption___redArg___closed__0));
return v___f_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___boxed(lean_object* v___dummy_1249_){
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l_Lean_instExceptToTraceResultOption___redArg();
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption(lean_object* v_00_u03b1_1251_, lean_object* v_00_u03b5_1252_){
_start:
{
lean_object* v___f_1253_; 
v___f_1253_ = ((lean_object*)(l_Lean_instExceptToTraceResultOption___redArg___closed__0));
return v___f_1253_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultExpr___redArg___lam__0(lean_object* v_x_1254_){
_start:
{
if (lean_ptr_tag(v_x_1254_) == 0)
{
uint8_t v___x_1255_; 
v___x_1255_ = 2;
return v___x_1255_;
}
else
{
lean_object* v_a_1256_; uint8_t v___x_1257_; 
v_a_1256_ = lean_ctor_get(v_x_1254_, 0);
v___x_1257_ = l_Lean_Expr_hasSyntheticSorry(v_a_1256_);
if (v___x_1257_ == 0)
{
uint8_t v___x_1258_; 
v___x_1258_ = 0;
return v___x_1258_;
}
else
{
uint8_t v___x_1259_; 
v___x_1259_ = 1;
return v___x_1259_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed(lean_object* v_x_1260_){
_start:
{
uint8_t v_res_1261_; lean_object* v_r_1262_; 
v_res_1261_ = l_Lean_instExceptToTraceResultExpr___redArg___lam__0(v_x_1260_);
lean_dec_ref(v_x_1260_);
v_r_1262_ = lean_box(v_res_1261_);
return v_r_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg(){
_start:
{
lean_object* v___f_1265_; 
v___f_1265_ = ((lean_object*)(l_Lean_instExceptToTraceResultExpr___redArg___closed__0));
return v___f_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___boxed(lean_object* v___dummy_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_instExceptToTraceResultExpr___redArg();
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr(lean_object* v_00_u03b5_1268_){
_start:
{
lean_object* v___f_1269_; 
v___f_1269_ = ((lean_object*)(l_Lean_instExceptToTraceResultExpr___redArg___closed__0));
return v___f_1269_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResult___redArg___lam__0(lean_object* v_x_1270_){
_start:
{
if (lean_ptr_tag(v_x_1270_) == 0)
{
uint8_t v___x_1271_; 
v___x_1271_ = 2;
return v___x_1271_;
}
else
{
uint8_t v___x_1272_; 
v___x_1272_ = 0;
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___lam__0___boxed(lean_object* v_x_1273_){
_start:
{
uint8_t v_res_1274_; lean_object* v_r_1275_; 
v_res_1274_ = l_Lean_instExceptToTraceResult___redArg___lam__0(v_x_1273_);
lean_dec_ref(v_x_1273_);
v_r_1275_ = lean_box(v_res_1274_);
return v_r_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg(){
_start:
{
lean_object* v___f_1278_; 
v___f_1278_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
return v___f_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___boxed(lean_object* v___dummy_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l_Lean_instExceptToTraceResult___redArg();
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult(lean_object* v_00_u03b1_1281_, lean_object* v_00_u03b5_1282_){
_start:
{
lean_object* v___f_1283_; 
v___f_1283_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
return v___f_1283_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___redArg(lean_object* v_inst_1284_, lean_object* v_e_1285_){
_start:
{
lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1286_ = lean_apply_1(v_inst_1284_, v_e_1285_);
v___x_1287_ = lean_unbox(v___x_1286_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___redArg___boxed(lean_object* v_inst_1288_, lean_object* v_e_1289_){
_start:
{
uint8_t v_res_1290_; lean_object* v_r_1291_; 
v_res_1290_ = l_Lean_Except_toTraceResult___redArg(v_inst_1288_, v_e_1289_);
v_r_1291_ = lean_box(v_res_1290_);
return v_r_1291_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult(lean_object* v_00_u03b1_1292_, lean_object* v_00_u03b5_1293_, lean_object* v_inst_1294_, lean_object* v_e_1295_){
_start:
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_apply_1(v_inst_1294_, v_e_1295_);
v___x_1297_ = lean_unbox(v___x_1296_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___boxed(lean_object* v_00_u03b1_1298_, lean_object* v_00_u03b5_1299_, lean_object* v_inst_1300_, lean_object* v_e_1301_){
_start:
{
uint8_t v_res_1302_; lean_object* v_r_1303_; 
v_res_1302_ = l_Lean_Except_toTraceResult(v_00_u03b1_1298_, v_00_u03b5_1299_, v_inst_1300_, v_e_1301_);
v_r_1303_ = lean_box(v_res_1302_);
return v_r_1303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0(lean_object* v_oldTraces_1304_, lean_object* v_s_1305_){
_start:
{
uint64_t v_tid_1306_; lean_object* v_traces_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1315_; 
v_tid_1306_ = lean_ctor_get_uint64(v_s_1305_, sizeof(void*)*1);
v_traces_1307_ = lean_ctor_get(v_s_1305_, 0);
v_isSharedCheck_1315_ = !lean_is_exclusive(v_s_1305_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1309_ = v_s_1305_;
v_isShared_1310_ = v_isSharedCheck_1315_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_traces_1307_);
lean_dec(v_s_1305_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1315_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1311_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1304_, v_traces_1307_);
lean_dec_ref(v_traces_1307_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v___x_1311_);
v___x_1313_ = v___x_1309_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___x_1311_);
lean_ctor_set_uint64(v_reuseFailAlloc_1314_, sizeof(void*)*1, v_tid_1306_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1317_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__0));
v___x_1318_ = l_Lean_stringToMessageData(v___x_1317_);
return v___x_1318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(lean_object* v_toPure_1319_, lean_object* v_x_1320_){
_start:
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1);
v___x_1322_ = lean_apply_2(v_toPure_1319_, lean_box(0), v___x_1321_);
return v___x_1322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed(lean_object* v_toPure_1323_, lean_object* v_x_1324_){
_start:
{
lean_object* v_res_1325_; 
v_res_1325_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(v_toPure_1323_, v_x_1324_);
lean_dec(v_x_1324_);
return v_res_1325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2(lean_object* v_inst_1326_, lean_object* v___x_1327_, lean_object* v_fst_1328_, lean_object* v_____r_1329_){
_start:
{
lean_object* v___x_1330_; 
v___x_1330_ = l_MonadExcept_ofExcept___redArg(v_inst_1326_, v___x_1327_, v_fst_1328_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(lean_object* v_inst_1331_, lean_object* v_inst_1332_, lean_object* v_inst_1333_, lean_object* v_inst_1334_, lean_object* v_oldTraces_1335_, lean_object* v_ref_1336_, lean_object* v_toBind_1337_, lean_object* v___f_1338_, lean_object* v_inst_1339_, lean_object* v_fst_1340_, lean_object* v_cls_1341_, uint8_t v_collapsed_1342_, lean_object* v_tag_1343_, lean_object* v___x_1344_, double v_fst_1345_, double v_snd_1346_, lean_object* v_m_1347_){
_start:
{
lean_object* v_data_1349_; lean_object* v_result_1352_; lean_object* v___x_1353_; double v___x_1354_; lean_object* v_data_1355_; uint8_t v___x_1356_; 
v_result_1352_ = lean_apply_1(v_inst_1339_, v_fst_1340_);
v___x_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1353_, 0, v_result_1352_);
v___x_1354_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1343_);
lean_inc_ref(v___x_1353_);
lean_inc(v_cls_1341_);
v_data_1355_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1355_, 0, v_cls_1341_);
lean_ctor_set(v_data_1355_, 1, v___x_1353_);
lean_ctor_set(v_data_1355_, 2, v_tag_1343_);
lean_ctor_set_float(v_data_1355_, sizeof(void*)*3, v___x_1354_);
lean_ctor_set_float(v_data_1355_, sizeof(void*)*3 + 8, v___x_1354_);
lean_ctor_set_uint8(v_data_1355_, sizeof(void*)*3 + 16, v_collapsed_1342_);
v___x_1356_ = lean_unbox(v___x_1344_);
if (v___x_1356_ == 0)
{
lean_dec_ref_known(v___x_1353_, 1);
lean_dec_ref(v_tag_1343_);
lean_dec(v_cls_1341_);
v_data_1349_ = v_data_1355_;
goto v___jp_1348_;
}
else
{
lean_object* v_data_1357_; 
lean_dec_ref_known(v_data_1355_, 3);
v_data_1357_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1357_, 0, v_cls_1341_);
lean_ctor_set(v_data_1357_, 1, v___x_1353_);
lean_ctor_set(v_data_1357_, 2, v_tag_1343_);
lean_ctor_set_float(v_data_1357_, sizeof(void*)*3, v_fst_1345_);
lean_ctor_set_float(v_data_1357_, sizeof(void*)*3 + 8, v_snd_1346_);
lean_ctor_set_uint8(v_data_1357_, sizeof(void*)*3 + 16, v_collapsed_1342_);
v_data_1349_ = v_data_1357_;
goto v___jp_1348_;
}
v___jp_1348_:
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1350_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_1331_, v_inst_1332_, v_inst_1333_, v_inst_1334_, v_oldTraces_1335_, v_data_1349_, v_ref_1336_, v_m_1347_);
v___x_1351_ = lean_apply_4(v_toBind_1337_, lean_box(0), lean_box(0), v___x_1350_, v___f_1338_);
return v___x_1351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_inst_1358_ = _args[0];
lean_object* v_inst_1359_ = _args[1];
lean_object* v_inst_1360_ = _args[2];
lean_object* v_inst_1361_ = _args[3];
lean_object* v_oldTraces_1362_ = _args[4];
lean_object* v_ref_1363_ = _args[5];
lean_object* v_toBind_1364_ = _args[6];
lean_object* v___f_1365_ = _args[7];
lean_object* v_inst_1366_ = _args[8];
lean_object* v_fst_1367_ = _args[9];
lean_object* v_cls_1368_ = _args[10];
lean_object* v_collapsed_1369_ = _args[11];
lean_object* v_tag_1370_ = _args[12];
lean_object* v___x_1371_ = _args[13];
lean_object* v_fst_1372_ = _args[14];
lean_object* v_snd_1373_ = _args[15];
lean_object* v_m_1374_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1375_; double v_fst_446__boxed_1376_; double v_snd_447__boxed_1377_; lean_object* v_res_1378_; 
v_collapsed_boxed_1375_ = lean_unbox(v_collapsed_1369_);
v_fst_446__boxed_1376_ = lean_unbox_float(v_fst_1372_);
lean_dec_ref(v_fst_1372_);
v_snd_447__boxed_1377_ = lean_unbox_float(v_snd_1373_);
lean_dec_ref(v_snd_1373_);
v_res_1378_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(v_inst_1358_, v_inst_1359_, v_inst_1360_, v_inst_1361_, v_oldTraces_1362_, v_ref_1363_, v_toBind_1364_, v___f_1365_, v_inst_1366_, v_fst_1367_, v_cls_1368_, v_collapsed_boxed_1375_, v_tag_1370_, v___x_1371_, v_fst_446__boxed_1376_, v_snd_447__boxed_1377_, v_m_1374_);
lean_dec(v___x_1371_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(lean_object* v_always_1379_, lean_object* v_inst_1380_, lean_object* v_inst_1381_, lean_object* v_inst_1382_, lean_object* v_inst_1383_, lean_object* v_oldTraces_1384_, lean_object* v_toBind_1385_, lean_object* v___f_1386_, lean_object* v_inst_1387_, lean_object* v_fst_1388_, lean_object* v_cls_1389_, uint8_t v_collapsed_1390_, lean_object* v_tag_1391_, lean_object* v___x_1392_, double v_fst_1393_, double v_snd_1394_, lean_object* v_msg_1395_, lean_object* v___f_1396_, lean_object* v_ref_1397_){
_start:
{
lean_object* v_tryCatch_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___f_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v_tryCatch_1398_ = lean_ctor_get(v_always_1379_, 1);
lean_inc(v_tryCatch_1398_);
lean_dec_ref(v_always_1379_);
v___x_1399_ = lean_box(v_collapsed_1390_);
v___x_1400_ = lean_box_float(v_fst_1393_);
v___x_1401_ = lean_box_float(v_snd_1394_);
lean_inc_ref(v_fst_1388_);
lean_inc(v_toBind_1385_);
v___f_1402_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed), 17, 16);
lean_closure_set(v___f_1402_, 0, v_inst_1380_);
lean_closure_set(v___f_1402_, 1, v_inst_1381_);
lean_closure_set(v___f_1402_, 2, v_inst_1382_);
lean_closure_set(v___f_1402_, 3, v_inst_1383_);
lean_closure_set(v___f_1402_, 4, v_oldTraces_1384_);
lean_closure_set(v___f_1402_, 5, v_ref_1397_);
lean_closure_set(v___f_1402_, 6, v_toBind_1385_);
lean_closure_set(v___f_1402_, 7, v___f_1386_);
lean_closure_set(v___f_1402_, 8, v_inst_1387_);
lean_closure_set(v___f_1402_, 9, v_fst_1388_);
lean_closure_set(v___f_1402_, 10, v_cls_1389_);
lean_closure_set(v___f_1402_, 11, v___x_1399_);
lean_closure_set(v___f_1402_, 12, v_tag_1391_);
lean_closure_set(v___f_1402_, 13, v___x_1392_);
lean_closure_set(v___f_1402_, 14, v___x_1400_);
lean_closure_set(v___f_1402_, 15, v___x_1401_);
v___x_1403_ = lean_apply_1(v_msg_1395_, v_fst_1388_);
v___x_1404_ = lean_apply_3(v_tryCatch_1398_, lean_box(0), v___x_1403_, v___f_1396_);
v___x_1405_ = lean_apply_4(v_toBind_1385_, lean_box(0), lean_box(0), v___x_1404_, v___f_1402_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_always_1406_ = _args[0];
lean_object* v_inst_1407_ = _args[1];
lean_object* v_inst_1408_ = _args[2];
lean_object* v_inst_1409_ = _args[3];
lean_object* v_inst_1410_ = _args[4];
lean_object* v_oldTraces_1411_ = _args[5];
lean_object* v_toBind_1412_ = _args[6];
lean_object* v___f_1413_ = _args[7];
lean_object* v_inst_1414_ = _args[8];
lean_object* v_fst_1415_ = _args[9];
lean_object* v_cls_1416_ = _args[10];
lean_object* v_collapsed_1417_ = _args[11];
lean_object* v_tag_1418_ = _args[12];
lean_object* v___x_1419_ = _args[13];
lean_object* v_fst_1420_ = _args[14];
lean_object* v_snd_1421_ = _args[15];
lean_object* v_msg_1422_ = _args[16];
lean_object* v___f_1423_ = _args[17];
lean_object* v_ref_1424_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_1425_; double v_fst_488__boxed_1426_; double v_snd_489__boxed_1427_; lean_object* v_res_1428_; 
v_collapsed_boxed_1425_ = lean_unbox(v_collapsed_1417_);
v_fst_488__boxed_1426_ = lean_unbox_float(v_fst_1420_);
lean_dec_ref(v_fst_1420_);
v_snd_489__boxed_1427_ = lean_unbox_float(v_snd_1421_);
lean_dec_ref(v_snd_1421_);
v_res_1428_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(v_always_1406_, v_inst_1407_, v_inst_1408_, v_inst_1409_, v_inst_1410_, v_oldTraces_1411_, v_toBind_1412_, v___f_1413_, v_inst_1414_, v_fst_1415_, v_cls_1416_, v_collapsed_boxed_1425_, v_tag_1418_, v___x_1419_, v_fst_488__boxed_1426_, v_snd_489__boxed_1427_, v_msg_1422_, v___f_1423_, v_ref_1424_);
return v_res_1428_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(lean_object* v_inst_1429_, lean_object* v_inst_1430_, lean_object* v_inst_1431_, lean_object* v_inst_1432_, lean_object* v_always_1433_, lean_object* v_inst_1434_, lean_object* v_cls_1435_, uint8_t v_collapsed_1436_, lean_object* v_tag_1437_, lean_object* v_opts_1438_, uint8_t v_clsEnabled_1439_, lean_object* v_oldTraces_1440_, lean_object* v_msg_1441_, lean_object* v_resStartStop_1442_){
_start:
{
lean_object* v___x_1443_; lean_object* v_toApplicative_1444_; lean_object* v_toBind_1445_; lean_object* v___x_1446_; lean_object* v_snd_1447_; lean_object* v_toPure_1448_; lean_object* v_fst_1449_; lean_object* v_fst_1450_; lean_object* v_snd_1451_; lean_object* v___f_1452_; lean_object* v___f_1453_; lean_object* v___f_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___f_1458_; uint8_t v___y_1463_; double v___y_1468_; uint8_t v___x_1473_; 
v___x_1443_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1444_ = lean_ctor_get(v_inst_1429_, 0);
v_toBind_1445_ = lean_ctor_get(v_inst_1429_, 1);
lean_inc_n(v_toBind_1445_, 2);
lean_inc_ref(v_always_1433_);
v___x_1446_ = l_instMonadExceptOfMonadExceptOf___redArg(v_always_1433_);
v_snd_1447_ = lean_ctor_get(v_resStartStop_1442_, 1);
lean_inc(v_snd_1447_);
v_toPure_1448_ = lean_ctor_get(v_toApplicative_1444_, 1);
v_fst_1449_ = lean_ctor_get(v_resStartStop_1442_, 0);
lean_inc_n(v_fst_1449_, 2);
lean_dec_ref(v_resStartStop_1442_);
v_fst_1450_ = lean_ctor_get(v_snd_1447_, 0);
lean_inc_n(v_fst_1450_, 2);
v_snd_1451_ = lean_ctor_get(v_snd_1447_, 1);
lean_inc_n(v_snd_1451_, 2);
lean_dec(v_snd_1447_);
lean_inc_ref(v_oldTraces_1440_);
v___f_1452_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1452_, 0, v_oldTraces_1440_);
lean_inc(v_toPure_1448_);
v___f_1453_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1453_, 0, v_toPure_1448_);
lean_inc_ref(v_inst_1429_);
v___f_1454_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1454_, 0, v_inst_1429_);
lean_closure_set(v___f_1454_, 1, v___x_1446_);
lean_closure_set(v___f_1454_, 2, v_fst_1449_);
v___x_1455_ = l_Lean_trace_profiler;
v___x_1456_ = l_Lean_Option_get___redArg(v___x_1443_, v_opts_1438_, v___x_1455_);
v___x_1457_ = lean_box(v_collapsed_1436_);
lean_inc(v___x_1456_);
lean_inc_ref(v___f_1454_);
lean_inc_ref(v_inst_1431_);
lean_inc_ref(v_inst_1430_);
v___f_1458_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed), 19, 18);
lean_closure_set(v___f_1458_, 0, v_always_1433_);
lean_closure_set(v___f_1458_, 1, v_inst_1429_);
lean_closure_set(v___f_1458_, 2, v_inst_1430_);
lean_closure_set(v___f_1458_, 3, v_inst_1431_);
lean_closure_set(v___f_1458_, 4, v_inst_1432_);
lean_closure_set(v___f_1458_, 5, v_oldTraces_1440_);
lean_closure_set(v___f_1458_, 6, v_toBind_1445_);
lean_closure_set(v___f_1458_, 7, v___f_1454_);
lean_closure_set(v___f_1458_, 8, v_inst_1434_);
lean_closure_set(v___f_1458_, 9, v_fst_1449_);
lean_closure_set(v___f_1458_, 10, v_cls_1435_);
lean_closure_set(v___f_1458_, 11, v___x_1457_);
lean_closure_set(v___f_1458_, 12, v_tag_1437_);
lean_closure_set(v___f_1458_, 13, v___x_1456_);
lean_closure_set(v___f_1458_, 14, v_fst_1450_);
lean_closure_set(v___f_1458_, 15, v_snd_1451_);
lean_closure_set(v___f_1458_, 16, v_msg_1441_);
lean_closure_set(v___f_1458_, 17, v___f_1453_);
v___x_1473_ = lean_unbox(v___x_1456_);
if (v___x_1473_ == 0)
{
uint8_t v___x_1474_; 
lean_dec(v_snd_1451_);
lean_dec(v_fst_1450_);
v___x_1474_ = lean_unbox(v___x_1456_);
lean_dec(v___x_1456_);
v___y_1463_ = v___x_1474_;
goto v___jp_1462_;
}
else
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
lean_dec(v___x_1456_);
v___x_1475_ = l_Lean_KVMap_instValueNat;
v___x_1476_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1477_ = l_Lean_Option_get___redArg(v___x_1443_, v_opts_1438_, v___x_1476_);
v___x_1478_ = lean_unbox(v___x_1477_);
lean_dec(v___x_1477_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; lean_object* v___x_1480_; double v___x_1481_; double v___x_1482_; double v___x_1483_; 
v___x_1479_ = l_Lean_trace_profiler_threshold;
v___x_1480_ = l_Lean_Option_get___redArg(v___x_1475_, v_opts_1438_, v___x_1479_);
v___x_1481_ = lean_float_of_nat(v___x_1480_);
lean_dec(v___x_1480_);
v___x_1482_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1483_ = lean_float_div(v___x_1481_, v___x_1482_);
v___y_1468_ = v___x_1483_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1484_; lean_object* v___x_1485_; double v___x_1486_; 
v___x_1484_ = l_Lean_trace_profiler_threshold;
v___x_1485_ = l_Lean_Option_get___redArg(v___x_1475_, v_opts_1438_, v___x_1484_);
v___x_1486_ = lean_float_of_nat(v___x_1485_);
lean_dec(v___x_1485_);
v___y_1468_ = v___x_1486_;
goto v___jp_1467_;
}
}
v___jp_1459_:
{
lean_object* v_getRef_1460_; lean_object* v___x_1461_; 
v_getRef_1460_ = lean_ctor_get(v_inst_1431_, 0);
lean_inc(v_getRef_1460_);
lean_dec_ref(v_inst_1431_);
v___x_1461_ = lean_apply_4(v_toBind_1445_, lean_box(0), lean_box(0), v_getRef_1460_, v___f_1458_);
return v___x_1461_;
}
v___jp_1462_:
{
if (v_clsEnabled_1439_ == 0)
{
if (v___y_1463_ == 0)
{
lean_object* v_modifyTraceState_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
lean_dec_ref(v___f_1458_);
lean_dec_ref(v_inst_1431_);
v_modifyTraceState_1464_ = lean_ctor_get(v_inst_1430_, 0);
lean_inc(v_modifyTraceState_1464_);
lean_dec_ref(v_inst_1430_);
v___x_1465_ = lean_apply_1(v_modifyTraceState_1464_, v___f_1452_);
v___x_1466_ = lean_apply_4(v_toBind_1445_, lean_box(0), lean_box(0), v___x_1465_, v___f_1454_);
return v___x_1466_;
}
else
{
lean_dec_ref(v___f_1454_);
lean_dec_ref(v___f_1452_);
lean_dec_ref(v_inst_1430_);
goto v___jp_1459_;
}
}
else
{
lean_dec_ref(v___f_1454_);
lean_dec_ref(v___f_1452_);
lean_dec_ref(v_inst_1430_);
goto v___jp_1459_;
}
}
v___jp_1467_:
{
double v___x_1469_; double v___x_1470_; double v___x_1471_; uint8_t v___x_1472_; 
v___x_1469_ = lean_unbox_float(v_snd_1451_);
lean_dec(v_snd_1451_);
v___x_1470_ = lean_unbox_float(v_fst_1450_);
lean_dec(v_fst_1450_);
v___x_1471_ = lean_float_sub(v___x_1469_, v___x_1470_);
v___x_1472_ = lean_float_decLt(v___y_1468_, v___x_1471_);
v___y_1463_ = v___x_1472_;
goto v___jp_1462_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___boxed(lean_object* v_inst_1487_, lean_object* v_inst_1488_, lean_object* v_inst_1489_, lean_object* v_inst_1490_, lean_object* v_always_1491_, lean_object* v_inst_1492_, lean_object* v_cls_1493_, lean_object* v_collapsed_1494_, lean_object* v_tag_1495_, lean_object* v_opts_1496_, lean_object* v_clsEnabled_1497_, lean_object* v_oldTraces_1498_, lean_object* v_msg_1499_, lean_object* v_resStartStop_1500_){
_start:
{
uint8_t v_collapsed_boxed_1501_; uint8_t v_clsEnabled_boxed_1502_; lean_object* v_res_1503_; 
v_collapsed_boxed_1501_ = lean_unbox(v_collapsed_1494_);
v_clsEnabled_boxed_1502_ = lean_unbox(v_clsEnabled_1497_);
v_res_1503_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1487_, v_inst_1488_, v_inst_1489_, v_inst_1490_, v_always_1491_, v_inst_1492_, v_cls_1493_, v_collapsed_boxed_1501_, v_tag_1495_, v_opts_1496_, v_clsEnabled_boxed_1502_, v_oldTraces_1498_, v_msg_1499_, v_resStartStop_1500_);
lean_dec_ref(v_opts_1496_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_object* v_00_u03b1_1504_, lean_object* v_m_1505_, lean_object* v_inst_1506_, lean_object* v_inst_1507_, lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_00_u03b5_1510_, lean_object* v_always_1511_, lean_object* v_inst_1512_, lean_object* v_cls_1513_, uint8_t v_collapsed_1514_, lean_object* v_tag_1515_, lean_object* v_opts_1516_, uint8_t v_clsEnabled_1517_, lean_object* v_oldTraces_1518_, lean_object* v_msg_1519_, lean_object* v_resStartStop_1520_){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1506_, v_inst_1507_, v_inst_1508_, v_inst_1509_, v_always_1511_, v_inst_1512_, v_cls_1513_, v_collapsed_1514_, v_tag_1515_, v_opts_1516_, v_clsEnabled_1517_, v_oldTraces_1518_, v_msg_1519_, v_resStartStop_1520_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___boxed(lean_object** _args){
lean_object* v_00_u03b1_1522_ = _args[0];
lean_object* v_m_1523_ = _args[1];
lean_object* v_inst_1524_ = _args[2];
lean_object* v_inst_1525_ = _args[3];
lean_object* v_inst_1526_ = _args[4];
lean_object* v_inst_1527_ = _args[5];
lean_object* v_00_u03b5_1528_ = _args[6];
lean_object* v_always_1529_ = _args[7];
lean_object* v_inst_1530_ = _args[8];
lean_object* v_cls_1531_ = _args[9];
lean_object* v_collapsed_1532_ = _args[10];
lean_object* v_tag_1533_ = _args[11];
lean_object* v_opts_1534_ = _args[12];
lean_object* v_clsEnabled_1535_ = _args[13];
lean_object* v_oldTraces_1536_ = _args[14];
lean_object* v_msg_1537_ = _args[15];
lean_object* v_resStartStop_1538_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1539_; uint8_t v_clsEnabled_boxed_1540_; lean_object* v_res_1541_; 
v_collapsed_boxed_1539_ = lean_unbox(v_collapsed_1532_);
v_clsEnabled_boxed_1540_ = lean_unbox(v_clsEnabled_1535_);
v_res_1541_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(v_00_u03b1_1522_, v_m_1523_, v_inst_1524_, v_inst_1525_, v_inst_1526_, v_inst_1527_, v_00_u03b5_1528_, v_always_1529_, v_inst_1530_, v_cls_1531_, v_collapsed_boxed_1539_, v_tag_1533_, v_opts_1534_, v_clsEnabled_boxed_1540_, v_oldTraces_1536_, v_msg_1537_, v_resStartStop_1538_);
lean_dec_ref(v_opts_1534_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0(lean_object* v_inst_1542_, lean_object* v_inst_1543_, lean_object* v_inst_1544_, lean_object* v_inst_1545_, lean_object* v_always_1546_, lean_object* v_inst_1547_, lean_object* v_cls_1548_, uint8_t v_collapsed_1549_, lean_object* v_tag_1550_, lean_object* v_opts_1551_, uint8_t v_clsEnabled_1552_, lean_object* v_oldTraces_1553_, lean_object* v_msg_1554_, lean_object* v_resStartStop_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1542_, v_inst_1543_, v_inst_1544_, v_inst_1545_, v_always_1546_, v_inst_1547_, v_cls_1548_, v_collapsed_1549_, v_tag_1550_, v_opts_1551_, v_clsEnabled_1552_, v_oldTraces_1553_, v_msg_1554_, v_resStartStop_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0___boxed(lean_object* v_inst_1557_, lean_object* v_inst_1558_, lean_object* v_inst_1559_, lean_object* v_inst_1560_, lean_object* v_always_1561_, lean_object* v_inst_1562_, lean_object* v_cls_1563_, lean_object* v_collapsed_1564_, lean_object* v_tag_1565_, lean_object* v_opts_1566_, lean_object* v_clsEnabled_1567_, lean_object* v_oldTraces_1568_, lean_object* v_msg_1569_, lean_object* v_resStartStop_1570_){
_start:
{
uint8_t v_collapsed_boxed_1571_; uint8_t v_clsEnabled_boxed_1572_; lean_object* v_res_1573_; 
v_collapsed_boxed_1571_ = lean_unbox(v_collapsed_1564_);
v_clsEnabled_boxed_1572_ = lean_unbox(v_clsEnabled_1567_);
v_res_1573_ = l_Lean_withTraceNode___redArg___lam__0(v_inst_1557_, v_inst_1558_, v_inst_1559_, v_inst_1560_, v_always_1561_, v_inst_1562_, v_cls_1563_, v_collapsed_boxed_1571_, v_tag_1565_, v_opts_1566_, v_clsEnabled_boxed_1572_, v_oldTraces_1568_, v_msg_1569_, v_resStartStop_1570_);
lean_dec_ref(v_opts_1566_);
return v_res_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__1(lean_object* v_toPure_1574_, lean_object* v_ex_1575_){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1576_, 0, v_ex_1575_);
v___x_1577_ = lean_apply_2(v_toPure_1574_, lean_box(0), v___x_1576_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__2(lean_object* v_toPure_1578_, lean_object* v_a_1579_){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1580_, 0, v_a_1579_);
v___x_1581_ = lean_apply_2(v_toPure_1578_, lean_box(0), v___x_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3(lean_object* v_start_1582_, lean_object* v_a_1583_, lean_object* v_toPure_1584_, lean_object* v_stop_1585_){
_start:
{
double v___x_1586_; double v___x_1587_; double v___x_1588_; double v___x_1589_; double v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1586_ = lean_float_of_nat(v_start_1582_);
v___x_1587_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1588_ = lean_float_div(v___x_1586_, v___x_1587_);
v___x_1589_ = lean_float_of_nat(v_stop_1585_);
v___x_1590_ = lean_float_div(v___x_1589_, v___x_1587_);
v___x_1591_ = lean_box_float(v___x_1588_);
v___x_1592_ = lean_box_float(v___x_1590_);
v___x_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1591_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1594_, 0, v_a_1583_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
v___x_1595_ = lean_apply_2(v_toPure_1584_, lean_box(0), v___x_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3___boxed(lean_object* v_start_1596_, lean_object* v_a_1597_, lean_object* v_toPure_1598_, lean_object* v_stop_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Lean_withTraceNode___redArg___lam__3(v_start_1596_, v_a_1597_, v_toPure_1598_, v_stop_1599_);
lean_dec(v_stop_1599_);
lean_dec(v_start_1596_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__4(lean_object* v_start_1601_, lean_object* v_toPure_1602_, lean_object* v_toBind_1603_, lean_object* v___x_1604_, lean_object* v_a_1605_){
_start:
{
lean_object* v___f_1606_; lean_object* v___x_1607_; 
v___f_1606_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1606_, 0, v_start_1601_);
lean_closure_set(v___f_1606_, 1, v_a_1605_);
lean_closure_set(v___f_1606_, 2, v_toPure_1602_);
v___x_1607_ = lean_apply_4(v_toBind_1603_, lean_box(0), lean_box(0), v___x_1604_, v___f_1606_);
return v___x_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__5(lean_object* v_toPure_1608_, lean_object* v_toBind_1609_, lean_object* v___x_1610_, lean_object* v___x_1611_, lean_object* v_start_1612_){
_start:
{
lean_object* v___f_1613_; lean_object* v___x_1614_; 
lean_inc(v_toBind_1609_);
v___f_1613_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1613_, 0, v_start_1612_);
lean_closure_set(v___f_1613_, 1, v_toPure_1608_);
lean_closure_set(v___f_1613_, 2, v_toBind_1609_);
lean_closure_set(v___f_1613_, 3, v___x_1610_);
v___x_1614_ = lean_apply_4(v_toBind_1609_, lean_box(0), lean_box(0), v___x_1611_, v___f_1613_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6(lean_object* v_start_1615_, lean_object* v_a_1616_, lean_object* v_toPure_1617_, lean_object* v_stop_1618_){
_start:
{
double v___x_1619_; double v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1619_ = lean_float_of_nat(v_start_1615_);
v___x_1620_ = lean_float_of_nat(v_stop_1618_);
v___x_1621_ = lean_box_float(v___x_1619_);
v___x_1622_ = lean_box_float(v___x_1620_);
v___x_1623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1621_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
v___x_1624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1624_, 0, v_a_1616_);
lean_ctor_set(v___x_1624_, 1, v___x_1623_);
v___x_1625_ = lean_apply_2(v_toPure_1617_, lean_box(0), v___x_1624_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6___boxed(lean_object* v_start_1626_, lean_object* v_a_1627_, lean_object* v_toPure_1628_, lean_object* v_stop_1629_){
_start:
{
lean_object* v_res_1630_; 
v_res_1630_ = l_Lean_withTraceNode___redArg___lam__6(v_start_1626_, v_a_1627_, v_toPure_1628_, v_stop_1629_);
lean_dec(v_stop_1629_);
lean_dec(v_start_1626_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__7(lean_object* v_start_1631_, lean_object* v_toPure_1632_, lean_object* v_toBind_1633_, lean_object* v___x_1634_, lean_object* v_a_1635_){
_start:
{
lean_object* v___f_1636_; lean_object* v___x_1637_; 
v___f_1636_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__6___boxed), 4, 3);
lean_closure_set(v___f_1636_, 0, v_start_1631_);
lean_closure_set(v___f_1636_, 1, v_a_1635_);
lean_closure_set(v___f_1636_, 2, v_toPure_1632_);
v___x_1637_ = lean_apply_4(v_toBind_1633_, lean_box(0), lean_box(0), v___x_1634_, v___f_1636_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__8(lean_object* v_toPure_1638_, lean_object* v_toBind_1639_, lean_object* v___x_1640_, lean_object* v___x_1641_, lean_object* v_start_1642_){
_start:
{
lean_object* v___f_1643_; lean_object* v___x_1644_; 
lean_inc(v_toBind_1639_);
v___f_1643_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__7), 5, 4);
lean_closure_set(v___f_1643_, 0, v_start_1642_);
lean_closure_set(v___f_1643_, 1, v_toPure_1638_);
lean_closure_set(v___f_1643_, 2, v_toBind_1639_);
lean_closure_set(v___f_1643_, 3, v___x_1640_);
v___x_1644_ = lean_apply_4(v_toBind_1639_, lean_box(0), lean_box(0), v___x_1641_, v___f_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9(lean_object* v_always_1645_, lean_object* v_inst_1646_, lean_object* v_inst_1647_, lean_object* v_inst_1648_, lean_object* v_inst_1649_, lean_object* v_inst_1650_, lean_object* v_cls_1651_, uint8_t v_collapsed_1652_, lean_object* v_tag_1653_, lean_object* v_opts_1654_, uint8_t v_clsEnabled_1655_, lean_object* v_msg_1656_, lean_object* v_toPure_1657_, lean_object* v_toBind_1658_, lean_object* v_k_1659_, lean_object* v___x_1660_, lean_object* v_inst_1661_, lean_object* v_oldTraces_1662_){
_start:
{
lean_object* v_tryCatch_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___f_1666_; lean_object* v___f_1667_; lean_object* v___f_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v_tryCatch_1663_ = lean_ctor_get(v_always_1645_, 1);
lean_inc(v_tryCatch_1663_);
v___x_1664_ = lean_box(v_collapsed_1652_);
v___x_1665_ = lean_box(v_clsEnabled_1655_);
lean_inc_ref(v_opts_1654_);
v___f_1666_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__0___boxed), 14, 13);
lean_closure_set(v___f_1666_, 0, v_inst_1646_);
lean_closure_set(v___f_1666_, 1, v_inst_1647_);
lean_closure_set(v___f_1666_, 2, v_inst_1648_);
lean_closure_set(v___f_1666_, 3, v_inst_1649_);
lean_closure_set(v___f_1666_, 4, v_always_1645_);
lean_closure_set(v___f_1666_, 5, v_inst_1650_);
lean_closure_set(v___f_1666_, 6, v_cls_1651_);
lean_closure_set(v___f_1666_, 7, v___x_1664_);
lean_closure_set(v___f_1666_, 8, v_tag_1653_);
lean_closure_set(v___f_1666_, 9, v_opts_1654_);
lean_closure_set(v___f_1666_, 10, v___x_1665_);
lean_closure_set(v___f_1666_, 11, v_oldTraces_1662_);
lean_closure_set(v___f_1666_, 12, v_msg_1656_);
lean_inc_n(v_toPure_1657_, 2);
v___f_1667_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1667_, 0, v_toPure_1657_);
v___f_1668_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1668_, 0, v_toPure_1657_);
lean_inc(v_toBind_1658_);
v___x_1669_ = lean_apply_4(v_toBind_1658_, lean_box(0), lean_box(0), v_k_1659_, v___f_1668_);
v___x_1670_ = lean_apply_3(v_tryCatch_1663_, lean_box(0), v___x_1669_, v___f_1667_);
v___x_1671_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1672_ = l_Lean_Option_get___redArg(v___x_1660_, v_opts_1654_, v___x_1671_);
lean_dec_ref(v_opts_1654_);
v___x_1673_ = lean_unbox(v___x_1672_);
lean_dec(v___x_1672_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___f_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1674_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1675_ = lean_apply_2(v_inst_1661_, lean_box(0), v___x_1674_);
lean_inc(v___x_1675_);
lean_inc_n(v_toBind_1658_, 2);
v___f_1676_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1676_, 0, v_toPure_1657_);
lean_closure_set(v___f_1676_, 1, v_toBind_1658_);
lean_closure_set(v___f_1676_, 2, v___x_1675_);
lean_closure_set(v___f_1676_, 3, v___x_1670_);
v___x_1677_ = lean_apply_4(v_toBind_1658_, lean_box(0), lean_box(0), v___x_1675_, v___f_1676_);
v___x_1678_ = lean_apply_4(v_toBind_1658_, lean_box(0), lean_box(0), v___x_1677_, v___f_1666_);
return v___x_1678_;
}
else
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___f_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1679_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1680_ = lean_apply_2(v_inst_1661_, lean_box(0), v___x_1679_);
lean_inc(v___x_1680_);
lean_inc_n(v_toBind_1658_, 2);
v___f_1681_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__8), 5, 4);
lean_closure_set(v___f_1681_, 0, v_toPure_1657_);
lean_closure_set(v___f_1681_, 1, v_toBind_1658_);
lean_closure_set(v___f_1681_, 2, v___x_1680_);
lean_closure_set(v___f_1681_, 3, v___x_1670_);
v___x_1682_ = lean_apply_4(v_toBind_1658_, lean_box(0), lean_box(0), v___x_1680_, v___f_1681_);
v___x_1683_ = lean_apply_4(v_toBind_1658_, lean_box(0), lean_box(0), v___x_1682_, v___f_1666_);
return v___x_1683_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9___boxed(lean_object** _args){
lean_object* v_always_1684_ = _args[0];
lean_object* v_inst_1685_ = _args[1];
lean_object* v_inst_1686_ = _args[2];
lean_object* v_inst_1687_ = _args[3];
lean_object* v_inst_1688_ = _args[4];
lean_object* v_inst_1689_ = _args[5];
lean_object* v_cls_1690_ = _args[6];
lean_object* v_collapsed_1691_ = _args[7];
lean_object* v_tag_1692_ = _args[8];
lean_object* v_opts_1693_ = _args[9];
lean_object* v_clsEnabled_1694_ = _args[10];
lean_object* v_msg_1695_ = _args[11];
lean_object* v_toPure_1696_ = _args[12];
lean_object* v_toBind_1697_ = _args[13];
lean_object* v_k_1698_ = _args[14];
lean_object* v___x_1699_ = _args[15];
lean_object* v_inst_1700_ = _args[16];
lean_object* v_oldTraces_1701_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_1702_; uint8_t v_clsEnabled_boxed_1703_; lean_object* v_res_1704_; 
v_collapsed_boxed_1702_ = lean_unbox(v_collapsed_1691_);
v_clsEnabled_boxed_1703_ = lean_unbox(v_clsEnabled_1694_);
v_res_1704_ = l_Lean_withTraceNode___redArg___lam__9(v_always_1684_, v_inst_1685_, v_inst_1686_, v_inst_1687_, v_inst_1688_, v_inst_1689_, v_cls_1690_, v_collapsed_boxed_1702_, v_tag_1692_, v_opts_1693_, v_clsEnabled_boxed_1703_, v_msg_1695_, v_toPure_1696_, v_toBind_1697_, v_k_1698_, v___x_1699_, v_inst_1700_, v_oldTraces_1701_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10(lean_object* v_always_1705_, lean_object* v_inst_1706_, lean_object* v_inst_1707_, lean_object* v_inst_1708_, lean_object* v_inst_1709_, lean_object* v_inst_1710_, lean_object* v_cls_1711_, uint8_t v_collapsed_1712_, lean_object* v_tag_1713_, lean_object* v_opts_1714_, lean_object* v_msg_1715_, lean_object* v_toPure_1716_, lean_object* v_toBind_1717_, lean_object* v_k_1718_, lean_object* v___x_1719_, lean_object* v_inst_1720_, uint8_t v_clsEnabled_1721_){
_start:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___f_1724_; 
v___x_1722_ = lean_box(v_collapsed_1712_);
v___x_1723_ = lean_box(v_clsEnabled_1721_);
lean_inc_ref(v___x_1719_);
lean_inc(v_k_1718_);
lean_inc(v_toBind_1717_);
lean_inc_ref(v_opts_1714_);
lean_inc_ref(v_inst_1707_);
lean_inc_ref(v_inst_1706_);
v___f_1724_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__9___boxed), 18, 17);
lean_closure_set(v___f_1724_, 0, v_always_1705_);
lean_closure_set(v___f_1724_, 1, v_inst_1706_);
lean_closure_set(v___f_1724_, 2, v_inst_1707_);
lean_closure_set(v___f_1724_, 3, v_inst_1708_);
lean_closure_set(v___f_1724_, 4, v_inst_1709_);
lean_closure_set(v___f_1724_, 5, v_inst_1710_);
lean_closure_set(v___f_1724_, 6, v_cls_1711_);
lean_closure_set(v___f_1724_, 7, v___x_1722_);
lean_closure_set(v___f_1724_, 8, v_tag_1713_);
lean_closure_set(v___f_1724_, 9, v_opts_1714_);
lean_closure_set(v___f_1724_, 10, v___x_1723_);
lean_closure_set(v___f_1724_, 11, v_msg_1715_);
lean_closure_set(v___f_1724_, 12, v_toPure_1716_);
lean_closure_set(v___f_1724_, 13, v_toBind_1717_);
lean_closure_set(v___f_1724_, 14, v_k_1718_);
lean_closure_set(v___f_1724_, 15, v___x_1719_);
lean_closure_set(v___f_1724_, 16, v_inst_1720_);
if (v_clsEnabled_1721_ == 0)
{
lean_object* v___x_1728_; lean_object* v___x_1729_; uint8_t v___x_1730_; 
v___x_1728_ = l_Lean_trace_profiler;
v___x_1729_ = l_Lean_Option_get___redArg(v___x_1719_, v_opts_1714_, v___x_1728_);
lean_dec_ref(v_opts_1714_);
v___x_1730_ = lean_unbox(v___x_1729_);
lean_dec(v___x_1729_);
if (v___x_1730_ == 0)
{
lean_dec_ref(v___f_1724_);
lean_dec(v_toBind_1717_);
lean_dec_ref(v_inst_1707_);
lean_dec_ref(v_inst_1706_);
return v_k_1718_;
}
else
{
lean_dec(v_k_1718_);
goto v___jp_1725_;
}
}
else
{
lean_dec_ref(v___x_1719_);
lean_dec(v_k_1718_);
lean_dec_ref(v_opts_1714_);
goto v___jp_1725_;
}
v___jp_1725_:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1726_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_1706_, v_inst_1707_);
v___x_1727_ = lean_apply_4(v_toBind_1717_, lean_box(0), lean_box(0), v___x_1726_, v___f_1724_);
return v___x_1727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_always_1731_ = _args[0];
lean_object* v_inst_1732_ = _args[1];
lean_object* v_inst_1733_ = _args[2];
lean_object* v_inst_1734_ = _args[3];
lean_object* v_inst_1735_ = _args[4];
lean_object* v_inst_1736_ = _args[5];
lean_object* v_cls_1737_ = _args[6];
lean_object* v_collapsed_1738_ = _args[7];
lean_object* v_tag_1739_ = _args[8];
lean_object* v_opts_1740_ = _args[9];
lean_object* v_msg_1741_ = _args[10];
lean_object* v_toPure_1742_ = _args[11];
lean_object* v_toBind_1743_ = _args[12];
lean_object* v_k_1744_ = _args[13];
lean_object* v___x_1745_ = _args[14];
lean_object* v_inst_1746_ = _args[15];
lean_object* v_clsEnabled_1747_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1748_; uint8_t v_clsEnabled_boxed_1749_; lean_object* v_res_1750_; 
v_collapsed_boxed_1748_ = lean_unbox(v_collapsed_1738_);
v_clsEnabled_boxed_1749_ = lean_unbox(v_clsEnabled_1747_);
v_res_1750_ = l_Lean_withTraceNode___redArg___lam__10(v_always_1731_, v_inst_1732_, v_inst_1733_, v_inst_1734_, v_inst_1735_, v_inst_1736_, v_cls_1737_, v_collapsed_boxed_1748_, v_tag_1739_, v_opts_1740_, v_msg_1741_, v_toPure_1742_, v_toBind_1743_, v_k_1744_, v___x_1745_, v_inst_1746_, v_clsEnabled_boxed_1749_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__12(lean_object* v_toPure_1751_, lean_object* v_cls_1752_, lean_object* v_toBind_1753_, lean_object* v_getOptionsUnrestricted_1754_, lean_object* v_____do__lift_1755_){
_start:
{
lean_object* v___f_1756_; lean_object* v___x_1757_; 
v___f_1756_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1756_, 0, v_toPure_1751_);
lean_closure_set(v___f_1756_, 1, v_cls_1752_);
lean_closure_set(v___f_1756_, 2, v_____do__lift_1755_);
v___x_1757_ = lean_apply_4(v_toBind_1753_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1754_, v___f_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11(lean_object* v_k_1758_, lean_object* v_inst_1759_, lean_object* v_toApplicative_1760_, lean_object* v_always_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_inst_1764_, lean_object* v_inst_1765_, lean_object* v_cls_1766_, uint8_t v_collapsed_1767_, lean_object* v_tag_1768_, lean_object* v_msg_1769_, lean_object* v_toBind_1770_, lean_object* v___x_1771_, lean_object* v_inst_1772_, lean_object* v_getOptionsUnrestricted_1773_, lean_object* v_opts_1774_){
_start:
{
uint8_t v_hasTrace_1775_; 
v_hasTrace_1775_ = lean_ctor_get_uint8(v_opts_1774_, sizeof(void*)*1);
if (v_hasTrace_1775_ == 0)
{
lean_dec_ref(v_opts_1774_);
lean_dec(v_getOptionsUnrestricted_1773_);
lean_dec(v_inst_1772_);
lean_dec_ref(v___x_1771_);
lean_dec(v_toBind_1770_);
lean_dec(v_msg_1769_);
lean_dec_ref(v_tag_1768_);
lean_dec(v_cls_1766_);
lean_dec_ref(v_inst_1765_);
lean_dec(v_inst_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
lean_dec_ref(v_always_1761_);
lean_dec_ref(v_toApplicative_1760_);
lean_dec_ref(v_inst_1759_);
return v_k_1758_;
}
else
{
lean_object* v_getInheritedTraceOptions_1776_; lean_object* v_toPure_1777_; lean_object* v___x_1778_; lean_object* v___f_1779_; lean_object* v___f_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
v_getInheritedTraceOptions_1776_ = lean_ctor_get(v_inst_1759_, 2);
lean_inc(v_getInheritedTraceOptions_1776_);
v_toPure_1777_ = lean_ctor_get(v_toApplicative_1760_, 1);
lean_inc_n(v_toPure_1777_, 2);
lean_dec_ref(v_toApplicative_1760_);
v___x_1778_ = lean_box(v_collapsed_1767_);
lean_inc_n(v_toBind_1770_, 3);
lean_inc(v_cls_1766_);
v___f_1779_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1779_, 0, v_always_1761_);
lean_closure_set(v___f_1779_, 1, v_inst_1762_);
lean_closure_set(v___f_1779_, 2, v_inst_1759_);
lean_closure_set(v___f_1779_, 3, v_inst_1763_);
lean_closure_set(v___f_1779_, 4, v_inst_1764_);
lean_closure_set(v___f_1779_, 5, v_inst_1765_);
lean_closure_set(v___f_1779_, 6, v_cls_1766_);
lean_closure_set(v___f_1779_, 7, v___x_1778_);
lean_closure_set(v___f_1779_, 8, v_tag_1768_);
lean_closure_set(v___f_1779_, 9, v_opts_1774_);
lean_closure_set(v___f_1779_, 10, v_msg_1769_);
lean_closure_set(v___f_1779_, 11, v_toPure_1777_);
lean_closure_set(v___f_1779_, 12, v_toBind_1770_);
lean_closure_set(v___f_1779_, 13, v_k_1758_);
lean_closure_set(v___f_1779_, 14, v___x_1771_);
lean_closure_set(v___f_1779_, 15, v_inst_1772_);
v___f_1780_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_1780_, 0, v_toPure_1777_);
lean_closure_set(v___f_1780_, 1, v_cls_1766_);
lean_closure_set(v___f_1780_, 2, v_toBind_1770_);
lean_closure_set(v___f_1780_, 3, v_getOptionsUnrestricted_1773_);
v___x_1781_ = lean_apply_4(v_toBind_1770_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_1776_, v___f_1780_);
v___x_1782_ = lean_apply_4(v_toBind_1770_, lean_box(0), lean_box(0), v___x_1781_, v___f_1779_);
return v___x_1782_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_k_1783_ = _args[0];
lean_object* v_inst_1784_ = _args[1];
lean_object* v_toApplicative_1785_ = _args[2];
lean_object* v_always_1786_ = _args[3];
lean_object* v_inst_1787_ = _args[4];
lean_object* v_inst_1788_ = _args[5];
lean_object* v_inst_1789_ = _args[6];
lean_object* v_inst_1790_ = _args[7];
lean_object* v_cls_1791_ = _args[8];
lean_object* v_collapsed_1792_ = _args[9];
lean_object* v_tag_1793_ = _args[10];
lean_object* v_msg_1794_ = _args[11];
lean_object* v_toBind_1795_ = _args[12];
lean_object* v___x_1796_ = _args[13];
lean_object* v_inst_1797_ = _args[14];
lean_object* v_getOptionsUnrestricted_1798_ = _args[15];
lean_object* v_opts_1799_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1800_; lean_object* v_res_1801_; 
v_collapsed_boxed_1800_ = lean_unbox(v_collapsed_1792_);
v_res_1801_ = l_Lean_withTraceNode___redArg___lam__11(v_k_1783_, v_inst_1784_, v_toApplicative_1785_, v_always_1786_, v_inst_1787_, v_inst_1788_, v_inst_1789_, v_inst_1790_, v_cls_1791_, v_collapsed_boxed_1800_, v_tag_1793_, v_msg_1794_, v_toBind_1795_, v___x_1796_, v_inst_1797_, v_getOptionsUnrestricted_1798_, v_opts_1799_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg(lean_object* v_inst_1802_, lean_object* v_inst_1803_, lean_object* v_inst_1804_, lean_object* v_inst_1805_, lean_object* v_inst_1806_, lean_object* v_always_1807_, lean_object* v_inst_1808_, lean_object* v_inst_1809_, lean_object* v_cls_1810_, lean_object* v_msg_1811_, lean_object* v_k_1812_, uint8_t v_collapsed_1813_, lean_object* v_tag_1814_){
_start:
{
lean_object* v___x_1815_; lean_object* v_toApplicative_1816_; lean_object* v_toBind_1817_; lean_object* v_getOptionsUnrestricted_1818_; lean_object* v___x_1819_; lean_object* v___f_1820_; lean_object* v___x_1821_; 
v___x_1815_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1816_ = lean_ctor_get(v_inst_1802_, 0);
lean_inc_ref(v_toApplicative_1816_);
v_toBind_1817_ = lean_ctor_get(v_inst_1802_, 1);
lean_inc_n(v_toBind_1817_, 2);
v_getOptionsUnrestricted_1818_ = lean_ctor_get(v_inst_1806_, 1);
lean_inc_n(v_getOptionsUnrestricted_1818_, 2);
lean_dec_ref(v_inst_1806_);
v___x_1819_ = lean_box(v_collapsed_1813_);
v___f_1820_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_1820_, 0, v_k_1812_);
lean_closure_set(v___f_1820_, 1, v_inst_1803_);
lean_closure_set(v___f_1820_, 2, v_toApplicative_1816_);
lean_closure_set(v___f_1820_, 3, v_always_1807_);
lean_closure_set(v___f_1820_, 4, v_inst_1802_);
lean_closure_set(v___f_1820_, 5, v_inst_1804_);
lean_closure_set(v___f_1820_, 6, v_inst_1805_);
lean_closure_set(v___f_1820_, 7, v_inst_1809_);
lean_closure_set(v___f_1820_, 8, v_cls_1810_);
lean_closure_set(v___f_1820_, 9, v___x_1819_);
lean_closure_set(v___f_1820_, 10, v_tag_1814_);
lean_closure_set(v___f_1820_, 11, v_msg_1811_);
lean_closure_set(v___f_1820_, 12, v_toBind_1817_);
lean_closure_set(v___f_1820_, 13, v___x_1815_);
lean_closure_set(v___f_1820_, 14, v_inst_1808_);
lean_closure_set(v___f_1820_, 15, v_getOptionsUnrestricted_1818_);
v___x_1821_ = lean_apply_4(v_toBind_1817_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1818_, v___f_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___boxed(lean_object* v_inst_1822_, lean_object* v_inst_1823_, lean_object* v_inst_1824_, lean_object* v_inst_1825_, lean_object* v_inst_1826_, lean_object* v_always_1827_, lean_object* v_inst_1828_, lean_object* v_inst_1829_, lean_object* v_cls_1830_, lean_object* v_msg_1831_, lean_object* v_k_1832_, lean_object* v_collapsed_1833_, lean_object* v_tag_1834_){
_start:
{
uint8_t v_collapsed_boxed_1835_; lean_object* v_res_1836_; 
v_collapsed_boxed_1835_ = lean_unbox(v_collapsed_1833_);
v_res_1836_ = l_Lean_withTraceNode___redArg(v_inst_1822_, v_inst_1823_, v_inst_1824_, v_inst_1825_, v_inst_1826_, v_always_1827_, v_inst_1828_, v_inst_1829_, v_cls_1830_, v_msg_1831_, v_k_1832_, v_collapsed_boxed_1835_, v_tag_1834_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode(lean_object* v_00_u03b1_1837_, lean_object* v_m_1838_, lean_object* v_inst_1839_, lean_object* v_inst_1840_, lean_object* v_inst_1841_, lean_object* v_inst_1842_, lean_object* v_inst_1843_, lean_object* v_00_u03b5_1844_, lean_object* v_always_1845_, lean_object* v_inst_1846_, lean_object* v_inst_1847_, lean_object* v_cls_1848_, lean_object* v_msg_1849_, lean_object* v_k_1850_, uint8_t v_collapsed_1851_, lean_object* v_tag_1852_){
_start:
{
lean_object* v___x_1853_; lean_object* v_toApplicative_1854_; lean_object* v_toBind_1855_; lean_object* v_getOptionsUnrestricted_1856_; lean_object* v___x_1857_; lean_object* v___f_1858_; lean_object* v___x_1859_; 
v___x_1853_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1854_ = lean_ctor_get(v_inst_1839_, 0);
lean_inc_ref(v_toApplicative_1854_);
v_toBind_1855_ = lean_ctor_get(v_inst_1839_, 1);
lean_inc_n(v_toBind_1855_, 2);
v_getOptionsUnrestricted_1856_ = lean_ctor_get(v_inst_1843_, 1);
lean_inc_n(v_getOptionsUnrestricted_1856_, 2);
lean_dec_ref(v_inst_1843_);
v___x_1857_ = lean_box(v_collapsed_1851_);
v___f_1858_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_1858_, 0, v_k_1850_);
lean_closure_set(v___f_1858_, 1, v_inst_1840_);
lean_closure_set(v___f_1858_, 2, v_toApplicative_1854_);
lean_closure_set(v___f_1858_, 3, v_always_1845_);
lean_closure_set(v___f_1858_, 4, v_inst_1839_);
lean_closure_set(v___f_1858_, 5, v_inst_1841_);
lean_closure_set(v___f_1858_, 6, v_inst_1842_);
lean_closure_set(v___f_1858_, 7, v_inst_1847_);
lean_closure_set(v___f_1858_, 8, v_cls_1848_);
lean_closure_set(v___f_1858_, 9, v___x_1857_);
lean_closure_set(v___f_1858_, 10, v_tag_1852_);
lean_closure_set(v___f_1858_, 11, v_msg_1849_);
lean_closure_set(v___f_1858_, 12, v_toBind_1855_);
lean_closure_set(v___f_1858_, 13, v___x_1853_);
lean_closure_set(v___f_1858_, 14, v_inst_1846_);
lean_closure_set(v___f_1858_, 15, v_getOptionsUnrestricted_1856_);
v___x_1859_ = lean_apply_4(v_toBind_1855_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1856_, v___f_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___boxed(lean_object* v_00_u03b1_1860_, lean_object* v_m_1861_, lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_inst_1865_, lean_object* v_inst_1866_, lean_object* v_00_u03b5_1867_, lean_object* v_always_1868_, lean_object* v_inst_1869_, lean_object* v_inst_1870_, lean_object* v_cls_1871_, lean_object* v_msg_1872_, lean_object* v_k_1873_, lean_object* v_collapsed_1874_, lean_object* v_tag_1875_){
_start:
{
uint8_t v_collapsed_boxed_1876_; lean_object* v_res_1877_; 
v_collapsed_boxed_1876_ = lean_unbox(v_collapsed_1874_);
v_res_1877_ = l_Lean_withTraceNode(v_00_u03b1_1860_, v_m_1861_, v_inst_1862_, v_inst_1863_, v_inst_1864_, v_inst_1865_, v_inst_1866_, v_00_u03b5_1867_, v_always_1868_, v_inst_1869_, v_inst_1870_, v_cls_1871_, v_msg_1872_, v_k_1873_, v_collapsed_boxed_1876_, v_tag_1875_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0(lean_object* v_self_1878_){
_start:
{
lean_object* v_fst_1879_; 
v_fst_1879_ = lean_ctor_get(v_self_1878_, 0);
lean_inc(v_fst_1879_);
return v_fst_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0___boxed(lean_object* v_self_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = l_Lean_withTraceNode_x27___redArg___lam__0(v_self_1880_);
lean_dec_ref(v_self_1880_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__1(lean_object* v_toPure_1882_, lean_object* v_a_1883_){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; 
v___x_1884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1884_, 0, v_a_1883_);
v___x_1885_ = lean_apply_2(v_toPure_1882_, lean_box(0), v___x_1884_);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__2(lean_object* v_toPure_1886_, lean_object* v_ex_1887_){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; 
v___x_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1888_, 0, v_ex_1887_);
v___x_1889_ = lean_apply_2(v_toPure_1886_, lean_box(0), v___x_1888_);
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__3(lean_object* v_toPure_1890_, lean_object* v_x_1891_){
_start:
{
if (lean_ptr_tag(v_x_1891_) == 0)
{
lean_object* v_a_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
v_a_1892_ = lean_ctor_get(v_x_1891_, 0);
lean_inc(v_a_1892_);
lean_dec_ref_known(v_x_1891_, 1);
v___x_1893_ = l_Lean_Exception_toMessageData(v_a_1892_);
lean_dec(v_a_1892_);
v___x_1894_ = lean_apply_2(v_toPure_1890_, lean_box(0), v___x_1893_);
return v___x_1894_;
}
else
{
lean_object* v_a_1895_; lean_object* v_snd_1896_; lean_object* v___x_1897_; 
v_a_1895_ = lean_ctor_get(v_x_1891_, 0);
lean_inc(v_a_1895_);
lean_dec_ref_known(v_x_1891_, 1);
v_snd_1896_ = lean_ctor_get(v_a_1895_, 1);
lean_inc(v_snd_1896_);
lean_dec(v_a_1895_);
v___x_1897_ = lean_apply_2(v_toPure_1890_, lean_box(0), v_snd_1896_);
return v___x_1897_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6(lean_object* v_inst_1898_, lean_object* v_inst_1899_, lean_object* v_inst_1900_, lean_object* v_inst_1901_, lean_object* v_inst_1902_, lean_object* v___f_1903_, lean_object* v_cls_1904_, uint8_t v_collapsed_1905_, lean_object* v_tag_1906_, lean_object* v_opts_1907_, uint8_t v_clsEnabled_1908_, lean_object* v_oldTraces_1909_, lean_object* v_msg_1910_, lean_object* v_resStartStop_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1898_, v_inst_1899_, v_inst_1900_, v_inst_1901_, v_inst_1902_, v___f_1903_, v_cls_1904_, v_collapsed_1905_, v_tag_1906_, v_opts_1907_, v_clsEnabled_1908_, v_oldTraces_1909_, v_msg_1910_, v_resStartStop_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6___boxed(lean_object* v_inst_1913_, lean_object* v_inst_1914_, lean_object* v_inst_1915_, lean_object* v_inst_1916_, lean_object* v_inst_1917_, lean_object* v___f_1918_, lean_object* v_cls_1919_, lean_object* v_collapsed_1920_, lean_object* v_tag_1921_, lean_object* v_opts_1922_, lean_object* v_clsEnabled_1923_, lean_object* v_oldTraces_1924_, lean_object* v_msg_1925_, lean_object* v_resStartStop_1926_){
_start:
{
uint8_t v_collapsed_boxed_1927_; uint8_t v_clsEnabled_boxed_1928_; lean_object* v_res_1929_; 
v_collapsed_boxed_1927_ = lean_unbox(v_collapsed_1920_);
v_clsEnabled_boxed_1928_ = lean_unbox(v_clsEnabled_1923_);
v_res_1929_ = l_Lean_withTraceNode_x27___redArg___lam__6(v_inst_1913_, v_inst_1914_, v_inst_1915_, v_inst_1916_, v_inst_1917_, v___f_1918_, v_cls_1919_, v_collapsed_boxed_1927_, v_tag_1921_, v_opts_1922_, v_clsEnabled_boxed_1928_, v_oldTraces_1924_, v_msg_1925_, v_resStartStop_1926_);
lean_dec_ref(v_opts_1922_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4(lean_object* v_start_1930_, lean_object* v_a_1931_, lean_object* v_toPure_1932_, lean_object* v_stop_1933_){
_start:
{
double v___x_1934_; double v___x_1935_; double v___x_1936_; double v___x_1937_; double v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1934_ = lean_float_of_nat(v_start_1930_);
v___x_1935_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1936_ = lean_float_div(v___x_1934_, v___x_1935_);
v___x_1937_ = lean_float_of_nat(v_stop_1933_);
v___x_1938_ = lean_float_div(v___x_1937_, v___x_1935_);
v___x_1939_ = lean_box_float(v___x_1936_);
v___x_1940_ = lean_box_float(v___x_1938_);
v___x_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1939_);
lean_ctor_set(v___x_1941_, 1, v___x_1940_);
v___x_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1942_, 0, v_a_1931_);
lean_ctor_set(v___x_1942_, 1, v___x_1941_);
v___x_1943_ = lean_apply_2(v_toPure_1932_, lean_box(0), v___x_1942_);
return v___x_1943_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4___boxed(lean_object* v_start_1944_, lean_object* v_a_1945_, lean_object* v_toPure_1946_, lean_object* v_stop_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_Lean_withTraceNode_x27___redArg___lam__4(v_start_1944_, v_a_1945_, v_toPure_1946_, v_stop_1947_);
lean_dec(v_stop_1947_);
lean_dec(v_start_1944_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__5(lean_object* v_start_1949_, lean_object* v_toPure_1950_, lean_object* v_toBind_1951_, lean_object* v___x_1952_, lean_object* v_a_1953_){
_start:
{
lean_object* v___f_1954_; lean_object* v___x_1955_; 
v___f_1954_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_1954_, 0, v_start_1949_);
lean_closure_set(v___f_1954_, 1, v_a_1953_);
lean_closure_set(v___f_1954_, 2, v_toPure_1950_);
v___x_1955_ = lean_apply_4(v_toBind_1951_, lean_box(0), lean_box(0), v___x_1952_, v___f_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__7(lean_object* v_toPure_1956_, lean_object* v_toBind_1957_, lean_object* v___x_1958_, lean_object* v___x_1959_, lean_object* v_start_1960_){
_start:
{
lean_object* v___f_1961_; lean_object* v___x_1962_; 
lean_inc(v_toBind_1957_);
v___f_1961_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1961_, 0, v_start_1960_);
lean_closure_set(v___f_1961_, 1, v_toPure_1956_);
lean_closure_set(v___f_1961_, 2, v_toBind_1957_);
lean_closure_set(v___f_1961_, 3, v___x_1958_);
v___x_1962_ = lean_apply_4(v_toBind_1957_, lean_box(0), lean_box(0), v___x_1959_, v___f_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8(lean_object* v_start_1963_, lean_object* v_a_1964_, lean_object* v_toPure_1965_, lean_object* v_stop_1966_){
_start:
{
double v___x_1967_; double v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1967_ = lean_float_of_nat(v_start_1963_);
v___x_1968_ = lean_float_of_nat(v_stop_1966_);
v___x_1969_ = lean_box_float(v___x_1967_);
v___x_1970_ = lean_box_float(v___x_1968_);
v___x_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1969_);
lean_ctor_set(v___x_1971_, 1, v___x_1970_);
v___x_1972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1972_, 0, v_a_1964_);
lean_ctor_set(v___x_1972_, 1, v___x_1971_);
v___x_1973_ = lean_apply_2(v_toPure_1965_, lean_box(0), v___x_1972_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8___boxed(lean_object* v_start_1974_, lean_object* v_a_1975_, lean_object* v_toPure_1976_, lean_object* v_stop_1977_){
_start:
{
lean_object* v_res_1978_; 
v_res_1978_ = l_Lean_withTraceNode_x27___redArg___lam__8(v_start_1974_, v_a_1975_, v_toPure_1976_, v_stop_1977_);
lean_dec(v_stop_1977_);
lean_dec(v_start_1974_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__9(lean_object* v_start_1979_, lean_object* v_toPure_1980_, lean_object* v_toBind_1981_, lean_object* v___x_1982_, lean_object* v_a_1983_){
_start:
{
lean_object* v___f_1984_; lean_object* v___x_1985_; 
v___f_1984_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__8___boxed), 4, 3);
lean_closure_set(v___f_1984_, 0, v_start_1979_);
lean_closure_set(v___f_1984_, 1, v_a_1983_);
lean_closure_set(v___f_1984_, 2, v_toPure_1980_);
v___x_1985_ = lean_apply_4(v_toBind_1981_, lean_box(0), lean_box(0), v___x_1982_, v___f_1984_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__10(lean_object* v_toPure_1986_, lean_object* v_toBind_1987_, lean_object* v___x_1988_, lean_object* v___x_1989_, lean_object* v_start_1990_){
_start:
{
lean_object* v___f_1991_; lean_object* v___x_1992_; 
lean_inc(v_toBind_1987_);
v___f_1991_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__9), 5, 4);
lean_closure_set(v___f_1991_, 0, v_start_1990_);
lean_closure_set(v___f_1991_, 1, v_toPure_1986_);
lean_closure_set(v___f_1991_, 2, v_toBind_1987_);
lean_closure_set(v___f_1991_, 3, v___x_1988_);
v___x_1992_ = lean_apply_4(v_toBind_1987_, lean_box(0), lean_box(0), v___x_1989_, v___f_1991_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11(lean_object* v_inst_1993_, lean_object* v_inst_1994_, lean_object* v_inst_1995_, lean_object* v_inst_1996_, lean_object* v_inst_1997_, lean_object* v___f_1998_, lean_object* v_cls_1999_, uint8_t v_collapsed_2000_, lean_object* v_tag_2001_, lean_object* v_opts_2002_, uint8_t v_clsEnabled_2003_, lean_object* v_msg_2004_, lean_object* v_toBind_2005_, lean_object* v_k_2006_, lean_object* v___f_2007_, lean_object* v___f_2008_, lean_object* v___x_2009_, lean_object* v_inst_2010_, lean_object* v_toPure_2011_, lean_object* v_oldTraces_2012_){
_start:
{
lean_object* v_tryCatch_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___f_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; uint8_t v___x_2021_; 
v_tryCatch_2013_ = lean_ctor_get(v_inst_1993_, 1);
lean_inc(v_tryCatch_2013_);
v___x_2014_ = lean_box(v_collapsed_2000_);
v___x_2015_ = lean_box(v_clsEnabled_2003_);
lean_inc_ref(v_opts_2002_);
v___f_2016_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__6___boxed), 14, 13);
lean_closure_set(v___f_2016_, 0, v_inst_1994_);
lean_closure_set(v___f_2016_, 1, v_inst_1995_);
lean_closure_set(v___f_2016_, 2, v_inst_1996_);
lean_closure_set(v___f_2016_, 3, v_inst_1997_);
lean_closure_set(v___f_2016_, 4, v_inst_1993_);
lean_closure_set(v___f_2016_, 5, v___f_1998_);
lean_closure_set(v___f_2016_, 6, v_cls_1999_);
lean_closure_set(v___f_2016_, 7, v___x_2014_);
lean_closure_set(v___f_2016_, 8, v_tag_2001_);
lean_closure_set(v___f_2016_, 9, v_opts_2002_);
lean_closure_set(v___f_2016_, 10, v___x_2015_);
lean_closure_set(v___f_2016_, 11, v_oldTraces_2012_);
lean_closure_set(v___f_2016_, 12, v_msg_2004_);
lean_inc(v_toBind_2005_);
v___x_2017_ = lean_apply_4(v_toBind_2005_, lean_box(0), lean_box(0), v_k_2006_, v___f_2007_);
v___x_2018_ = lean_apply_3(v_tryCatch_2013_, lean_box(0), v___x_2017_, v___f_2008_);
v___x_2019_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2020_ = l_Lean_Option_get___redArg(v___x_2009_, v_opts_2002_, v___x_2019_);
lean_dec_ref(v_opts_2002_);
v___x_2021_ = lean_unbox(v___x_2020_);
lean_dec(v___x_2020_);
if (v___x_2021_ == 0)
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___f_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2022_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_2023_ = lean_apply_2(v_inst_2010_, lean_box(0), v___x_2022_);
lean_inc(v___x_2023_);
lean_inc_n(v_toBind_2005_, 2);
v___f_2024_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__7), 5, 4);
lean_closure_set(v___f_2024_, 0, v_toPure_2011_);
lean_closure_set(v___f_2024_, 1, v_toBind_2005_);
lean_closure_set(v___f_2024_, 2, v___x_2023_);
lean_closure_set(v___f_2024_, 3, v___x_2018_);
v___x_2025_ = lean_apply_4(v_toBind_2005_, lean_box(0), lean_box(0), v___x_2023_, v___f_2024_);
v___x_2026_ = lean_apply_4(v_toBind_2005_, lean_box(0), lean_box(0), v___x_2025_, v___f_2016_);
return v___x_2026_;
}
else
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___f_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2027_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_2028_ = lean_apply_2(v_inst_2010_, lean_box(0), v___x_2027_);
lean_inc(v___x_2028_);
lean_inc_n(v_toBind_2005_, 2);
v___f_2029_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__10), 5, 4);
lean_closure_set(v___f_2029_, 0, v_toPure_2011_);
lean_closure_set(v___f_2029_, 1, v_toBind_2005_);
lean_closure_set(v___f_2029_, 2, v___x_2028_);
lean_closure_set(v___f_2029_, 3, v___x_2018_);
v___x_2030_ = lean_apply_4(v_toBind_2005_, lean_box(0), lean_box(0), v___x_2028_, v___f_2029_);
v___x_2031_ = lean_apply_4(v_toBind_2005_, lean_box(0), lean_box(0), v___x_2030_, v___f_2016_);
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_2032_ = _args[0];
lean_object* v_inst_2033_ = _args[1];
lean_object* v_inst_2034_ = _args[2];
lean_object* v_inst_2035_ = _args[3];
lean_object* v_inst_2036_ = _args[4];
lean_object* v___f_2037_ = _args[5];
lean_object* v_cls_2038_ = _args[6];
lean_object* v_collapsed_2039_ = _args[7];
lean_object* v_tag_2040_ = _args[8];
lean_object* v_opts_2041_ = _args[9];
lean_object* v_clsEnabled_2042_ = _args[10];
lean_object* v_msg_2043_ = _args[11];
lean_object* v_toBind_2044_ = _args[12];
lean_object* v_k_2045_ = _args[13];
lean_object* v___f_2046_ = _args[14];
lean_object* v___f_2047_ = _args[15];
lean_object* v___x_2048_ = _args[16];
lean_object* v_inst_2049_ = _args[17];
lean_object* v_toPure_2050_ = _args[18];
lean_object* v_oldTraces_2051_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2052_; uint8_t v_clsEnabled_boxed_2053_; lean_object* v_res_2054_; 
v_collapsed_boxed_2052_ = lean_unbox(v_collapsed_2039_);
v_clsEnabled_boxed_2053_ = lean_unbox(v_clsEnabled_2042_);
v_res_2054_ = l_Lean_withTraceNode_x27___redArg___lam__11(v_inst_2032_, v_inst_2033_, v_inst_2034_, v_inst_2035_, v_inst_2036_, v___f_2037_, v_cls_2038_, v_collapsed_boxed_2052_, v_tag_2040_, v_opts_2041_, v_clsEnabled_boxed_2053_, v_msg_2043_, v_toBind_2044_, v_k_2045_, v___f_2046_, v___f_2047_, v___x_2048_, v_inst_2049_, v_toPure_2050_, v_oldTraces_2051_);
return v_res_2054_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12(lean_object* v_inst_2055_, lean_object* v_inst_2056_, lean_object* v_inst_2057_, lean_object* v_inst_2058_, lean_object* v_inst_2059_, lean_object* v___f_2060_, lean_object* v_cls_2061_, uint8_t v_collapsed_2062_, lean_object* v_tag_2063_, lean_object* v_opts_2064_, lean_object* v_msg_2065_, lean_object* v_toBind_2066_, lean_object* v_k_2067_, lean_object* v___f_2068_, lean_object* v___f_2069_, lean_object* v___x_2070_, lean_object* v_inst_2071_, lean_object* v_toPure_2072_, uint8_t v_clsEnabled_2073_){
_start:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___f_2076_; 
v___x_2074_ = lean_box(v_collapsed_2062_);
v___x_2075_ = lean_box(v_clsEnabled_2073_);
lean_inc_ref(v___x_2070_);
lean_inc(v_k_2067_);
lean_inc(v_toBind_2066_);
lean_inc_ref(v_opts_2064_);
lean_inc_ref(v_inst_2057_);
lean_inc_ref(v_inst_2056_);
v___f_2076_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__11___boxed), 20, 19);
lean_closure_set(v___f_2076_, 0, v_inst_2055_);
lean_closure_set(v___f_2076_, 1, v_inst_2056_);
lean_closure_set(v___f_2076_, 2, v_inst_2057_);
lean_closure_set(v___f_2076_, 3, v_inst_2058_);
lean_closure_set(v___f_2076_, 4, v_inst_2059_);
lean_closure_set(v___f_2076_, 5, v___f_2060_);
lean_closure_set(v___f_2076_, 6, v_cls_2061_);
lean_closure_set(v___f_2076_, 7, v___x_2074_);
lean_closure_set(v___f_2076_, 8, v_tag_2063_);
lean_closure_set(v___f_2076_, 9, v_opts_2064_);
lean_closure_set(v___f_2076_, 10, v___x_2075_);
lean_closure_set(v___f_2076_, 11, v_msg_2065_);
lean_closure_set(v___f_2076_, 12, v_toBind_2066_);
lean_closure_set(v___f_2076_, 13, v_k_2067_);
lean_closure_set(v___f_2076_, 14, v___f_2068_);
lean_closure_set(v___f_2076_, 15, v___f_2069_);
lean_closure_set(v___f_2076_, 16, v___x_2070_);
lean_closure_set(v___f_2076_, 17, v_inst_2071_);
lean_closure_set(v___f_2076_, 18, v_toPure_2072_);
if (v_clsEnabled_2073_ == 0)
{
lean_object* v___x_2080_; lean_object* v___x_2081_; uint8_t v___x_2082_; 
v___x_2080_ = l_Lean_trace_profiler;
v___x_2081_ = l_Lean_Option_get___redArg(v___x_2070_, v_opts_2064_, v___x_2080_);
lean_dec_ref(v_opts_2064_);
v___x_2082_ = lean_unbox(v___x_2081_);
lean_dec(v___x_2081_);
if (v___x_2082_ == 0)
{
lean_dec_ref(v___f_2076_);
lean_dec(v_toBind_2066_);
lean_dec_ref(v_inst_2057_);
lean_dec_ref(v_inst_2056_);
return v_k_2067_;
}
else
{
lean_dec(v_k_2067_);
goto v___jp_2077_;
}
}
else
{
lean_dec_ref(v___x_2070_);
lean_dec(v_k_2067_);
lean_dec_ref(v_opts_2064_);
goto v___jp_2077_;
}
v___jp_2077_:
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2078_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_2056_, v_inst_2057_);
v___x_2079_ = lean_apply_4(v_toBind_2066_, lean_box(0), lean_box(0), v___x_2078_, v___f_2076_);
return v___x_2079_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_inst_2083_ = _args[0];
lean_object* v_inst_2084_ = _args[1];
lean_object* v_inst_2085_ = _args[2];
lean_object* v_inst_2086_ = _args[3];
lean_object* v_inst_2087_ = _args[4];
lean_object* v___f_2088_ = _args[5];
lean_object* v_cls_2089_ = _args[6];
lean_object* v_collapsed_2090_ = _args[7];
lean_object* v_tag_2091_ = _args[8];
lean_object* v_opts_2092_ = _args[9];
lean_object* v_msg_2093_ = _args[10];
lean_object* v_toBind_2094_ = _args[11];
lean_object* v_k_2095_ = _args[12];
lean_object* v___f_2096_ = _args[13];
lean_object* v___f_2097_ = _args[14];
lean_object* v___x_2098_ = _args[15];
lean_object* v_inst_2099_ = _args[16];
lean_object* v_toPure_2100_ = _args[17];
lean_object* v_clsEnabled_2101_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_2102_; uint8_t v_clsEnabled_boxed_2103_; lean_object* v_res_2104_; 
v_collapsed_boxed_2102_ = lean_unbox(v_collapsed_2090_);
v_clsEnabled_boxed_2103_ = lean_unbox(v_clsEnabled_2101_);
v_res_2104_ = l_Lean_withTraceNode_x27___redArg___lam__12(v_inst_2083_, v_inst_2084_, v_inst_2085_, v_inst_2086_, v_inst_2087_, v___f_2088_, v_cls_2089_, v_collapsed_boxed_2102_, v_tag_2091_, v_opts_2092_, v_msg_2093_, v_toBind_2094_, v_k_2095_, v___f_2096_, v___f_2097_, v___x_2098_, v_inst_2099_, v_toPure_2100_, v_clsEnabled_boxed_2103_);
return v_res_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13(lean_object* v_k_2105_, lean_object* v_inst_2106_, lean_object* v_inst_2107_, lean_object* v_inst_2108_, lean_object* v_inst_2109_, lean_object* v_inst_2110_, lean_object* v___f_2111_, lean_object* v_cls_2112_, uint8_t v_collapsed_2113_, lean_object* v_tag_2114_, lean_object* v_msg_2115_, lean_object* v_toBind_2116_, lean_object* v___f_2117_, lean_object* v___f_2118_, lean_object* v___x_2119_, lean_object* v_inst_2120_, lean_object* v_toPure_2121_, lean_object* v___f_2122_, lean_object* v_opts_2123_){
_start:
{
uint8_t v_hasTrace_2124_; 
v_hasTrace_2124_ = lean_ctor_get_uint8(v_opts_2123_, sizeof(void*)*1);
if (v_hasTrace_2124_ == 0)
{
lean_dec_ref(v_opts_2123_);
lean_dec(v___f_2122_);
lean_dec(v_toPure_2121_);
lean_dec(v_inst_2120_);
lean_dec_ref(v___x_2119_);
lean_dec(v___f_2118_);
lean_dec(v___f_2117_);
lean_dec(v_toBind_2116_);
lean_dec(v_msg_2115_);
lean_dec_ref(v_tag_2114_);
lean_dec(v_cls_2112_);
lean_dec_ref(v___f_2111_);
lean_dec(v_inst_2110_);
lean_dec_ref(v_inst_2109_);
lean_dec_ref(v_inst_2108_);
lean_dec_ref(v_inst_2107_);
lean_dec_ref(v_inst_2106_);
return v_k_2105_;
}
else
{
lean_object* v_getInheritedTraceOptions_2125_; lean_object* v___x_2126_; lean_object* v___f_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v_getInheritedTraceOptions_2125_ = lean_ctor_get(v_inst_2106_, 2);
lean_inc(v_getInheritedTraceOptions_2125_);
v___x_2126_ = lean_box(v_collapsed_2113_);
lean_inc_n(v_toBind_2116_, 2);
v___f_2127_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__12___boxed), 19, 18);
lean_closure_set(v___f_2127_, 0, v_inst_2107_);
lean_closure_set(v___f_2127_, 1, v_inst_2108_);
lean_closure_set(v___f_2127_, 2, v_inst_2106_);
lean_closure_set(v___f_2127_, 3, v_inst_2109_);
lean_closure_set(v___f_2127_, 4, v_inst_2110_);
lean_closure_set(v___f_2127_, 5, v___f_2111_);
lean_closure_set(v___f_2127_, 6, v_cls_2112_);
lean_closure_set(v___f_2127_, 7, v___x_2126_);
lean_closure_set(v___f_2127_, 8, v_tag_2114_);
lean_closure_set(v___f_2127_, 9, v_opts_2123_);
lean_closure_set(v___f_2127_, 10, v_msg_2115_);
lean_closure_set(v___f_2127_, 11, v_toBind_2116_);
lean_closure_set(v___f_2127_, 12, v_k_2105_);
lean_closure_set(v___f_2127_, 13, v___f_2117_);
lean_closure_set(v___f_2127_, 14, v___f_2118_);
lean_closure_set(v___f_2127_, 15, v___x_2119_);
lean_closure_set(v___f_2127_, 16, v_inst_2120_);
lean_closure_set(v___f_2127_, 17, v_toPure_2121_);
v___x_2128_ = lean_apply_4(v_toBind_2116_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_2125_, v___f_2122_);
v___x_2129_ = lean_apply_4(v_toBind_2116_, lean_box(0), lean_box(0), v___x_2128_, v___f_2127_);
return v___x_2129_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13___boxed(lean_object** _args){
lean_object* v_k_2130_ = _args[0];
lean_object* v_inst_2131_ = _args[1];
lean_object* v_inst_2132_ = _args[2];
lean_object* v_inst_2133_ = _args[3];
lean_object* v_inst_2134_ = _args[4];
lean_object* v_inst_2135_ = _args[5];
lean_object* v___f_2136_ = _args[6];
lean_object* v_cls_2137_ = _args[7];
lean_object* v_collapsed_2138_ = _args[8];
lean_object* v_tag_2139_ = _args[9];
lean_object* v_msg_2140_ = _args[10];
lean_object* v_toBind_2141_ = _args[11];
lean_object* v___f_2142_ = _args[12];
lean_object* v___f_2143_ = _args[13];
lean_object* v___x_2144_ = _args[14];
lean_object* v_inst_2145_ = _args[15];
lean_object* v_toPure_2146_ = _args[16];
lean_object* v___f_2147_ = _args[17];
lean_object* v_opts_2148_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_2149_; lean_object* v_res_2150_; 
v_collapsed_boxed_2149_ = lean_unbox(v_collapsed_2138_);
v_res_2150_ = l_Lean_withTraceNode_x27___redArg___lam__13(v_k_2130_, v_inst_2131_, v_inst_2132_, v_inst_2133_, v_inst_2134_, v_inst_2135_, v___f_2136_, v_cls_2137_, v_collapsed_boxed_2149_, v_tag_2139_, v_msg_2140_, v_toBind_2141_, v___f_2142_, v___f_2143_, v___x_2144_, v_inst_2145_, v_toPure_2146_, v___f_2147_, v_opts_2148_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg(lean_object* v_inst_2152_, lean_object* v_inst_2153_, lean_object* v_inst_2154_, lean_object* v_inst_2155_, lean_object* v_inst_2156_, lean_object* v_inst_2157_, lean_object* v_inst_2158_, lean_object* v_cls_2159_, lean_object* v_k_2160_, uint8_t v_collapsed_2161_, lean_object* v_tag_2162_){
_start:
{
lean_object* v_toApplicative_2163_; lean_object* v_toFunctor_2164_; lean_object* v_toBind_2165_; lean_object* v_toPure_2166_; lean_object* v_map_2167_; lean_object* v___x_2168_; lean_object* v_getOptionsUnrestricted_2169_; lean_object* v___f_2170_; lean_object* v___f_2171_; lean_object* v___f_2172_; lean_object* v_msg_2173_; lean_object* v___f_2174_; lean_object* v___f_2175_; lean_object* v___x_2176_; lean_object* v___f_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; 
v_toApplicative_2163_ = lean_ctor_get(v_inst_2152_, 0);
v_toFunctor_2164_ = lean_ctor_get(v_toApplicative_2163_, 0);
v_toBind_2165_ = lean_ctor_get(v_inst_2152_, 1);
lean_inc_n(v_toBind_2165_, 3);
v_toPure_2166_ = lean_ctor_get(v_toApplicative_2163_, 1);
lean_inc_n(v_toPure_2166_, 5);
v_map_2167_ = lean_ctor_get(v_toFunctor_2164_, 0);
lean_inc(v_map_2167_);
v___x_2168_ = l_Lean_KVMap_instValueBool;
v_getOptionsUnrestricted_2169_ = lean_ctor_get(v_inst_2156_, 1);
lean_inc_n(v_getOptionsUnrestricted_2169_, 2);
lean_dec_ref(v_inst_2156_);
v___f_2170_ = ((lean_object*)(l_Lean_withTraceNode_x27___redArg___closed__0));
v___f_2171_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2171_, 0, v_toPure_2166_);
v___f_2172_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2172_, 0, v_toPure_2166_);
v_msg_2173_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__3), 2, 1);
lean_closure_set(v_msg_2173_, 0, v_toPure_2166_);
v___f_2174_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
lean_inc(v_cls_2159_);
v___f_2175_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_2175_, 0, v_toPure_2166_);
lean_closure_set(v___f_2175_, 1, v_cls_2159_);
lean_closure_set(v___f_2175_, 2, v_toBind_2165_);
lean_closure_set(v___f_2175_, 3, v_getOptionsUnrestricted_2169_);
v___x_2176_ = lean_box(v_collapsed_2161_);
v___f_2177_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_2177_, 0, v_k_2160_);
lean_closure_set(v___f_2177_, 1, v_inst_2153_);
lean_closure_set(v___f_2177_, 2, v_inst_2157_);
lean_closure_set(v___f_2177_, 3, v_inst_2152_);
lean_closure_set(v___f_2177_, 4, v_inst_2154_);
lean_closure_set(v___f_2177_, 5, v_inst_2155_);
lean_closure_set(v___f_2177_, 6, v___f_2174_);
lean_closure_set(v___f_2177_, 7, v_cls_2159_);
lean_closure_set(v___f_2177_, 8, v___x_2176_);
lean_closure_set(v___f_2177_, 9, v_tag_2162_);
lean_closure_set(v___f_2177_, 10, v_msg_2173_);
lean_closure_set(v___f_2177_, 11, v_toBind_2165_);
lean_closure_set(v___f_2177_, 12, v___f_2171_);
lean_closure_set(v___f_2177_, 13, v___f_2172_);
lean_closure_set(v___f_2177_, 14, v___x_2168_);
lean_closure_set(v___f_2177_, 15, v_inst_2158_);
lean_closure_set(v___f_2177_, 16, v_toPure_2166_);
lean_closure_set(v___f_2177_, 17, v___f_2175_);
v___x_2178_ = lean_apply_4(v_toBind_2165_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2169_, v___f_2177_);
v___x_2179_ = lean_apply_4(v_map_2167_, lean_box(0), lean_box(0), v___f_2170_, v___x_2178_);
return v___x_2179_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___boxed(lean_object* v_inst_2180_, lean_object* v_inst_2181_, lean_object* v_inst_2182_, lean_object* v_inst_2183_, lean_object* v_inst_2184_, lean_object* v_inst_2185_, lean_object* v_inst_2186_, lean_object* v_cls_2187_, lean_object* v_k_2188_, lean_object* v_collapsed_2189_, lean_object* v_tag_2190_){
_start:
{
uint8_t v_collapsed_boxed_2191_; lean_object* v_res_2192_; 
v_collapsed_boxed_2191_ = lean_unbox(v_collapsed_2189_);
v_res_2192_ = l_Lean_withTraceNode_x27___redArg(v_inst_2180_, v_inst_2181_, v_inst_2182_, v_inst_2183_, v_inst_2184_, v_inst_2185_, v_inst_2186_, v_cls_2187_, v_k_2188_, v_collapsed_boxed_2191_, v_tag_2190_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27(lean_object* v_00_u03b1_2193_, lean_object* v_m_2194_, lean_object* v_inst_2195_, lean_object* v_inst_2196_, lean_object* v_inst_2197_, lean_object* v_inst_2198_, lean_object* v_inst_2199_, lean_object* v_inst_2200_, lean_object* v_inst_2201_, lean_object* v_cls_2202_, lean_object* v_k_2203_, uint8_t v_collapsed_2204_, lean_object* v_tag_2205_){
_start:
{
lean_object* v_toApplicative_2206_; lean_object* v_toFunctor_2207_; lean_object* v_toBind_2208_; lean_object* v_toPure_2209_; lean_object* v_map_2210_; lean_object* v___x_2211_; lean_object* v_getOptionsUnrestricted_2212_; lean_object* v___f_2213_; lean_object* v___f_2214_; lean_object* v___f_2215_; lean_object* v_msg_2216_; lean_object* v___f_2217_; lean_object* v___f_2218_; lean_object* v___x_2219_; lean_object* v___f_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v_toApplicative_2206_ = lean_ctor_get(v_inst_2195_, 0);
v_toFunctor_2207_ = lean_ctor_get(v_toApplicative_2206_, 0);
v_toBind_2208_ = lean_ctor_get(v_inst_2195_, 1);
lean_inc_n(v_toBind_2208_, 3);
v_toPure_2209_ = lean_ctor_get(v_toApplicative_2206_, 1);
lean_inc_n(v_toPure_2209_, 5);
v_map_2210_ = lean_ctor_get(v_toFunctor_2207_, 0);
lean_inc(v_map_2210_);
v___x_2211_ = l_Lean_KVMap_instValueBool;
v_getOptionsUnrestricted_2212_ = lean_ctor_get(v_inst_2199_, 1);
lean_inc_n(v_getOptionsUnrestricted_2212_, 2);
lean_dec_ref(v_inst_2199_);
v___f_2213_ = ((lean_object*)(l_Lean_withTraceNode_x27___redArg___closed__0));
v___f_2214_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2214_, 0, v_toPure_2209_);
v___f_2215_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2215_, 0, v_toPure_2209_);
v_msg_2216_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__3), 2, 1);
lean_closure_set(v_msg_2216_, 0, v_toPure_2209_);
v___f_2217_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
lean_inc(v_cls_2202_);
v___f_2218_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_2218_, 0, v_toPure_2209_);
lean_closure_set(v___f_2218_, 1, v_cls_2202_);
lean_closure_set(v___f_2218_, 2, v_toBind_2208_);
lean_closure_set(v___f_2218_, 3, v_getOptionsUnrestricted_2212_);
v___x_2219_ = lean_box(v_collapsed_2204_);
v___f_2220_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_2220_, 0, v_k_2203_);
lean_closure_set(v___f_2220_, 1, v_inst_2196_);
lean_closure_set(v___f_2220_, 2, v_inst_2200_);
lean_closure_set(v___f_2220_, 3, v_inst_2195_);
lean_closure_set(v___f_2220_, 4, v_inst_2197_);
lean_closure_set(v___f_2220_, 5, v_inst_2198_);
lean_closure_set(v___f_2220_, 6, v___f_2217_);
lean_closure_set(v___f_2220_, 7, v_cls_2202_);
lean_closure_set(v___f_2220_, 8, v___x_2219_);
lean_closure_set(v___f_2220_, 9, v_tag_2205_);
lean_closure_set(v___f_2220_, 10, v_msg_2216_);
lean_closure_set(v___f_2220_, 11, v_toBind_2208_);
lean_closure_set(v___f_2220_, 12, v___f_2214_);
lean_closure_set(v___f_2220_, 13, v___f_2215_);
lean_closure_set(v___f_2220_, 14, v___x_2211_);
lean_closure_set(v___f_2220_, 15, v_inst_2201_);
lean_closure_set(v___f_2220_, 16, v_toPure_2209_);
lean_closure_set(v___f_2220_, 17, v___f_2218_);
v___x_2221_ = lean_apply_4(v_toBind_2208_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2212_, v___f_2220_);
v___x_2222_ = lean_apply_4(v_map_2210_, lean_box(0), lean_box(0), v___f_2213_, v___x_2221_);
return v___x_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___boxed(lean_object* v_00_u03b1_2223_, lean_object* v_m_2224_, lean_object* v_inst_2225_, lean_object* v_inst_2226_, lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_inst_2229_, lean_object* v_inst_2230_, lean_object* v_inst_2231_, lean_object* v_cls_2232_, lean_object* v_k_2233_, lean_object* v_collapsed_2234_, lean_object* v_tag_2235_){
_start:
{
uint8_t v_collapsed_boxed_2236_; lean_object* v_res_2237_; 
v_collapsed_boxed_2236_ = lean_unbox(v_collapsed_2234_);
v_res_2237_ = l_Lean_withTraceNode_x27(v_00_u03b1_2223_, v_m_2224_, v_inst_2225_, v_inst_2226_, v_inst_2227_, v_inst_2228_, v_inst_2229_, v_inst_2230_, v_inst_2231_, v_cls_2232_, v_k_2233_, v_collapsed_boxed_2236_, v_tag_2235_);
return v_res_2237_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__4(void){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___x_2246_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__3));
v___x_2247_ = l_Lean_mkAtom(v___x_2246_);
return v___x_2247_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__5(void){
_start:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2248_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__4, &l_Lean_registerTraceClass___auto__1___closed__4_once, _init_l_Lean_registerTraceClass___auto__1___closed__4);
v___x_2249_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2250_ = lean_array_push(v___x_2249_, v___x_2248_);
return v___x_2250_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__6(void){
_start:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2251_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__5, &l_Lean_registerTraceClass___auto__1___closed__5_once, _init_l_Lean_registerTraceClass___auto__1___closed__5);
v___x_2252_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__2));
v___x_2253_ = lean_box(2);
v___x_2254_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
lean_ctor_set(v___x_2254_, 1, v___x_2252_);
lean_ctor_set(v___x_2254_, 2, v___x_2251_);
return v___x_2254_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__7(void){
_start:
{
lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; 
v___x_2255_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__6, &l_Lean_registerTraceClass___auto__1___closed__6_once, _init_l_Lean_registerTraceClass___auto__1___closed__6);
v___x_2256_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13);
v___x_2257_ = lean_array_push(v___x_2256_, v___x_2255_);
return v___x_2257_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__8(void){
_start:
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2258_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__7, &l_Lean_registerTraceClass___auto__1___closed__7_once, _init_l_Lean_registerTraceClass___auto__1___closed__7);
v___x_2259_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11));
v___x_2260_ = lean_box(2);
v___x_2261_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2261_, 0, v___x_2260_);
lean_ctor_set(v___x_2261_, 1, v___x_2259_);
lean_ctor_set(v___x_2261_, 2, v___x_2258_);
return v___x_2261_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__9(void){
_start:
{
lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; 
v___x_2262_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__8, &l_Lean_registerTraceClass___auto__1___closed__8_once, _init_l_Lean_registerTraceClass___auto__1___closed__8);
v___x_2263_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2264_ = lean_array_push(v___x_2263_, v___x_2262_);
return v___x_2264_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__10(void){
_start:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2265_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__9, &l_Lean_registerTraceClass___auto__1___closed__9_once, _init_l_Lean_registerTraceClass___auto__1___closed__9);
v___x_2266_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2267_ = lean_box(2);
v___x_2268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
lean_ctor_set(v___x_2268_, 1, v___x_2266_);
lean_ctor_set(v___x_2268_, 2, v___x_2265_);
return v___x_2268_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__11(void){
_start:
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2269_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__10, &l_Lean_registerTraceClass___auto__1___closed__10_once, _init_l_Lean_registerTraceClass___auto__1___closed__10);
v___x_2270_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2271_ = lean_array_push(v___x_2270_, v___x_2269_);
return v___x_2271_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__12(void){
_start:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2272_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__11, &l_Lean_registerTraceClass___auto__1___closed__11_once, _init_l_Lean_registerTraceClass___auto__1___closed__11);
v___x_2273_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7));
v___x_2274_ = lean_box(2);
v___x_2275_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2274_);
lean_ctor_set(v___x_2275_, 1, v___x_2273_);
lean_ctor_set(v___x_2275_, 2, v___x_2272_);
return v___x_2275_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__13(void){
_start:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v___x_2276_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__12, &l_Lean_registerTraceClass___auto__1___closed__12_once, _init_l_Lean_registerTraceClass___auto__1___closed__12);
v___x_2277_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2278_ = lean_array_push(v___x_2277_, v___x_2276_);
return v___x_2278_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__14(void){
_start:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2279_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__13, &l_Lean_registerTraceClass___auto__1___closed__13_once, _init_l_Lean_registerTraceClass___auto__1___closed__13);
v___x_2280_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4));
v___x_2281_ = lean_box(2);
v___x_2282_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
lean_ctor_set(v___x_2282_, 1, v___x_2280_);
lean_ctor_set(v___x_2282_, 2, v___x_2279_);
return v___x_2282_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1(void){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__14, &l_Lean_registerTraceClass___auto__1___closed__14_once, _init_l_Lean_registerTraceClass___auto__1___closed__14);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2284_, lean_object* v_x_2285_){
_start:
{
if (!lean_is_scalar(v_x_2285_))
{
lean_object* v_key_2286_; lean_object* v_value_2287_; lean_object* v_tail_2288_; lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2314_; 
v_key_2286_ = lean_ctor_get(v_x_2285_, 0);
v_value_2287_ = lean_ctor_get(v_x_2285_, 1);
v_tail_2288_ = lean_ctor_get(v_x_2285_, 2);
v_isSharedCheck_2314_ = !lean_is_exclusive(v_x_2285_);
if (v_isSharedCheck_2314_ == 0)
{
v___x_2290_ = v_x_2285_;
v_isShared_2291_ = v_isSharedCheck_2314_;
goto v_resetjp_2289_;
}
else
{
lean_inc(v_tail_2288_);
lean_inc(v_value_2287_);
lean_inc(v_key_2286_);
lean_dec(v_x_2285_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2314_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v___x_2292_; uint64_t v___y_2294_; 
v___x_2292_ = lean_array_get_size(v_x_2284_);
if (lean_obj_tag(v_key_2286_) == 0)
{
uint64_t v___x_2312_; 
v___x_2312_ = 1723ULL;
v___y_2294_ = v___x_2312_;
goto v___jp_2293_;
}
else
{
uint64_t v_hash_2313_; 
v_hash_2313_ = lean_ctor_get_uint64(v_key_2286_, sizeof(void*)*2);
v___y_2294_ = v_hash_2313_;
goto v___jp_2293_;
}
v___jp_2293_:
{
uint64_t v___x_2295_; uint64_t v___x_2296_; uint64_t v_fold_2297_; uint64_t v___x_2298_; uint64_t v___x_2299_; uint64_t v___x_2300_; size_t v___x_2301_; size_t v___x_2302_; size_t v___x_2303_; size_t v___x_2304_; size_t v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2308_; 
v___x_2295_ = 32ULL;
v___x_2296_ = lean_uint64_shift_right(v___y_2294_, v___x_2295_);
v_fold_2297_ = lean_uint64_xor(v___y_2294_, v___x_2296_);
v___x_2298_ = 16ULL;
v___x_2299_ = lean_uint64_shift_right(v_fold_2297_, v___x_2298_);
v___x_2300_ = lean_uint64_xor(v_fold_2297_, v___x_2299_);
v___x_2301_ = lean_uint64_to_usize(v___x_2300_);
v___x_2302_ = lean_usize_of_nat(v___x_2292_);
v___x_2303_ = ((size_t)1ULL);
v___x_2304_ = lean_usize_sub(v___x_2302_, v___x_2303_);
v___x_2305_ = lean_usize_land(v___x_2301_, v___x_2304_);
v___x_2306_ = lean_array_uget_borrowed(v_x_2284_, v___x_2305_);
lean_inc(v___x_2306_);
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 2, v___x_2306_);
v___x_2308_ = v___x_2290_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v_key_2286_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_value_2287_);
lean_ctor_set(v_reuseFailAlloc_2311_, 2, v___x_2306_);
v___x_2308_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
lean_object* v___x_2309_; 
v___x_2309_ = lean_array_uset(v_x_2284_, v___x_2305_, v___x_2308_);
v_x_2284_ = v___x_2309_;
v_x_2285_ = v_tail_2288_;
goto _start;
}
}
}
}
else
{
return v_x_2284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(lean_object* v_i_2315_, lean_object* v_source_2316_, lean_object* v_target_2317_){
_start:
{
lean_object* v___x_2318_; uint8_t v___x_2319_; 
v___x_2318_ = lean_array_get_size(v_source_2316_);
v___x_2319_ = lean_nat_dec_lt(v_i_2315_, v___x_2318_);
if (v___x_2319_ == 0)
{
lean_dec_ref(v_source_2316_);
lean_dec(v_i_2315_);
return v_target_2317_;
}
else
{
lean_object* v_xs_2320_; lean_object* v_es_2321_; lean_object* v___x_2322_; lean_object* v_source_2323_; lean_object* v_target_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; 
v_xs_2320_ = lean_ensure_exclusive_array(v_source_2316_);
v_es_2321_ = lean_array_fget_borrowed(v_xs_2320_, v_i_2315_);
v___x_2322_ = lean_box(0);
v_source_2323_ = lean_array_fset_exclusive_no_dec(v_xs_2320_, v_i_2315_, v___x_2322_);
v_target_2324_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(v_target_2317_, v_es_2321_);
v___x_2325_ = lean_unsigned_to_nat(1u);
v___x_2326_ = lean_nat_add(v_i_2315_, v___x_2325_);
lean_dec(v_i_2315_);
v_i_2315_ = v___x_2326_;
v_source_2316_ = v_source_2323_;
v_target_2317_ = v_target_2324_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(lean_object* v_data_2328_){
_start:
{
lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v_nbuckets_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2329_ = lean_array_get_size(v_data_2328_);
v___x_2330_ = lean_unsigned_to_nat(2u);
v_nbuckets_2331_ = lean_nat_mul(v___x_2329_, v___x_2330_);
v___x_2332_ = lean_unsigned_to_nat(0u);
v___x_2333_ = lean_box(0);
v___x_2334_ = lean_mk_array(v_nbuckets_2331_, v___x_2333_);
v___x_2335_ = lean_array_propagate_mark(v_data_2328_, v___x_2334_);
v___x_2336_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(v___x_2332_, v_data_2328_, v___x_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(lean_object* v_m_2337_, lean_object* v_a_2338_, lean_object* v_b_2339_){
_start:
{
lean_object* v_size_2340_; lean_object* v_buckets_2341_; lean_object* v___x_2342_; uint64_t v___y_2344_; 
v_size_2340_ = lean_ctor_get(v_m_2337_, 0);
v_buckets_2341_ = lean_ctor_get(v_m_2337_, 1);
v___x_2342_ = lean_array_get_size(v_buckets_2341_);
if (lean_obj_tag(v_a_2338_) == 0)
{
uint64_t v___x_2381_; 
v___x_2381_ = 1723ULL;
v___y_2344_ = v___x_2381_;
goto v___jp_2343_;
}
else
{
uint64_t v_hash_2382_; 
v_hash_2382_ = lean_ctor_get_uint64(v_a_2338_, sizeof(void*)*2);
v___y_2344_ = v_hash_2382_;
goto v___jp_2343_;
}
v___jp_2343_:
{
uint64_t v___x_2345_; uint64_t v___x_2346_; uint64_t v_fold_2347_; uint64_t v___x_2348_; uint64_t v___x_2349_; uint64_t v___x_2350_; size_t v___x_2351_; size_t v___x_2352_; size_t v___x_2353_; size_t v___x_2354_; size_t v___x_2355_; lean_object* v_bkt_2356_; uint8_t v___x_2357_; 
v___x_2345_ = 32ULL;
v___x_2346_ = lean_uint64_shift_right(v___y_2344_, v___x_2345_);
v_fold_2347_ = lean_uint64_xor(v___y_2344_, v___x_2346_);
v___x_2348_ = 16ULL;
v___x_2349_ = lean_uint64_shift_right(v_fold_2347_, v___x_2348_);
v___x_2350_ = lean_uint64_xor(v_fold_2347_, v___x_2349_);
v___x_2351_ = lean_uint64_to_usize(v___x_2350_);
v___x_2352_ = lean_usize_of_nat(v___x_2342_);
v___x_2353_ = ((size_t)1ULL);
v___x_2354_ = lean_usize_sub(v___x_2352_, v___x_2353_);
v___x_2355_ = lean_usize_land(v___x_2351_, v___x_2354_);
v_bkt_2356_ = lean_array_uget_borrowed(v_buckets_2341_, v___x_2355_);
v___x_2357_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(v_a_2338_, v_bkt_2356_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2378_; 
lean_inc_ref(v_buckets_2341_);
lean_inc(v_size_2340_);
v_isSharedCheck_2378_ = !lean_is_exclusive(v_m_2337_);
if (v_isSharedCheck_2378_ == 0)
{
lean_object* v_unused_2379_; lean_object* v_unused_2380_; 
v_unused_2379_ = lean_ctor_get(v_m_2337_, 1);
lean_dec(v_unused_2379_);
v_unused_2380_ = lean_ctor_get(v_m_2337_, 0);
lean_dec(v_unused_2380_);
v___x_2359_ = v_m_2337_;
v_isShared_2360_ = v_isSharedCheck_2378_;
goto v_resetjp_2358_;
}
else
{
lean_dec(v_m_2337_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2378_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v___x_2361_; lean_object* v_size_x27_2362_; lean_object* v___x_2363_; lean_object* v_buckets_x27_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v___x_2361_ = lean_unsigned_to_nat(1u);
v_size_x27_2362_ = lean_nat_add(v_size_2340_, v___x_2361_);
lean_dec(v_size_2340_);
lean_inc(v_bkt_2356_);
v___x_2363_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2363_, 0, v_a_2338_);
lean_ctor_set(v___x_2363_, 1, v_b_2339_);
lean_ctor_set(v___x_2363_, 2, v_bkt_2356_);
v_buckets_x27_2364_ = lean_array_uset(v_buckets_2341_, v___x_2355_, v___x_2363_);
v___x_2365_ = lean_unsigned_to_nat(4u);
v___x_2366_ = lean_nat_mul(v_size_x27_2362_, v___x_2365_);
v___x_2367_ = lean_unsigned_to_nat(3u);
v___x_2368_ = lean_nat_div(v___x_2366_, v___x_2367_);
lean_dec(v___x_2366_);
v___x_2369_ = lean_array_get_size(v_buckets_x27_2364_);
v___x_2370_ = lean_nat_dec_le(v___x_2368_, v___x_2369_);
lean_dec(v___x_2368_);
if (v___x_2370_ == 0)
{
lean_object* v_val_2371_; lean_object* v___x_2373_; 
v_val_2371_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(v_buckets_x27_2364_);
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 1, v_val_2371_);
lean_ctor_set(v___x_2359_, 0, v_size_x27_2362_);
v___x_2373_ = v___x_2359_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v_size_x27_2362_);
lean_ctor_set(v_reuseFailAlloc_2374_, 1, v_val_2371_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
else
{
lean_object* v___x_2376_; 
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 1, v_buckets_x27_2364_);
lean_ctor_set(v___x_2359_, 0, v_size_x27_2362_);
v___x_2376_ = v___x_2359_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v_size_x27_2362_);
lean_ctor_set(v_reuseFailAlloc_2377_, 1, v_buckets_x27_2364_);
v___x_2376_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
return v___x_2376_;
}
}
}
}
else
{
lean_dec(v_b_2339_);
lean_dec(v_a_2338_);
return v_m_2337_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTraceClass(lean_object* v_traceClassName_2386_, uint8_t v_inherited_2387_, lean_object* v_ref_2388_){
_start:
{
lean_object* v___x_2390_; lean_object* v_optionName_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2390_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v_optionName_2391_ = l_Lean_Name_append(v___x_2390_, v_traceClassName_2386_);
v___x_2392_ = ((lean_object*)(l_Lean_registerTraceClass___closed__0));
v___x_2393_ = ((lean_object*)(l_Lean_registerTraceClass___closed__1));
v___x_2394_ = lean_box(0);
lean_inc_n(v_optionName_2391_, 2);
v___x_2395_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2395_, 0, v_optionName_2391_);
lean_ctor_set(v___x_2395_, 1, v_ref_2388_);
lean_ctor_set(v___x_2395_, 2, v___x_2392_);
lean_ctor_set(v___x_2395_, 3, v___x_2393_);
lean_ctor_set(v___x_2395_, 4, v___x_2394_);
v___x_2396_ = lean_register_option(v_optionName_2391_, v___x_2395_);
if (lean_ptr_tag(v___x_2396_) == 0)
{
lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2412_; 
v_isSharedCheck_2412_ = !lean_is_exclusive(v___x_2396_);
if (v_isSharedCheck_2412_ == 0)
{
lean_object* v_unused_2413_; 
v_unused_2413_ = lean_ctor_get(v___x_2396_, 0);
lean_dec(v_unused_2413_);
v___x_2398_ = v___x_2396_;
v_isShared_2399_ = v_isSharedCheck_2412_;
goto v_resetjp_2397_;
}
else
{
lean_dec(v___x_2396_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2412_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
if (v_inherited_2387_ == 0)
{
lean_object* v___x_2400_; lean_object* v___x_2402_; 
lean_dec(v_optionName_2391_);
v___x_2400_ = lean_box(0);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 0, v___x_2400_);
v___x_2402_ = v___x_2398_;
goto v_reusejp_2401_;
}
else
{
lean_object* v_reuseFailAlloc_2403_; 
v_reuseFailAlloc_2403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2403_, 0, v___x_2400_);
v___x_2402_ = v_reuseFailAlloc_2403_;
goto v_reusejp_2401_;
}
v_reusejp_2401_:
{
return v___x_2402_;
}
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2410_; 
v___x_2404_ = l_Lean_inheritedTraceOptions;
v___x_2405_ = lean_st_ref_take(v___x_2404_);
v___x_2406_ = lean_box(0);
v___x_2407_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(v___x_2405_, v_optionName_2391_, v___x_2406_);
v___x_2408_ = lean_st_ref_put(v___x_2404_, v___x_2407_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 0, v___x_2408_);
v___x_2410_ = v___x_2398_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v___x_2408_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
return v___x_2410_;
}
}
}
}
else
{
lean_dec(v_optionName_2391_);
return v___x_2396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTraceClass___boxed(lean_object* v_traceClassName_2414_, lean_object* v_inherited_2415_, lean_object* v_ref_2416_, lean_object* v_a_2417_){
_start:
{
uint8_t v_inherited_boxed_2418_; lean_object* v_res_2419_; 
v_inherited_boxed_2418_ = lean_unbox(v_inherited_2415_);
v_res_2419_ = l_Lean_registerTraceClass(v_traceClassName_2414_, v_inherited_boxed_2418_, v_ref_2416_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0(lean_object* v_00_u03b2_2420_, lean_object* v_m_2421_, lean_object* v_a_2422_, lean_object* v_b_2423_){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(v_m_2421_, v_a_2422_, v_b_2423_);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0(lean_object* v_00_u03b2_2425_, lean_object* v_data_2426_){
_start:
{
lean_object* v___x_2427_; 
v___x_2427_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(v_data_2426_);
return v___x_2427_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2428_, lean_object* v_i_2429_, lean_object* v_source_2430_, lean_object* v_target_2431_){
_start:
{
lean_object* v___x_2432_; 
v___x_2432_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(v_i_2429_, v_source_2430_, v_target_2431_);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2433_, lean_object* v_x_2434_, lean_object* v_x_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2434_, v_x_2435_);
return v___x_2436_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8(void){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2446_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__0));
v___x_2447_ = l_String_toRawSubstring_x27(v___x_2446_);
return v___x_2447_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14(void){
_start:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2453_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__13));
v___x_2454_ = l_String_toRawSubstring_x27(v___x_2453_);
return v___x_2454_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19(void){
_start:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__18));
v___x_2460_ = l_String_toRawSubstring_x27(v___x_2459_);
return v___x_2460_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31(void){
_start:
{
lean_object* v___x_2488_; 
v___x_2488_ = l_Array_mkArray0___redArg();
return v___x_2488_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41(void){
_start:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
v___x_2514_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40));
v___x_2515_ = l_String_toRawSubstring_x27(v___x_2514_);
return v___x_2515_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58(void){
_start:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2550_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57));
v___x_2551_ = l_String_toRawSubstring_x27(v___x_2550_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(lean_object* v_id_2573_, lean_object* v_s_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_){
_start:
{
lean_object* v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v_msg_2674_; lean_object* v_quotContext_2675_; lean_object* v_currMacroScope_2676_; lean_object* v_ref_2677_; lean_object* v___y_2678_; lean_object* v___x_2724_; lean_object* v___x_2725_; uint8_t v___x_2726_; 
lean_inc(v_s_2574_);
v___x_2724_ = l_Lean_Syntax_getKind(v_s_2574_);
v___x_2725_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__49));
v___x_2726_ = lean_name_eq(v___x_2724_, v___x_2725_);
lean_dec(v___x_2724_);
if (v___x_2726_ == 0)
{
lean_object* v_quotContext_2727_; lean_object* v_currMacroScope_2728_; lean_object* v_ref_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; 
v_quotContext_2727_ = lean_ctor_get(v_a_2575_, 1);
v_currMacroScope_2728_ = lean_ctor_get(v_a_2575_, 2);
v_ref_2729_ = lean_ctor_get(v_a_2575_, 5);
v___x_2730_ = l_Lean_SourceInfo_fromRef(v_ref_2729_, v___x_2726_);
v___x_2731_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51));
v___x_2732_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52));
v___x_2733_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5));
lean_inc_n(v___x_2730_, 8);
v___x_2734_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2730_);
lean_ctor_set(v___x_2734_, 1, v___x_2733_);
v___x_2735_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7));
v___x_2736_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8);
v___x_2737_ = lean_box(0);
lean_inc_n(v_currMacroScope_2728_, 3);
lean_inc_n(v_quotContext_2727_, 3);
v___x_2738_ = l_Lean_addMacroScope(v_quotContext_2727_, v___x_2737_, v_currMacroScope_2728_);
v___x_2739_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__55));
v___x_2740_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2730_);
lean_ctor_set(v___x_2740_, 1, v___x_2736_);
lean_ctor_set(v___x_2740_, 2, v___x_2738_);
lean_ctor_set(v___x_2740_, 3, v___x_2739_);
v___x_2741_ = l_Lean_Syntax_node1(v___x_2730_, v___x_2735_, v___x_2740_);
v___x_2742_ = l_Lean_Syntax_node2(v___x_2730_, v___x_2732_, v___x_2734_, v___x_2741_);
v___x_2743_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__56));
v___x_2744_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2744_, 0, v___x_2730_);
lean_ctor_set(v___x_2744_, 1, v___x_2743_);
v___x_2745_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2746_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58);
v___x_2747_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__59));
v___x_2748_ = l_Lean_addMacroScope(v_quotContext_2727_, v___x_2747_, v_currMacroScope_2728_);
v___x_2749_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__64));
v___x_2750_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2750_, 0, v___x_2730_);
lean_ctor_set(v___x_2750_, 1, v___x_2746_);
lean_ctor_set(v___x_2750_, 2, v___x_2748_);
lean_ctor_set(v___x_2750_, 3, v___x_2749_);
v___x_2751_ = l_Lean_Syntax_node1(v___x_2730_, v___x_2745_, v___x_2750_);
v___x_2752_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16));
v___x_2753_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2753_, 0, v___x_2730_);
lean_ctor_set(v___x_2753_, 1, v___x_2752_);
v___x_2754_ = l_Lean_Syntax_node5(v___x_2730_, v___x_2731_, v___x_2742_, v_s_2574_, v___x_2744_, v___x_2751_, v___x_2753_);
v_msg_2674_ = v___x_2754_;
v_quotContext_2675_ = v_quotContext_2727_;
v_currMacroScope_2676_ = v_currMacroScope_2728_;
v_ref_2677_ = v_ref_2729_;
v___y_2678_ = v_a_2576_;
goto v___jp_2673_;
}
else
{
lean_object* v_quotContext_2755_; lean_object* v_currMacroScope_2756_; lean_object* v_ref_2757_; uint8_t v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v_quotContext_2755_ = lean_ctor_get(v_a_2575_, 1);
v_currMacroScope_2756_ = lean_ctor_get(v_a_2575_, 2);
v_ref_2757_ = lean_ctor_get(v_a_2575_, 5);
v___x_2758_ = 0;
v___x_2759_ = l_Lean_SourceInfo_fromRef(v_ref_2757_, v___x_2758_);
v___x_2760_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66));
v___x_2761_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__67));
lean_inc(v___x_2759_);
v___x_2762_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2759_);
lean_ctor_set(v___x_2762_, 1, v___x_2761_);
v___x_2763_ = l_Lean_Syntax_node2(v___x_2759_, v___x_2760_, v___x_2762_, v_s_2574_);
lean_inc(v_currMacroScope_2756_);
lean_inc(v_quotContext_2755_);
v_msg_2674_ = v___x_2763_;
v_quotContext_2675_ = v_quotContext_2755_;
v_currMacroScope_2676_ = v_currMacroScope_2756_;
v_ref_2677_ = v_ref_2757_;
v___y_2678_ = v_a_2576_;
goto v___jp_2673_;
}
v___jp_2577_:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
lean_inc_n(v___y_2600_, 8);
lean_inc(v___y_2586_);
lean_inc_n(v___y_2597_, 30);
v___x_2602_ = l_Lean_Syntax_node5(v___y_2597_, v___y_2586_, v___y_2588_, v___y_2600_, v___y_2600_, v___y_2579_, v___y_2601_);
lean_inc(v___y_2581_);
v___x_2603_ = l_Lean_Syntax_node1(v___y_2597_, v___y_2581_, v___x_2602_);
lean_inc(v___y_2582_);
v___x_2604_ = l_Lean_Syntax_node4(v___y_2597_, v___y_2582_, v___y_2593_, v___y_2600_, v___y_2595_, v___x_2603_);
lean_inc_n(v___y_2580_, 3);
v___x_2605_ = l_Lean_Syntax_node2(v___y_2597_, v___y_2580_, v___x_2604_, v___y_2600_);
v___x_2606_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__0));
lean_inc_ref_n(v___y_2592_, 7);
lean_inc_ref_n(v___y_2599_, 7);
lean_inc_ref_n(v___y_2598_, 10);
v___x_2607_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2606_);
v___x_2608_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__1));
v___x_2609_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2609_, 0, v___y_2597_);
lean_ctor_set(v___x_2609_, 1, v___x_2608_);
v___x_2610_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__2));
v___x_2611_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2610_);
v___x_2612_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__3));
v___x_2613_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2612_);
v___x_2614_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4));
v___x_2615_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2614_);
v___x_2616_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5));
v___x_2617_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___y_2597_);
lean_ctor_set(v___x_2617_, 1, v___x_2616_);
v___x_2618_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7));
v___x_2619_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8);
v___x_2620_ = lean_box(0);
lean_inc_n(v___y_2589_, 2);
lean_inc_n(v___y_2590_, 2);
v___x_2621_ = l_Lean_addMacroScope(v___y_2590_, v___x_2620_, v___y_2589_);
v___x_2622_ = l_Lean_Name_mkStr1(v___y_2598_);
v___x_2623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2622_);
lean_inc_n(v___y_2594_, 2);
v___x_2624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2623_);
lean_ctor_set(v___x_2624_, 1, v___y_2594_);
v___x_2625_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2625_, 0, v___y_2597_);
lean_ctor_set(v___x_2625_, 1, v___x_2619_);
lean_ctor_set(v___x_2625_, 2, v___x_2621_);
lean_ctor_set(v___x_2625_, 3, v___x_2624_);
v___x_2626_ = l_Lean_Syntax_node1(v___y_2597_, v___x_2618_, v___x_2625_);
v___x_2627_ = l_Lean_Syntax_node2(v___y_2597_, v___x_2615_, v___x_2617_, v___x_2626_);
v___x_2628_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__9));
v___x_2629_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2628_);
v___x_2630_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__10));
v___x_2631_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2631_, 0, v___y_2597_);
lean_ctor_set(v___x_2631_, 1, v___x_2630_);
v___x_2632_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__11));
v___x_2633_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2632_);
v___x_2634_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__12));
v___x_2635_ = l_Lean_Name_mkStr4(v___y_2598_, v___y_2599_, v___y_2592_, v___x_2634_);
v___x_2636_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14);
v___x_2637_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__15));
v___x_2638_ = l_Lean_Name_mkStr2(v___y_2598_, v___x_2637_);
lean_inc(v___x_2638_);
v___x_2639_ = l_Lean_addMacroScope(v___y_2590_, v___x_2638_, v___y_2589_);
v___x_2640_ = lean_box(0);
v___x_2641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2641_, 0, v___x_2638_);
lean_ctor_set(v___x_2641_, 1, v___x_2640_);
v___x_2642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
lean_ctor_set(v___x_2642_, 1, v___y_2594_);
v___x_2643_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2643_, 0, v___y_2597_);
lean_ctor_set(v___x_2643_, 1, v___x_2636_);
lean_ctor_set(v___x_2643_, 2, v___x_2639_);
lean_ctor_set(v___x_2643_, 3, v___x_2642_);
lean_inc(v___y_2585_);
lean_inc_n(v___y_2596_, 4);
v___x_2644_ = l_Lean_Syntax_node1(v___y_2597_, v___y_2596_, v___y_2585_);
lean_inc(v___x_2635_);
v___x_2645_ = l_Lean_Syntax_node2(v___y_2597_, v___x_2635_, v___x_2643_, v___x_2644_);
lean_inc(v___x_2633_);
v___x_2646_ = l_Lean_Syntax_node1(v___y_2597_, v___x_2633_, v___x_2645_);
v___x_2647_ = l_Lean_Syntax_node2(v___y_2597_, v___x_2629_, v___x_2631_, v___x_2646_);
v___x_2648_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16));
v___x_2649_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2649_, 0, v___y_2597_);
lean_ctor_set(v___x_2649_, 1, v___x_2648_);
v___x_2650_ = l_Lean_Syntax_node3(v___y_2597_, v___x_2613_, v___x_2627_, v___x_2647_, v___x_2649_);
v___x_2651_ = l_Lean_Syntax_node2(v___y_2597_, v___x_2611_, v___y_2600_, v___x_2650_);
v___x_2652_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__17));
v___x_2653_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2653_, 0, v___y_2597_);
lean_ctor_set(v___x_2653_, 1, v___x_2652_);
v___x_2654_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19);
v___x_2655_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__20));
v___x_2656_ = l_Lean_Name_mkStr2(v___y_2598_, v___x_2655_);
lean_inc(v___x_2656_);
v___x_2657_ = l_Lean_addMacroScope(v___y_2590_, v___x_2656_, v___y_2589_);
v___x_2658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2658_, 0, v___x_2656_);
lean_ctor_set(v___x_2658_, 1, v___x_2640_);
v___x_2659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2658_);
lean_ctor_set(v___x_2659_, 1, v___y_2594_);
v___x_2660_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2660_, 0, v___y_2597_);
lean_ctor_set(v___x_2660_, 1, v___x_2654_);
lean_ctor_set(v___x_2660_, 2, v___x_2657_);
lean_ctor_set(v___x_2660_, 3, v___x_2659_);
v___x_2661_ = l_Lean_Syntax_node2(v___y_2597_, v___y_2596_, v___y_2585_, v___y_2591_);
v___x_2662_ = l_Lean_Syntax_node2(v___y_2597_, v___x_2635_, v___x_2660_, v___x_2661_);
v___x_2663_ = l_Lean_Syntax_node1(v___y_2597_, v___x_2633_, v___x_2662_);
v___x_2664_ = l_Lean_Syntax_node2(v___y_2597_, v___y_2580_, v___x_2663_, v___y_2600_);
v___x_2665_ = l_Lean_Syntax_node1(v___y_2597_, v___y_2596_, v___x_2664_);
lean_inc_n(v___y_2583_, 2);
v___x_2666_ = l_Lean_Syntax_node1(v___y_2597_, v___y_2583_, v___x_2665_);
v___x_2667_ = l_Lean_Syntax_node6(v___y_2597_, v___x_2607_, v___x_2609_, v___x_2651_, v___x_2653_, v___x_2666_, v___y_2600_, v___y_2600_);
v___x_2668_ = l_Lean_Syntax_node2(v___y_2597_, v___y_2580_, v___x_2667_, v___y_2600_);
v___x_2669_ = l_Lean_Syntax_node2(v___y_2597_, v___y_2596_, v___x_2605_, v___x_2668_);
v___x_2670_ = l_Lean_Syntax_node1(v___y_2597_, v___y_2583_, v___x_2669_);
lean_inc(v___y_2578_);
v___x_2671_ = l_Lean_Syntax_node2(v___y_2597_, v___y_2578_, v___y_2587_, v___x_2670_);
v___x_2672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2671_);
lean_ctor_set(v___x_2672_, 1, v___y_2584_);
return v___x_2672_;
}
v___jp_2673_:
{
uint8_t v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2679_ = 0;
v___x_2680_ = l_Lean_SourceInfo_fromRef(v_ref_2677_, v___x_2679_);
v___x_2681_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0));
v___x_2682_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1));
v___x_2683_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__0));
v___x_2684_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22));
v___x_2685_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__23));
lean_inc_n(v___x_2680_, 7);
v___x_2686_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2680_);
lean_ctor_set(v___x_2686_, 1, v___x_2685_);
v___x_2687_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25));
v___x_2688_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2689_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27));
v___x_2690_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29));
v___x_2691_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__30));
v___x_2692_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2692_, 0, v___x_2680_);
lean_ctor_set(v___x_2692_, 1, v___x_2691_);
v___x_2693_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31);
v___x_2694_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2694_, 0, v___x_2680_);
lean_ctor_set(v___x_2694_, 1, v___x_2688_);
lean_ctor_set(v___x_2694_, 2, v___x_2693_);
v___x_2695_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33));
lean_inc_ref(v___x_2694_);
v___x_2696_ = l_Lean_Syntax_node1(v___x_2680_, v___x_2695_, v___x_2694_);
v___x_2697_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35));
v___x_2698_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37));
v___x_2699_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39));
v___x_2700_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41);
v___x_2701_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__42));
lean_inc(v_currMacroScope_2676_);
lean_inc(v_quotContext_2675_);
v___x_2702_ = l_Lean_addMacroScope(v_quotContext_2675_, v___x_2701_, v_currMacroScope_2676_);
v___x_2703_ = lean_box(0);
v___x_2704_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2680_);
lean_ctor_set(v___x_2704_, 1, v___x_2700_);
lean_ctor_set(v___x_2704_, 2, v___x_2702_);
lean_ctor_set(v___x_2704_, 3, v___x_2703_);
lean_inc_ref(v___x_2704_);
v___x_2705_ = l_Lean_Syntax_node1(v___x_2680_, v___x_2699_, v___x_2704_);
v___x_2706_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__43));
v___x_2707_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2707_, 0, v___x_2680_);
lean_ctor_set(v___x_2707_, 1, v___x_2706_);
v___x_2708_ = l_Lean_Syntax_getId(v_id_2573_);
v___x_2709_ = l_Lean_Name_eraseMacroScopes(v___x_2708_);
lean_dec(v___x_2708_);
lean_inc(v___x_2709_);
v___x_2710_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_2703_, v___x_2709_);
if (!lean_is_scalar(v___x_2710_))
{
lean_object* v_val_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; 
lean_dec(v___x_2709_);
v_val_2712_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_val_2712_);
lean_dec_ref_known(v___x_2710_, 1);
v___x_2713_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45));
v___x_2714_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__46));
v___x_2715_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__47));
v___x_2716_ = lean_string_intercalate(v___x_2715_, v_val_2712_);
v___x_2717_ = lean_string_append(v___x_2714_, v___x_2716_);
lean_dec_ref(v___x_2716_);
v___x_2718_ = lean_box(2);
v___x_2719_ = l_Lean_Syntax_mkNameLit(v___x_2717_, v___x_2718_);
v___x_2720_ = lean_unsigned_to_nat(1u);
v___x_2721_ = lean_mk_empty_array_with_capacity(v___x_2720_);
v___x_2722_ = lean_array_push(v___x_2721_, v___x_2719_);
v___x_2723_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2723_, 0, v___x_2718_);
lean_ctor_set(v___x_2723_, 1, v___x_2713_);
lean_ctor_set(v___x_2723_, 2, v___x_2722_);
v___y_2578_ = v___x_2684_;
v___y_2579_ = v___x_2707_;
v___y_2580_ = v___x_2689_;
v___y_2581_ = v___x_2697_;
v___y_2582_ = v___x_2690_;
v___y_2583_ = v___x_2687_;
v___y_2584_ = v___y_2678_;
v___y_2585_ = v___x_2704_;
v___y_2586_ = v___x_2698_;
v___y_2587_ = v___x_2686_;
v___y_2588_ = v___x_2705_;
v___y_2589_ = v_currMacroScope_2676_;
v___y_2590_ = v_quotContext_2675_;
v___y_2591_ = v_msg_2674_;
v___y_2592_ = v___x_2683_;
v___y_2593_ = v___x_2692_;
v___y_2594_ = v___x_2703_;
v___y_2595_ = v___x_2696_;
v___y_2596_ = v___x_2688_;
v___y_2597_ = v___x_2680_;
v___y_2598_ = v___x_2681_;
v___y_2599_ = v___x_2682_;
v___y_2600_ = v___x_2694_;
v___y_2601_ = v___x_2723_;
goto v___jp_2577_;
}
else
{
lean_object* v___x_2711_; 
v___x_2711_ = l_Lean_quoteNameMk(v___x_2709_);
v___y_2578_ = v___x_2684_;
v___y_2579_ = v___x_2707_;
v___y_2580_ = v___x_2689_;
v___y_2581_ = v___x_2697_;
v___y_2582_ = v___x_2690_;
v___y_2583_ = v___x_2687_;
v___y_2584_ = v___y_2678_;
v___y_2585_ = v___x_2704_;
v___y_2586_ = v___x_2698_;
v___y_2587_ = v___x_2686_;
v___y_2588_ = v___x_2705_;
v___y_2589_ = v_currMacroScope_2676_;
v___y_2590_ = v_quotContext_2675_;
v___y_2591_ = v_msg_2674_;
v___y_2592_ = v___x_2683_;
v___y_2593_ = v___x_2692_;
v___y_2594_ = v___x_2703_;
v___y_2595_ = v___x_2696_;
v___y_2596_ = v___x_2688_;
v___y_2597_ = v___x_2680_;
v___y_2598_ = v___x_2681_;
v___y_2599_ = v___x_2682_;
v___y_2600_ = v___x_2694_;
v___y_2601_ = v___x_2711_;
goto v___jp_2577_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___boxed(lean_object* v_id_2764_, lean_object* v_s_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_){
_start:
{
lean_object* v_res_2768_; 
v_res_2768_ = l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(v_id_2764_, v_s_2765_, v_a_2766_, v_a_2767_);
lean_dec_ref(v_a_2766_);
lean_dec(v_id_2764_);
return v_res_2768_;
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(lean_object* v_x_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_){
_start:
{
lean_object* v___x_2826_; uint8_t v___x_2827_; 
v___x_2826_ = ((lean_object*)(l_Lean_doElemTrace_x5b___x5d_____00__closed__1));
lean_inc(v_x_2823_);
v___x_2827_ = l_Lean_Syntax_isOfKind(v_x_2823_, v___x_2826_);
if (v___x_2827_ == 0)
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
lean_dec(v_x_2823_);
v___x_2828_ = lean_box(1);
v___x_2829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2829_, 0, v___x_2828_);
lean_ctor_set(v___x_2829_, 1, v_a_2825_);
return v___x_2829_;
}
else
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v_a_2835_; lean_object* v_a_2836_; lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2843_; 
v___x_2830_ = lean_unsigned_to_nat(1u);
v___x_2831_ = l_Lean_Syntax_getArg(v_x_2823_, v___x_2830_);
v___x_2832_ = lean_unsigned_to_nat(3u);
v___x_2833_ = l_Lean_Syntax_getArg(v_x_2823_, v___x_2832_);
lean_dec(v_x_2823_);
v___x_2834_ = l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(v___x_2831_, v___x_2833_, v_a_2824_, v_a_2825_);
lean_dec(v___x_2831_);
v_a_2835_ = lean_ctor_get(v___x_2834_, 0);
v_a_2836_ = lean_ctor_get(v___x_2834_, 1);
v_isSharedCheck_2843_ = !lean_is_exclusive(v___x_2834_);
if (v_isSharedCheck_2843_ == 0)
{
v___x_2838_ = v___x_2834_;
v_isShared_2839_ = v_isSharedCheck_2843_;
goto v_resetjp_2837_;
}
else
{
lean_inc(v_a_2836_);
lean_inc(v_a_2835_);
lean_dec(v___x_2834_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2843_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
lean_object* v___x_2841_; 
if (v_isShared_2839_ == 0)
{
v___x_2841_ = v___x_2838_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v_a_2835_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v_a_2836_);
v___x_2841_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
return v___x_2841_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1___boxed(lean_object* v_x_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_){
_start:
{
lean_object* v_res_2847_; 
v_res_2847_ = l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(v_x_2844_, v_a_2845_, v_a_2846_);
lean_dec_ref(v_a_2845_);
return v_res_2847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(lean_object* v_inst_2848_, lean_object* v_inst_2849_, lean_object* v_inst_2850_, lean_object* v_inst_2851_, lean_object* v_always_2852_, lean_object* v_inst_2853_, lean_object* v_cls_2854_, uint8_t v_collapsed_2855_, lean_object* v_tag_2856_, lean_object* v_opts_2857_, uint8_t v_clsEnabled_2858_, lean_object* v_oldTraces_2859_, lean_object* v_ref_2860_, lean_object* v_msg_2861_, lean_object* v_resStartStop_2862_){
_start:
{
lean_object* v___x_2863_; lean_object* v_toBind_2864_; lean_object* v___x_2865_; lean_object* v_snd_2866_; lean_object* v_fst_2867_; lean_object* v_fst_2868_; lean_object* v_snd_2869_; lean_object* v___f_2870_; lean_object* v___f_2871_; lean_object* v_data_2873_; lean_object* v___x_2876_; lean_object* v___x_2877_; uint8_t v___y_2888_; double v___y_2893_; uint8_t v___x_2898_; 
v___x_2863_ = l_Lean_KVMap_instValueBool;
v_toBind_2864_ = lean_ctor_get(v_inst_2848_, 1);
lean_inc(v_toBind_2864_);
v___x_2865_ = l_instMonadExceptOfMonadExceptOf___redArg(v_always_2852_);
v_snd_2866_ = lean_ctor_get(v_resStartStop_2862_, 1);
lean_inc(v_snd_2866_);
v_fst_2867_ = lean_ctor_get(v_resStartStop_2862_, 0);
lean_inc_n(v_fst_2867_, 2);
lean_dec_ref(v_resStartStop_2862_);
v_fst_2868_ = lean_ctor_get(v_snd_2866_, 0);
lean_inc(v_fst_2868_);
v_snd_2869_ = lean_ctor_get(v_snd_2866_, 1);
lean_inc(v_snd_2869_);
lean_dec(v_snd_2866_);
lean_inc_ref(v_oldTraces_2859_);
v___f_2870_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2870_, 0, v_oldTraces_2859_);
lean_inc_ref(v_inst_2848_);
v___f_2871_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2871_, 0, v_inst_2848_);
lean_closure_set(v___f_2871_, 1, v___x_2865_);
lean_closure_set(v___f_2871_, 2, v_fst_2867_);
v___x_2876_ = l_Lean_trace_profiler;
v___x_2877_ = l_Lean_Option_get___redArg(v___x_2863_, v_opts_2857_, v___x_2876_);
v___x_2898_ = lean_unbox(v___x_2877_);
if (v___x_2898_ == 0)
{
uint8_t v___x_2899_; 
v___x_2899_ = lean_unbox(v___x_2877_);
v___y_2888_ = v___x_2899_;
goto v___jp_2887_;
}
else
{
lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; uint8_t v___x_2903_; 
v___x_2900_ = l_Lean_KVMap_instValueNat;
v___x_2901_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2902_ = l_Lean_Option_get___redArg(v___x_2863_, v_opts_2857_, v___x_2901_);
v___x_2903_ = lean_unbox(v___x_2902_);
lean_dec(v___x_2902_);
if (v___x_2903_ == 0)
{
lean_object* v___x_2904_; lean_object* v___x_2905_; double v___x_2906_; double v___x_2907_; double v___x_2908_; 
v___x_2904_ = l_Lean_trace_profiler_threshold;
v___x_2905_ = l_Lean_Option_get___redArg(v___x_2900_, v_opts_2857_, v___x_2904_);
v___x_2906_ = lean_float_of_nat(v___x_2905_);
lean_dec(v___x_2905_);
v___x_2907_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2908_ = lean_float_div(v___x_2906_, v___x_2907_);
v___y_2893_ = v___x_2908_;
goto v___jp_2892_;
}
else
{
lean_object* v___x_2909_; lean_object* v___x_2910_; double v___x_2911_; 
v___x_2909_ = l_Lean_trace_profiler_threshold;
v___x_2910_ = l_Lean_Option_get___redArg(v___x_2900_, v_opts_2857_, v___x_2909_);
v___x_2911_ = lean_float_of_nat(v___x_2910_);
lean_dec(v___x_2910_);
v___y_2893_ = v___x_2911_;
goto v___jp_2892_;
}
}
v___jp_2872_:
{
lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2874_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_2848_, v_inst_2849_, v_inst_2850_, v_inst_2851_, v_oldTraces_2859_, v_data_2873_, v_ref_2860_, v_msg_2861_);
v___x_2875_ = lean_apply_4(v_toBind_2864_, lean_box(0), lean_box(0), v___x_2874_, v___f_2871_);
return v___x_2875_;
}
v___jp_2878_:
{
lean_object* v_result_2879_; lean_object* v___x_2880_; double v___x_2881_; lean_object* v_data_2882_; uint8_t v___x_2883_; 
v_result_2879_ = lean_apply_1(v_inst_2853_, v_fst_2867_);
v___x_2880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2880_, 0, v_result_2879_);
v___x_2881_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2856_);
lean_inc_ref(v___x_2880_);
lean_inc(v_cls_2854_);
v_data_2882_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2882_, 0, v_cls_2854_);
lean_ctor_set(v_data_2882_, 1, v___x_2880_);
lean_ctor_set(v_data_2882_, 2, v_tag_2856_);
lean_ctor_set_float(v_data_2882_, sizeof(void*)*3, v___x_2881_);
lean_ctor_set_float(v_data_2882_, sizeof(void*)*3 + 8, v___x_2881_);
lean_ctor_set_uint8(v_data_2882_, sizeof(void*)*3 + 16, v_collapsed_2855_);
v___x_2883_ = lean_unbox(v___x_2877_);
lean_dec(v___x_2877_);
if (v___x_2883_ == 0)
{
lean_dec_ref_known(v___x_2880_, 1);
lean_dec(v_snd_2869_);
lean_dec(v_fst_2868_);
lean_dec_ref(v_tag_2856_);
lean_dec(v_cls_2854_);
v_data_2873_ = v_data_2882_;
goto v___jp_2872_;
}
else
{
lean_object* v_data_2884_; double v___x_2885_; double v___x_2886_; 
lean_dec_ref_known(v_data_2882_, 3);
v_data_2884_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2884_, 0, v_cls_2854_);
lean_ctor_set(v_data_2884_, 1, v___x_2880_);
lean_ctor_set(v_data_2884_, 2, v_tag_2856_);
v___x_2885_ = lean_unbox_float(v_fst_2868_);
lean_dec(v_fst_2868_);
lean_ctor_set_float(v_data_2884_, sizeof(void*)*3, v___x_2885_);
v___x_2886_ = lean_unbox_float(v_snd_2869_);
lean_dec(v_snd_2869_);
lean_ctor_set_float(v_data_2884_, sizeof(void*)*3 + 8, v___x_2886_);
lean_ctor_set_uint8(v_data_2884_, sizeof(void*)*3 + 16, v_collapsed_2855_);
v_data_2873_ = v_data_2884_;
goto v___jp_2872_;
}
}
v___jp_2887_:
{
if (v_clsEnabled_2858_ == 0)
{
if (v___y_2888_ == 0)
{
lean_object* v_modifyTraceState_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; 
lean_dec(v___x_2877_);
lean_dec(v_snd_2869_);
lean_dec(v_fst_2868_);
lean_dec(v_fst_2867_);
lean_dec_ref(v_msg_2861_);
lean_dec(v_ref_2860_);
lean_dec_ref(v_oldTraces_2859_);
lean_dec_ref(v_tag_2856_);
lean_dec(v_cls_2854_);
lean_dec_ref(v_inst_2853_);
lean_dec(v_inst_2851_);
lean_dec_ref(v_inst_2850_);
lean_dec_ref(v_inst_2848_);
v_modifyTraceState_2889_ = lean_ctor_get(v_inst_2849_, 0);
lean_inc(v_modifyTraceState_2889_);
lean_dec_ref(v_inst_2849_);
v___x_2890_ = lean_apply_1(v_modifyTraceState_2889_, v___f_2870_);
v___x_2891_ = lean_apply_4(v_toBind_2864_, lean_box(0), lean_box(0), v___x_2890_, v___f_2871_);
return v___x_2891_;
}
else
{
lean_dec_ref(v___f_2870_);
goto v___jp_2878_;
}
}
else
{
lean_dec_ref(v___f_2870_);
goto v___jp_2878_;
}
}
v___jp_2892_:
{
double v___x_2894_; double v___x_2895_; double v___x_2896_; uint8_t v___x_2897_; 
v___x_2894_ = lean_unbox_float(v_snd_2869_);
v___x_2895_ = lean_unbox_float(v_fst_2868_);
v___x_2896_ = lean_float_sub(v___x_2894_, v___x_2895_);
v___x_2897_ = lean_float_decLt(v___y_2893_, v___x_2896_);
v___y_2888_ = v___x_2897_;
goto v___jp_2887_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg___boxed(lean_object* v_inst_2912_, lean_object* v_inst_2913_, lean_object* v_inst_2914_, lean_object* v_inst_2915_, lean_object* v_always_2916_, lean_object* v_inst_2917_, lean_object* v_cls_2918_, lean_object* v_collapsed_2919_, lean_object* v_tag_2920_, lean_object* v_opts_2921_, lean_object* v_clsEnabled_2922_, lean_object* v_oldTraces_2923_, lean_object* v_ref_2924_, lean_object* v_msg_2925_, lean_object* v_resStartStop_2926_){
_start:
{
uint8_t v_collapsed_boxed_2927_; uint8_t v_clsEnabled_boxed_2928_; lean_object* v_res_2929_; 
v_collapsed_boxed_2927_ = lean_unbox(v_collapsed_2919_);
v_clsEnabled_boxed_2928_ = lean_unbox(v_clsEnabled_2922_);
v_res_2929_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2912_, v_inst_2913_, v_inst_2914_, v_inst_2915_, v_always_2916_, v_inst_2917_, v_cls_2918_, v_collapsed_boxed_2927_, v_tag_2920_, v_opts_2921_, v_clsEnabled_boxed_2928_, v_oldTraces_2923_, v_ref_2924_, v_msg_2925_, v_resStartStop_2926_);
lean_dec_ref(v_opts_2921_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(lean_object* v_00_u03b1_2930_, lean_object* v_m_2931_, lean_object* v_inst_2932_, lean_object* v_inst_2933_, lean_object* v_00_u03b5_2934_, lean_object* v_inst_2935_, lean_object* v_inst_2936_, lean_object* v_always_2937_, lean_object* v_inst_2938_, lean_object* v_cls_2939_, uint8_t v_collapsed_2940_, lean_object* v_tag_2941_, lean_object* v_opts_2942_, uint8_t v_clsEnabled_2943_, lean_object* v_oldTraces_2944_, lean_object* v_ref_2945_, lean_object* v_msg_2946_, lean_object* v_resStartStop_2947_){
_start:
{
lean_object* v___x_2948_; 
v___x_2948_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2932_, v_inst_2933_, v_inst_2935_, v_inst_2936_, v_always_2937_, v_inst_2938_, v_cls_2939_, v_collapsed_2940_, v_tag_2941_, v_opts_2942_, v_clsEnabled_2943_, v_oldTraces_2944_, v_ref_2945_, v_msg_2946_, v_resStartStop_2947_);
return v___x_2948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___boxed(lean_object** _args){
lean_object* v_00_u03b1_2949_ = _args[0];
lean_object* v_m_2950_ = _args[1];
lean_object* v_inst_2951_ = _args[2];
lean_object* v_inst_2952_ = _args[3];
lean_object* v_00_u03b5_2953_ = _args[4];
lean_object* v_inst_2954_ = _args[5];
lean_object* v_inst_2955_ = _args[6];
lean_object* v_always_2956_ = _args[7];
lean_object* v_inst_2957_ = _args[8];
lean_object* v_cls_2958_ = _args[9];
lean_object* v_collapsed_2959_ = _args[10];
lean_object* v_tag_2960_ = _args[11];
lean_object* v_opts_2961_ = _args[12];
lean_object* v_clsEnabled_2962_ = _args[13];
lean_object* v_oldTraces_2963_ = _args[14];
lean_object* v_ref_2964_ = _args[15];
lean_object* v_msg_2965_ = _args[16];
lean_object* v_resStartStop_2966_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_2967_; uint8_t v_clsEnabled_boxed_2968_; lean_object* v_res_2969_; 
v_collapsed_boxed_2967_ = lean_unbox(v_collapsed_2959_);
v_clsEnabled_boxed_2968_ = lean_unbox(v_clsEnabled_2962_);
v_res_2969_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(v_00_u03b1_2949_, v_m_2950_, v_inst_2951_, v_inst_2952_, v_00_u03b5_2953_, v_inst_2954_, v_inst_2955_, v_always_2956_, v_inst_2957_, v_cls_2958_, v_collapsed_boxed_2967_, v_tag_2960_, v_opts_2961_, v_clsEnabled_boxed_2968_, v_oldTraces_2963_, v_ref_2964_, v_msg_2965_, v_resStartStop_2966_);
lean_dec_ref(v_opts_2961_);
return v_res_2969_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__0(lean_object* v_inst_2970_, lean_object* v_____do__lift_2971_){
_start:
{
lean_object* v___x_2972_; 
v___x_2972_ = lean_apply_1(v_inst_2970_, v_____do__lift_2971_);
return v___x_2972_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1(lean_object* v_inst_2973_, lean_object* v_inst_2974_, lean_object* v_inst_2975_, lean_object* v_inst_2976_, lean_object* v_always_2977_, lean_object* v_inst_2978_, lean_object* v_cls_2979_, uint8_t v_collapsed_2980_, lean_object* v_tag_2981_, lean_object* v_opts_2982_, uint8_t v_clsEnabled_2983_, lean_object* v_oldTraces_2984_, lean_object* v_ref_2985_, lean_object* v_msg_2986_, lean_object* v_resStartStop_2987_){
_start:
{
lean_object* v___x_2988_; 
v___x_2988_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2973_, v_inst_2974_, v_inst_2975_, v_inst_2976_, v_always_2977_, v_inst_2978_, v_cls_2979_, v_collapsed_2980_, v_tag_2981_, v_opts_2982_, v_clsEnabled_2983_, v_oldTraces_2984_, v_ref_2985_, v_msg_2986_, v_resStartStop_2987_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1___boxed(lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_always_2993_, lean_object* v_inst_2994_, lean_object* v_cls_2995_, lean_object* v_collapsed_2996_, lean_object* v_tag_2997_, lean_object* v_opts_2998_, lean_object* v_clsEnabled_2999_, lean_object* v_oldTraces_3000_, lean_object* v_ref_3001_, lean_object* v_msg_3002_, lean_object* v_resStartStop_3003_){
_start:
{
uint8_t v_collapsed_boxed_3004_; uint8_t v_clsEnabled_boxed_3005_; lean_object* v_res_3006_; 
v_collapsed_boxed_3004_ = lean_unbox(v_collapsed_2996_);
v_clsEnabled_boxed_3005_ = lean_unbox(v_clsEnabled_2999_);
v_res_3006_ = l_Lean_withTraceNodeBefore___redArg___lam__1(v_inst_2989_, v_inst_2990_, v_inst_2991_, v_inst_2992_, v_always_2993_, v_inst_2994_, v_cls_2995_, v_collapsed_boxed_3004_, v_tag_2997_, v_opts_2998_, v_clsEnabled_boxed_3005_, v_oldTraces_3000_, v_ref_3001_, v_msg_3002_, v_resStartStop_3003_);
lean_dec_ref(v_opts_2998_);
return v_res_3006_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10(lean_object* v_always_3007_, lean_object* v_inst_3008_, lean_object* v_inst_3009_, lean_object* v_inst_3010_, lean_object* v_inst_3011_, lean_object* v_inst_3012_, lean_object* v_cls_3013_, uint8_t v_collapsed_3014_, lean_object* v_tag_3015_, lean_object* v_opts_3016_, uint8_t v_clsEnabled_3017_, lean_object* v_oldTraces_3018_, lean_object* v_ref_3019_, lean_object* v_toPure_3020_, lean_object* v_toBind_3021_, lean_object* v_k_3022_, lean_object* v___x_3023_, lean_object* v_inst_3024_, lean_object* v_msg_3025_){
_start:
{
lean_object* v_tryCatch_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___f_3029_; lean_object* v___f_3030_; lean_object* v___f_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; uint8_t v___x_3036_; 
v_tryCatch_3026_ = lean_ctor_get(v_always_3007_, 1);
lean_inc(v_tryCatch_3026_);
v___x_3027_ = lean_box(v_collapsed_3014_);
v___x_3028_ = lean_box(v_clsEnabled_3017_);
lean_inc_ref(v_opts_3016_);
v___f_3029_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__1___boxed), 15, 14);
lean_closure_set(v___f_3029_, 0, v_inst_3008_);
lean_closure_set(v___f_3029_, 1, v_inst_3009_);
lean_closure_set(v___f_3029_, 2, v_inst_3010_);
lean_closure_set(v___f_3029_, 3, v_inst_3011_);
lean_closure_set(v___f_3029_, 4, v_always_3007_);
lean_closure_set(v___f_3029_, 5, v_inst_3012_);
lean_closure_set(v___f_3029_, 6, v_cls_3013_);
lean_closure_set(v___f_3029_, 7, v___x_3027_);
lean_closure_set(v___f_3029_, 8, v_tag_3015_);
lean_closure_set(v___f_3029_, 9, v_opts_3016_);
lean_closure_set(v___f_3029_, 10, v___x_3028_);
lean_closure_set(v___f_3029_, 11, v_oldTraces_3018_);
lean_closure_set(v___f_3029_, 12, v_ref_3019_);
lean_closure_set(v___f_3029_, 13, v_msg_3025_);
lean_inc_n(v_toPure_3020_, 2);
v___f_3030_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3030_, 0, v_toPure_3020_);
v___f_3031_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3031_, 0, v_toPure_3020_);
lean_inc(v_toBind_3021_);
v___x_3032_ = lean_apply_4(v_toBind_3021_, lean_box(0), lean_box(0), v_k_3022_, v___f_3031_);
v___x_3033_ = lean_apply_3(v_tryCatch_3026_, lean_box(0), v___x_3032_, v___f_3030_);
v___x_3034_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3035_ = l_Lean_Option_get___redArg(v___x_3023_, v_opts_3016_, v___x_3034_);
lean_dec_ref(v_opts_3016_);
v___x_3036_ = lean_unbox(v___x_3035_);
lean_dec(v___x_3035_);
if (v___x_3036_ == 0)
{
lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___f_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3037_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_3038_ = lean_apply_2(v_inst_3024_, lean_box(0), v___x_3037_);
lean_inc(v___x_3038_);
lean_inc_n(v_toBind_3021_, 2);
v___f_3039_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__5), 5, 4);
lean_closure_set(v___f_3039_, 0, v_toPure_3020_);
lean_closure_set(v___f_3039_, 1, v_toBind_3021_);
lean_closure_set(v___f_3039_, 2, v___x_3038_);
lean_closure_set(v___f_3039_, 3, v___x_3033_);
v___x_3040_ = lean_apply_4(v_toBind_3021_, lean_box(0), lean_box(0), v___x_3038_, v___f_3039_);
v___x_3041_ = lean_apply_4(v_toBind_3021_, lean_box(0), lean_box(0), v___x_3040_, v___f_3029_);
return v___x_3041_;
}
else
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___f_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3042_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_3043_ = lean_apply_2(v_inst_3024_, lean_box(0), v___x_3042_);
lean_inc(v___x_3043_);
lean_inc_n(v_toBind_3021_, 2);
v___f_3044_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__8), 5, 4);
lean_closure_set(v___f_3044_, 0, v_toPure_3020_);
lean_closure_set(v___f_3044_, 1, v_toBind_3021_);
lean_closure_set(v___f_3044_, 2, v___x_3043_);
lean_closure_set(v___f_3044_, 3, v___x_3033_);
v___x_3045_ = lean_apply_4(v_toBind_3021_, lean_box(0), lean_box(0), v___x_3043_, v___f_3044_);
v___x_3046_ = lean_apply_4(v_toBind_3021_, lean_box(0), lean_box(0), v___x_3045_, v___f_3029_);
return v___x_3046_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_always_3047_ = _args[0];
lean_object* v_inst_3048_ = _args[1];
lean_object* v_inst_3049_ = _args[2];
lean_object* v_inst_3050_ = _args[3];
lean_object* v_inst_3051_ = _args[4];
lean_object* v_inst_3052_ = _args[5];
lean_object* v_cls_3053_ = _args[6];
lean_object* v_collapsed_3054_ = _args[7];
lean_object* v_tag_3055_ = _args[8];
lean_object* v_opts_3056_ = _args[9];
lean_object* v_clsEnabled_3057_ = _args[10];
lean_object* v_oldTraces_3058_ = _args[11];
lean_object* v_ref_3059_ = _args[12];
lean_object* v_toPure_3060_ = _args[13];
lean_object* v_toBind_3061_ = _args[14];
lean_object* v_k_3062_ = _args[15];
lean_object* v___x_3063_ = _args[16];
lean_object* v_inst_3064_ = _args[17];
lean_object* v_msg_3065_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_3066_; uint8_t v_clsEnabled_boxed_3067_; lean_object* v_res_3068_; 
v_collapsed_boxed_3066_ = lean_unbox(v_collapsed_3054_);
v_clsEnabled_boxed_3067_ = lean_unbox(v_clsEnabled_3057_);
v_res_3068_ = l_Lean_withTraceNodeBefore___redArg___lam__10(v_always_3047_, v_inst_3048_, v_inst_3049_, v_inst_3050_, v_inst_3051_, v_inst_3052_, v_cls_3053_, v_collapsed_boxed_3066_, v_tag_3055_, v_opts_3056_, v_clsEnabled_boxed_3067_, v_oldTraces_3058_, v_ref_3059_, v_toPure_3060_, v_toBind_3061_, v_k_3062_, v___x_3063_, v_inst_3064_, v_msg_3065_);
return v_res_3068_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3(lean_object* v_always_3069_, lean_object* v_inst_3070_, lean_object* v_inst_3071_, lean_object* v_inst_3072_, lean_object* v_inst_3073_, lean_object* v_inst_3074_, lean_object* v_cls_3075_, uint8_t v_collapsed_3076_, lean_object* v_tag_3077_, lean_object* v_opts_3078_, uint8_t v_clsEnabled_3079_, lean_object* v_oldTraces_3080_, lean_object* v_toPure_3081_, lean_object* v_toBind_3082_, lean_object* v_k_3083_, lean_object* v___x_3084_, lean_object* v_inst_3085_, lean_object* v_msg_3086_, lean_object* v___f_3087_, lean_object* v_withRef_3088_, lean_object* v_getRef_3089_, lean_object* v_ref_3090_){
_start:
{
lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___f_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___f_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; 
v___x_3091_ = lean_box(v_collapsed_3076_);
v___x_3092_ = lean_box(v_clsEnabled_3079_);
lean_inc_n(v_toBind_3082_, 3);
lean_inc(v_ref_3090_);
v___f_3093_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__10___boxed), 19, 18);
lean_closure_set(v___f_3093_, 0, v_always_3069_);
lean_closure_set(v___f_3093_, 1, v_inst_3070_);
lean_closure_set(v___f_3093_, 2, v_inst_3071_);
lean_closure_set(v___f_3093_, 3, v_inst_3072_);
lean_closure_set(v___f_3093_, 4, v_inst_3073_);
lean_closure_set(v___f_3093_, 5, v_inst_3074_);
lean_closure_set(v___f_3093_, 6, v_cls_3075_);
lean_closure_set(v___f_3093_, 7, v___x_3091_);
lean_closure_set(v___f_3093_, 8, v_tag_3077_);
lean_closure_set(v___f_3093_, 9, v_opts_3078_);
lean_closure_set(v___f_3093_, 10, v___x_3092_);
lean_closure_set(v___f_3093_, 11, v_oldTraces_3080_);
lean_closure_set(v___f_3093_, 12, v_ref_3090_);
lean_closure_set(v___f_3093_, 13, v_toPure_3081_);
lean_closure_set(v___f_3093_, 14, v_toBind_3082_);
lean_closure_set(v___f_3093_, 15, v_k_3083_);
lean_closure_set(v___f_3093_, 16, v___x_3084_);
lean_closure_set(v___f_3093_, 17, v_inst_3085_);
v___x_3094_ = lean_box(0);
v___x_3095_ = lean_apply_1(v_msg_3086_, v___x_3094_);
v___x_3096_ = lean_apply_4(v_toBind_3082_, lean_box(0), lean_box(0), v___x_3095_, v___f_3087_);
v___f_3097_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3097_, 0, v_ref_3090_);
lean_closure_set(v___f_3097_, 1, v_withRef_3088_);
lean_closure_set(v___f_3097_, 2, v___x_3096_);
v___x_3098_ = lean_apply_4(v_toBind_3082_, lean_box(0), lean_box(0), v_getRef_3089_, v___f_3097_);
v___x_3099_ = lean_apply_4(v_toBind_3082_, lean_box(0), lean_box(0), v___x_3098_, v___f_3093_);
return v___x_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_always_3100_ = _args[0];
lean_object* v_inst_3101_ = _args[1];
lean_object* v_inst_3102_ = _args[2];
lean_object* v_inst_3103_ = _args[3];
lean_object* v_inst_3104_ = _args[4];
lean_object* v_inst_3105_ = _args[5];
lean_object* v_cls_3106_ = _args[6];
lean_object* v_collapsed_3107_ = _args[7];
lean_object* v_tag_3108_ = _args[8];
lean_object* v_opts_3109_ = _args[9];
lean_object* v_clsEnabled_3110_ = _args[10];
lean_object* v_oldTraces_3111_ = _args[11];
lean_object* v_toPure_3112_ = _args[12];
lean_object* v_toBind_3113_ = _args[13];
lean_object* v_k_3114_ = _args[14];
lean_object* v___x_3115_ = _args[15];
lean_object* v_inst_3116_ = _args[16];
lean_object* v_msg_3117_ = _args[17];
lean_object* v___f_3118_ = _args[18];
lean_object* v_withRef_3119_ = _args[19];
lean_object* v_getRef_3120_ = _args[20];
lean_object* v_ref_3121_ = _args[21];
_start:
{
uint8_t v_collapsed_boxed_3122_; uint8_t v_clsEnabled_boxed_3123_; lean_object* v_res_3124_; 
v_collapsed_boxed_3122_ = lean_unbox(v_collapsed_3107_);
v_clsEnabled_boxed_3123_ = lean_unbox(v_clsEnabled_3110_);
v_res_3124_ = l_Lean_withTraceNodeBefore___redArg___lam__3(v_always_3100_, v_inst_3101_, v_inst_3102_, v_inst_3103_, v_inst_3104_, v_inst_3105_, v_cls_3106_, v_collapsed_boxed_3122_, v_tag_3108_, v_opts_3109_, v_clsEnabled_boxed_3123_, v_oldTraces_3111_, v_toPure_3112_, v_toBind_3113_, v_k_3114_, v___x_3115_, v_inst_3116_, v_msg_3117_, v___f_3118_, v_withRef_3119_, v_getRef_3120_, v_ref_3121_);
return v_res_3124_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2(lean_object* v_inst_3125_, lean_object* v_always_3126_, lean_object* v_inst_3127_, lean_object* v_inst_3128_, lean_object* v_inst_3129_, lean_object* v_inst_3130_, lean_object* v_cls_3131_, uint8_t v_collapsed_3132_, lean_object* v_tag_3133_, lean_object* v_opts_3134_, uint8_t v_clsEnabled_3135_, lean_object* v_toPure_3136_, lean_object* v_toBind_3137_, lean_object* v_k_3138_, lean_object* v___x_3139_, lean_object* v_inst_3140_, lean_object* v_msg_3141_, lean_object* v___f_3142_, lean_object* v_oldTraces_3143_){
_start:
{
lean_object* v_getRef_3144_; lean_object* v_withRef_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___f_3148_; lean_object* v___x_3149_; 
v_getRef_3144_ = lean_ctor_get(v_inst_3125_, 0);
lean_inc_n(v_getRef_3144_, 2);
v_withRef_3145_ = lean_ctor_get(v_inst_3125_, 1);
lean_inc(v_withRef_3145_);
v___x_3146_ = lean_box(v_collapsed_3132_);
v___x_3147_ = lean_box(v_clsEnabled_3135_);
lean_inc(v_toBind_3137_);
v___f_3148_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__3___boxed), 22, 21);
lean_closure_set(v___f_3148_, 0, v_always_3126_);
lean_closure_set(v___f_3148_, 1, v_inst_3127_);
lean_closure_set(v___f_3148_, 2, v_inst_3128_);
lean_closure_set(v___f_3148_, 3, v_inst_3125_);
lean_closure_set(v___f_3148_, 4, v_inst_3129_);
lean_closure_set(v___f_3148_, 5, v_inst_3130_);
lean_closure_set(v___f_3148_, 6, v_cls_3131_);
lean_closure_set(v___f_3148_, 7, v___x_3146_);
lean_closure_set(v___f_3148_, 8, v_tag_3133_);
lean_closure_set(v___f_3148_, 9, v_opts_3134_);
lean_closure_set(v___f_3148_, 10, v___x_3147_);
lean_closure_set(v___f_3148_, 11, v_oldTraces_3143_);
lean_closure_set(v___f_3148_, 12, v_toPure_3136_);
lean_closure_set(v___f_3148_, 13, v_toBind_3137_);
lean_closure_set(v___f_3148_, 14, v_k_3138_);
lean_closure_set(v___f_3148_, 15, v___x_3139_);
lean_closure_set(v___f_3148_, 16, v_inst_3140_);
lean_closure_set(v___f_3148_, 17, v_msg_3141_);
lean_closure_set(v___f_3148_, 18, v___f_3142_);
lean_closure_set(v___f_3148_, 19, v_withRef_3145_);
lean_closure_set(v___f_3148_, 20, v_getRef_3144_);
v___x_3149_ = lean_apply_4(v_toBind_3137_, lean_box(0), lean_box(0), v_getRef_3144_, v___f_3148_);
return v___x_3149_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2___boxed(lean_object** _args){
lean_object* v_inst_3150_ = _args[0];
lean_object* v_always_3151_ = _args[1];
lean_object* v_inst_3152_ = _args[2];
lean_object* v_inst_3153_ = _args[3];
lean_object* v_inst_3154_ = _args[4];
lean_object* v_inst_3155_ = _args[5];
lean_object* v_cls_3156_ = _args[6];
lean_object* v_collapsed_3157_ = _args[7];
lean_object* v_tag_3158_ = _args[8];
lean_object* v_opts_3159_ = _args[9];
lean_object* v_clsEnabled_3160_ = _args[10];
lean_object* v_toPure_3161_ = _args[11];
lean_object* v_toBind_3162_ = _args[12];
lean_object* v_k_3163_ = _args[13];
lean_object* v___x_3164_ = _args[14];
lean_object* v_inst_3165_ = _args[15];
lean_object* v_msg_3166_ = _args[16];
lean_object* v___f_3167_ = _args[17];
lean_object* v_oldTraces_3168_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_3169_; uint8_t v_clsEnabled_boxed_3170_; lean_object* v_res_3171_; 
v_collapsed_boxed_3169_ = lean_unbox(v_collapsed_3157_);
v_clsEnabled_boxed_3170_ = lean_unbox(v_clsEnabled_3160_);
v_res_3171_ = l_Lean_withTraceNodeBefore___redArg___lam__2(v_inst_3150_, v_always_3151_, v_inst_3152_, v_inst_3153_, v_inst_3154_, v_inst_3155_, v_cls_3156_, v_collapsed_boxed_3169_, v_tag_3158_, v_opts_3159_, v_clsEnabled_boxed_3170_, v_toPure_3161_, v_toBind_3162_, v_k_3163_, v___x_3164_, v_inst_3165_, v_msg_3166_, v___f_3167_, v_oldTraces_3168_);
return v_res_3171_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4(lean_object* v_inst_3172_, lean_object* v_always_3173_, lean_object* v_inst_3174_, lean_object* v_inst_3175_, lean_object* v_inst_3176_, lean_object* v_inst_3177_, lean_object* v_cls_3178_, uint8_t v_collapsed_3179_, lean_object* v_tag_3180_, lean_object* v_opts_3181_, lean_object* v_toPure_3182_, lean_object* v_toBind_3183_, lean_object* v_k_3184_, lean_object* v___x_3185_, lean_object* v_inst_3186_, lean_object* v_msg_3187_, lean_object* v___f_3188_, uint8_t v_clsEnabled_3189_){
_start:
{
lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___f_3192_; 
v___x_3190_ = lean_box(v_collapsed_3179_);
v___x_3191_ = lean_box(v_clsEnabled_3189_);
lean_inc_ref(v___x_3185_);
lean_inc(v_k_3184_);
lean_inc(v_toBind_3183_);
lean_inc_ref(v_opts_3181_);
lean_inc_ref(v_inst_3175_);
lean_inc_ref(v_inst_3174_);
v___f_3192_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__2___boxed), 19, 18);
lean_closure_set(v___f_3192_, 0, v_inst_3172_);
lean_closure_set(v___f_3192_, 1, v_always_3173_);
lean_closure_set(v___f_3192_, 2, v_inst_3174_);
lean_closure_set(v___f_3192_, 3, v_inst_3175_);
lean_closure_set(v___f_3192_, 4, v_inst_3176_);
lean_closure_set(v___f_3192_, 5, v_inst_3177_);
lean_closure_set(v___f_3192_, 6, v_cls_3178_);
lean_closure_set(v___f_3192_, 7, v___x_3190_);
lean_closure_set(v___f_3192_, 8, v_tag_3180_);
lean_closure_set(v___f_3192_, 9, v_opts_3181_);
lean_closure_set(v___f_3192_, 10, v___x_3191_);
lean_closure_set(v___f_3192_, 11, v_toPure_3182_);
lean_closure_set(v___f_3192_, 12, v_toBind_3183_);
lean_closure_set(v___f_3192_, 13, v_k_3184_);
lean_closure_set(v___f_3192_, 14, v___x_3185_);
lean_closure_set(v___f_3192_, 15, v_inst_3186_);
lean_closure_set(v___f_3192_, 16, v_msg_3187_);
lean_closure_set(v___f_3192_, 17, v___f_3188_);
if (v_clsEnabled_3189_ == 0)
{
lean_object* v___x_3196_; lean_object* v___x_3197_; uint8_t v___x_3198_; 
v___x_3196_ = l_Lean_trace_profiler;
v___x_3197_ = l_Lean_Option_get___redArg(v___x_3185_, v_opts_3181_, v___x_3196_);
lean_dec_ref(v_opts_3181_);
v___x_3198_ = lean_unbox(v___x_3197_);
lean_dec(v___x_3197_);
if (v___x_3198_ == 0)
{
lean_dec_ref(v___f_3192_);
lean_dec(v_toBind_3183_);
lean_dec_ref(v_inst_3175_);
lean_dec_ref(v_inst_3174_);
return v_k_3184_;
}
else
{
lean_dec(v_k_3184_);
goto v___jp_3193_;
}
}
else
{
lean_dec_ref(v___x_3185_);
lean_dec(v_k_3184_);
lean_dec_ref(v_opts_3181_);
goto v___jp_3193_;
}
v___jp_3193_:
{
lean_object* v___x_3194_; lean_object* v___x_3195_; 
v___x_3194_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_3174_, v_inst_3175_);
v___x_3195_ = lean_apply_4(v_toBind_3183_, lean_box(0), lean_box(0), v___x_3194_, v___f_3192_);
return v___x_3195_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_inst_3199_ = _args[0];
lean_object* v_always_3200_ = _args[1];
lean_object* v_inst_3201_ = _args[2];
lean_object* v_inst_3202_ = _args[3];
lean_object* v_inst_3203_ = _args[4];
lean_object* v_inst_3204_ = _args[5];
lean_object* v_cls_3205_ = _args[6];
lean_object* v_collapsed_3206_ = _args[7];
lean_object* v_tag_3207_ = _args[8];
lean_object* v_opts_3208_ = _args[9];
lean_object* v_toPure_3209_ = _args[10];
lean_object* v_toBind_3210_ = _args[11];
lean_object* v_k_3211_ = _args[12];
lean_object* v___x_3212_ = _args[13];
lean_object* v_inst_3213_ = _args[14];
lean_object* v_msg_3214_ = _args[15];
lean_object* v___f_3215_ = _args[16];
lean_object* v_clsEnabled_3216_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_3217_; uint8_t v_clsEnabled_boxed_3218_; lean_object* v_res_3219_; 
v_collapsed_boxed_3217_ = lean_unbox(v_collapsed_3206_);
v_clsEnabled_boxed_3218_ = lean_unbox(v_clsEnabled_3216_);
v_res_3219_ = l_Lean_withTraceNodeBefore___redArg___lam__4(v_inst_3199_, v_always_3200_, v_inst_3201_, v_inst_3202_, v_inst_3203_, v_inst_3204_, v_cls_3205_, v_collapsed_boxed_3217_, v_tag_3207_, v_opts_3208_, v_toPure_3209_, v_toBind_3210_, v_k_3211_, v___x_3212_, v_inst_3213_, v_msg_3214_, v___f_3215_, v_clsEnabled_boxed_3218_);
return v_res_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7(lean_object* v_k_3220_, lean_object* v_inst_3221_, lean_object* v_toApplicative_3222_, lean_object* v_inst_3223_, lean_object* v_always_3224_, lean_object* v_inst_3225_, lean_object* v_inst_3226_, lean_object* v_inst_3227_, lean_object* v_cls_3228_, uint8_t v_collapsed_3229_, lean_object* v_tag_3230_, lean_object* v_toBind_3231_, lean_object* v___x_3232_, lean_object* v_inst_3233_, lean_object* v_msg_3234_, lean_object* v___f_3235_, lean_object* v_getOptionsUnrestricted_3236_, lean_object* v_opts_3237_){
_start:
{
uint8_t v_hasTrace_3238_; 
v_hasTrace_3238_ = lean_ctor_get_uint8(v_opts_3237_, sizeof(void*)*1);
if (v_hasTrace_3238_ == 0)
{
lean_dec_ref(v_opts_3237_);
lean_dec(v_getOptionsUnrestricted_3236_);
lean_dec(v___f_3235_);
lean_dec(v_msg_3234_);
lean_dec(v_inst_3233_);
lean_dec_ref(v___x_3232_);
lean_dec(v_toBind_3231_);
lean_dec_ref(v_tag_3230_);
lean_dec(v_cls_3228_);
lean_dec_ref(v_inst_3227_);
lean_dec(v_inst_3226_);
lean_dec_ref(v_inst_3225_);
lean_dec_ref(v_always_3224_);
lean_dec_ref(v_inst_3223_);
lean_dec_ref(v_toApplicative_3222_);
lean_dec_ref(v_inst_3221_);
return v_k_3220_;
}
else
{
lean_object* v_getInheritedTraceOptions_3239_; lean_object* v_toPure_3240_; lean_object* v___x_3241_; lean_object* v___f_3242_; lean_object* v___f_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; 
v_getInheritedTraceOptions_3239_ = lean_ctor_get(v_inst_3221_, 2);
lean_inc(v_getInheritedTraceOptions_3239_);
v_toPure_3240_ = lean_ctor_get(v_toApplicative_3222_, 1);
lean_inc_n(v_toPure_3240_, 2);
lean_dec_ref(v_toApplicative_3222_);
v___x_3241_ = lean_box(v_collapsed_3229_);
lean_inc_n(v_toBind_3231_, 3);
lean_inc(v_cls_3228_);
v___f_3242_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__4___boxed), 18, 17);
lean_closure_set(v___f_3242_, 0, v_inst_3223_);
lean_closure_set(v___f_3242_, 1, v_always_3224_);
lean_closure_set(v___f_3242_, 2, v_inst_3225_);
lean_closure_set(v___f_3242_, 3, v_inst_3221_);
lean_closure_set(v___f_3242_, 4, v_inst_3226_);
lean_closure_set(v___f_3242_, 5, v_inst_3227_);
lean_closure_set(v___f_3242_, 6, v_cls_3228_);
lean_closure_set(v___f_3242_, 7, v___x_3241_);
lean_closure_set(v___f_3242_, 8, v_tag_3230_);
lean_closure_set(v___f_3242_, 9, v_opts_3237_);
lean_closure_set(v___f_3242_, 10, v_toPure_3240_);
lean_closure_set(v___f_3242_, 11, v_toBind_3231_);
lean_closure_set(v___f_3242_, 12, v_k_3220_);
lean_closure_set(v___f_3242_, 13, v___x_3232_);
lean_closure_set(v___f_3242_, 14, v_inst_3233_);
lean_closure_set(v___f_3242_, 15, v_msg_3234_);
lean_closure_set(v___f_3242_, 16, v___f_3235_);
v___f_3243_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_3243_, 0, v_toPure_3240_);
lean_closure_set(v___f_3243_, 1, v_cls_3228_);
lean_closure_set(v___f_3243_, 2, v_toBind_3231_);
lean_closure_set(v___f_3243_, 3, v_getOptionsUnrestricted_3236_);
v___x_3244_ = lean_apply_4(v_toBind_3231_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3239_, v___f_3243_);
v___x_3245_ = lean_apply_4(v_toBind_3231_, lean_box(0), lean_box(0), v___x_3244_, v___f_3242_);
return v___x_3245_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7___boxed(lean_object** _args){
lean_object* v_k_3246_ = _args[0];
lean_object* v_inst_3247_ = _args[1];
lean_object* v_toApplicative_3248_ = _args[2];
lean_object* v_inst_3249_ = _args[3];
lean_object* v_always_3250_ = _args[4];
lean_object* v_inst_3251_ = _args[5];
lean_object* v_inst_3252_ = _args[6];
lean_object* v_inst_3253_ = _args[7];
lean_object* v_cls_3254_ = _args[8];
lean_object* v_collapsed_3255_ = _args[9];
lean_object* v_tag_3256_ = _args[10];
lean_object* v_toBind_3257_ = _args[11];
lean_object* v___x_3258_ = _args[12];
lean_object* v_inst_3259_ = _args[13];
lean_object* v_msg_3260_ = _args[14];
lean_object* v___f_3261_ = _args[15];
lean_object* v_getOptionsUnrestricted_3262_ = _args[16];
lean_object* v_opts_3263_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_3264_; lean_object* v_res_3265_; 
v_collapsed_boxed_3264_ = lean_unbox(v_collapsed_3255_);
v_res_3265_ = l_Lean_withTraceNodeBefore___redArg___lam__7(v_k_3246_, v_inst_3247_, v_toApplicative_3248_, v_inst_3249_, v_always_3250_, v_inst_3251_, v_inst_3252_, v_inst_3253_, v_cls_3254_, v_collapsed_boxed_3264_, v_tag_3256_, v_toBind_3257_, v___x_3258_, v_inst_3259_, v_msg_3260_, v___f_3261_, v_getOptionsUnrestricted_3262_, v_opts_3263_);
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg(lean_object* v_inst_3266_, lean_object* v_inst_3267_, lean_object* v_inst_3268_, lean_object* v_inst_3269_, lean_object* v_inst_3270_, lean_object* v_always_3271_, lean_object* v_inst_3272_, lean_object* v_inst_3273_, lean_object* v_cls_3274_, lean_object* v_msg_3275_, lean_object* v_k_3276_, uint8_t v_collapsed_3277_, lean_object* v_tag_3278_){
_start:
{
lean_object* v___x_3279_; lean_object* v_toApplicative_3280_; lean_object* v_toBind_3281_; lean_object* v_getOptionsUnrestricted_3282_; lean_object* v___f_3283_; lean_object* v___x_3284_; lean_object* v___f_3285_; lean_object* v___x_3286_; 
v___x_3279_ = l_Lean_KVMap_instValueBool;
v_toApplicative_3280_ = lean_ctor_get(v_inst_3266_, 0);
lean_inc_ref(v_toApplicative_3280_);
v_toBind_3281_ = lean_ctor_get(v_inst_3266_, 1);
lean_inc_n(v_toBind_3281_, 2);
v_getOptionsUnrestricted_3282_ = lean_ctor_get(v_inst_3270_, 1);
lean_inc_n(v_getOptionsUnrestricted_3282_, 2);
lean_dec_ref(v_inst_3270_);
lean_inc(v_inst_3269_);
v___f_3283_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3283_, 0, v_inst_3269_);
v___x_3284_ = lean_box(v_collapsed_3277_);
v___f_3285_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_3285_, 0, v_k_3276_);
lean_closure_set(v___f_3285_, 1, v_inst_3267_);
lean_closure_set(v___f_3285_, 2, v_toApplicative_3280_);
lean_closure_set(v___f_3285_, 3, v_inst_3268_);
lean_closure_set(v___f_3285_, 4, v_always_3271_);
lean_closure_set(v___f_3285_, 5, v_inst_3266_);
lean_closure_set(v___f_3285_, 6, v_inst_3269_);
lean_closure_set(v___f_3285_, 7, v_inst_3273_);
lean_closure_set(v___f_3285_, 8, v_cls_3274_);
lean_closure_set(v___f_3285_, 9, v___x_3284_);
lean_closure_set(v___f_3285_, 10, v_tag_3278_);
lean_closure_set(v___f_3285_, 11, v_toBind_3281_);
lean_closure_set(v___f_3285_, 12, v___x_3279_);
lean_closure_set(v___f_3285_, 13, v_inst_3272_);
lean_closure_set(v___f_3285_, 14, v_msg_3275_);
lean_closure_set(v___f_3285_, 15, v___f_3283_);
lean_closure_set(v___f_3285_, 16, v_getOptionsUnrestricted_3282_);
v___x_3286_ = lean_apply_4(v_toBind_3281_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3282_, v___f_3285_);
return v___x_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___boxed(lean_object* v_inst_3287_, lean_object* v_inst_3288_, lean_object* v_inst_3289_, lean_object* v_inst_3290_, lean_object* v_inst_3291_, lean_object* v_always_3292_, lean_object* v_inst_3293_, lean_object* v_inst_3294_, lean_object* v_cls_3295_, lean_object* v_msg_3296_, lean_object* v_k_3297_, lean_object* v_collapsed_3298_, lean_object* v_tag_3299_){
_start:
{
uint8_t v_collapsed_boxed_3300_; lean_object* v_res_3301_; 
v_collapsed_boxed_3300_ = lean_unbox(v_collapsed_3298_);
v_res_3301_ = l_Lean_withTraceNodeBefore___redArg(v_inst_3287_, v_inst_3288_, v_inst_3289_, v_inst_3290_, v_inst_3291_, v_always_3292_, v_inst_3293_, v_inst_3294_, v_cls_3295_, v_msg_3296_, v_k_3297_, v_collapsed_boxed_3300_, v_tag_3299_);
return v_res_3301_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore(lean_object* v_00_u03b1_3302_, lean_object* v_m_3303_, lean_object* v_inst_3304_, lean_object* v_inst_3305_, lean_object* v_00_u03b5_3306_, lean_object* v_inst_3307_, lean_object* v_inst_3308_, lean_object* v_inst_3309_, lean_object* v_always_3310_, lean_object* v_inst_3311_, lean_object* v_inst_3312_, lean_object* v_cls_3313_, lean_object* v_msg_3314_, lean_object* v_k_3315_, uint8_t v_collapsed_3316_, lean_object* v_tag_3317_){
_start:
{
lean_object* v___x_3318_; lean_object* v_toApplicative_3319_; lean_object* v_toBind_3320_; lean_object* v_getOptionsUnrestricted_3321_; lean_object* v___f_3322_; lean_object* v___x_3323_; lean_object* v___f_3324_; lean_object* v___x_3325_; 
v___x_3318_ = l_Lean_KVMap_instValueBool;
v_toApplicative_3319_ = lean_ctor_get(v_inst_3304_, 0);
lean_inc_ref(v_toApplicative_3319_);
v_toBind_3320_ = lean_ctor_get(v_inst_3304_, 1);
lean_inc_n(v_toBind_3320_, 2);
v_getOptionsUnrestricted_3321_ = lean_ctor_get(v_inst_3309_, 1);
lean_inc_n(v_getOptionsUnrestricted_3321_, 2);
lean_dec_ref(v_inst_3309_);
lean_inc(v_inst_3308_);
v___f_3322_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3322_, 0, v_inst_3308_);
v___x_3323_ = lean_box(v_collapsed_3316_);
v___f_3324_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_3324_, 0, v_k_3315_);
lean_closure_set(v___f_3324_, 1, v_inst_3305_);
lean_closure_set(v___f_3324_, 2, v_toApplicative_3319_);
lean_closure_set(v___f_3324_, 3, v_inst_3307_);
lean_closure_set(v___f_3324_, 4, v_always_3310_);
lean_closure_set(v___f_3324_, 5, v_inst_3304_);
lean_closure_set(v___f_3324_, 6, v_inst_3308_);
lean_closure_set(v___f_3324_, 7, v_inst_3312_);
lean_closure_set(v___f_3324_, 8, v_cls_3313_);
lean_closure_set(v___f_3324_, 9, v___x_3323_);
lean_closure_set(v___f_3324_, 10, v_tag_3317_);
lean_closure_set(v___f_3324_, 11, v_toBind_3320_);
lean_closure_set(v___f_3324_, 12, v___x_3318_);
lean_closure_set(v___f_3324_, 13, v_inst_3311_);
lean_closure_set(v___f_3324_, 14, v_msg_3314_);
lean_closure_set(v___f_3324_, 15, v___f_3322_);
lean_closure_set(v___f_3324_, 16, v_getOptionsUnrestricted_3321_);
v___x_3325_ = lean_apply_4(v_toBind_3320_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3321_, v___f_3324_);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___boxed(lean_object* v_00_u03b1_3326_, lean_object* v_m_3327_, lean_object* v_inst_3328_, lean_object* v_inst_3329_, lean_object* v_00_u03b5_3330_, lean_object* v_inst_3331_, lean_object* v_inst_3332_, lean_object* v_inst_3333_, lean_object* v_always_3334_, lean_object* v_inst_3335_, lean_object* v_inst_3336_, lean_object* v_cls_3337_, lean_object* v_msg_3338_, lean_object* v_k_3339_, lean_object* v_collapsed_3340_, lean_object* v_tag_3341_){
_start:
{
uint8_t v_collapsed_boxed_3342_; lean_object* v_res_3343_; 
v_collapsed_boxed_3342_ = lean_unbox(v_collapsed_3340_);
v_res_3343_ = l_Lean_withTraceNodeBefore(v_00_u03b1_3326_, v_m_3327_, v_inst_3328_, v_inst_3329_, v_00_u03b5_3330_, v_inst_3331_, v_inst_3332_, v_inst_3333_, v_always_3334_, v_inst_3335_, v_inst_3336_, v_cls_3337_, v_msg_3338_, v_k_3339_, v_collapsed_boxed_3342_, v_tag_3341_);
return v_res_3343_;
}
}
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___redArg___lam__0(lean_object* v_x_3344_, lean_object* v_x_3345_){
_start:
{
lean_object* v_fst_3346_; lean_object* v_fst_3347_; lean_object* v_fst_3348_; lean_object* v_fst_3349_; uint8_t v___x_3350_; 
v_fst_3346_ = lean_ctor_get(v_x_3344_, 0);
v_fst_3347_ = lean_ctor_get(v_x_3345_, 0);
v_fst_3348_ = lean_ctor_get(v_fst_3346_, 0);
v_fst_3349_ = lean_ctor_get(v_fst_3347_, 0);
v___x_3350_ = lean_nat_dec_lt(v_fst_3348_, v_fst_3349_);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__0___boxed(lean_object* v_x_3351_, lean_object* v_x_3352_){
_start:
{
uint8_t v_res_3353_; lean_object* v_r_3354_; 
v_res_3353_ = l_Lean_addTraceAsMessages___redArg___lam__0(v_x_3351_, v_x_3352_);
lean_dec_ref(v_x_3352_);
lean_dec_ref(v_x_3351_);
v_r_3354_ = lean_box(v_res_3353_);
return v_r_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__1(lean_object* v_x1_3355_, lean_object* v_x2_3356_, lean_object* v_x3_3357_){
_start:
{
lean_object* v___x_3358_; lean_object* v___x_3359_; 
v___x_3358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3358_, 0, v_x2_3356_);
lean_ctor_set(v___x_3358_, 1, v_x3_3357_);
v___x_3359_ = lean_array_push(v_x1_3355_, v___x_3358_);
return v___x_3359_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4(lean_object* v_____do__lift_3360_, lean_object* v___x_3361_, lean_object* v_fst_3362_, lean_object* v_snd_3363_, lean_object* v_logMessage_3364_, lean_object* v_toBind_3365_, lean_object* v___f_3366_, lean_object* v_____do__lift_3367_){
_start:
{
uint8_t v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3368_ = 0;
v___x_3369_ = l_Lean_Elab_mkMessageCore(v_____do__lift_3360_, v_____do__lift_3367_, v___x_3361_, v___x_3368_, v_fst_3362_, v_snd_3363_);
v___x_3370_ = lean_apply_1(v_logMessage_3364_, v___x_3369_);
v___x_3371_ = lean_apply_4(v_toBind_3365_, lean_box(0), lean_box(0), v___x_3370_, v___f_3366_);
return v___x_3371_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4___boxed(lean_object* v_____do__lift_3372_, lean_object* v___x_3373_, lean_object* v_fst_3374_, lean_object* v_snd_3375_, lean_object* v_logMessage_3376_, lean_object* v_toBind_3377_, lean_object* v___f_3378_, lean_object* v_____do__lift_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l_Lean_addTraceAsMessages___redArg___lam__4(v_____do__lift_3372_, v___x_3373_, v_fst_3374_, v_snd_3375_, v_logMessage_3376_, v_toBind_3377_, v___f_3378_, v_____do__lift_3379_);
lean_dec(v_snd_3375_);
lean_dec(v_fst_3374_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__2(lean_object* v___x_3381_, lean_object* v_fst_3382_, lean_object* v_snd_3383_, lean_object* v_logMessage_3384_, lean_object* v_toBind_3385_, lean_object* v___f_3386_, lean_object* v_toMonadFileMap_3387_, lean_object* v_____do__lift_3388_){
_start:
{
lean_object* v___f_3389_; lean_object* v___x_3390_; 
lean_inc(v_toBind_3385_);
v___f_3389_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__4___boxed), 8, 7);
lean_closure_set(v___f_3389_, 0, v_____do__lift_3388_);
lean_closure_set(v___f_3389_, 1, v___x_3381_);
lean_closure_set(v___f_3389_, 2, v_fst_3382_);
lean_closure_set(v___f_3389_, 3, v_snd_3383_);
lean_closure_set(v___f_3389_, 4, v_logMessage_3384_);
lean_closure_set(v___f_3389_, 5, v_toBind_3385_);
lean_closure_set(v___f_3389_, 6, v___f_3386_);
v___x_3390_ = lean_apply_4(v_toBind_3385_, lean_box(0), lean_box(0), v_toMonadFileMap_3387_, v___f_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3(uint8_t v___x_3391_, lean_object* v_logMessage_3392_, lean_object* v_toBind_3393_, lean_object* v___f_3394_, lean_object* v_toMonadFileMap_3395_, lean_object* v_getFileName_3396_, lean_object* v_a_3397_, lean_object* v_x_3398_, lean_object* v___y_3399_){
_start:
{
lean_object* v_fst_3400_; lean_object* v_snd_3401_; lean_object* v_fst_3402_; lean_object* v_snd_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3420_; 
v_fst_3400_ = lean_ctor_get(v_a_3397_, 0);
lean_inc(v_fst_3400_);
v_snd_3401_ = lean_ctor_get(v_a_3397_, 1);
lean_inc(v_snd_3401_);
lean_dec_ref(v_a_3397_);
v_fst_3402_ = lean_ctor_get(v_fst_3400_, 0);
v_snd_3403_ = lean_ctor_get(v_fst_3400_, 1);
v_isSharedCheck_3420_ = !lean_is_exclusive(v_fst_3400_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3405_ = v_fst_3400_;
v_isShared_3406_ = v_isSharedCheck_3420_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_snd_3403_);
lean_inc(v_fst_3402_);
lean_dec(v_fst_3400_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3420_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; double v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3416_; 
v___x_3407_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v___x_3408_ = lean_box(0);
v___x_3409_ = lean_box(0);
v___x_3410_ = lean_float_of_bits(0ULL);
v___x_3411_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__0));
v___x_3412_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3412_, 0, v___x_3408_);
lean_ctor_set(v___x_3412_, 1, v___x_3409_);
lean_ctor_set(v___x_3412_, 2, v___x_3411_);
lean_ctor_set_float(v___x_3412_, sizeof(void*)*3, v___x_3410_);
lean_ctor_set_float(v___x_3412_, sizeof(void*)*3 + 8, v___x_3410_);
lean_ctor_set_uint8(v___x_3412_, sizeof(void*)*3 + 16, v___x_3391_);
v___x_3413_ = l_Lean_MessageData_nil;
v___x_3414_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3412_);
lean_ctor_set(v___x_3414_, 1, v___x_3413_);
lean_ctor_set(v___x_3414_, 2, v_snd_3401_);
if (v_isShared_3406_ == 0)
{
lean_ctor_set_tag(v___x_3405_, 9);
lean_ctor_set(v___x_3405_, 1, v___x_3414_);
lean_ctor_set(v___x_3405_, 0, v___x_3407_);
v___x_3416_ = v___x_3405_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v___x_3407_);
lean_ctor_set(v_reuseFailAlloc_3419_, 1, v___x_3414_);
v___x_3416_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
lean_object* v___f_3417_; lean_object* v___x_3418_; 
lean_inc(v_toBind_3393_);
v___f_3417_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__2), 8, 7);
lean_closure_set(v___f_3417_, 0, v___x_3416_);
lean_closure_set(v___f_3417_, 1, v_fst_3402_);
lean_closure_set(v___f_3417_, 2, v_snd_3403_);
lean_closure_set(v___f_3417_, 3, v_logMessage_3392_);
lean_closure_set(v___f_3417_, 4, v_toBind_3393_);
lean_closure_set(v___f_3417_, 5, v___f_3394_);
lean_closure_set(v___f_3417_, 6, v_toMonadFileMap_3395_);
v___x_3418_ = lean_apply_4(v_toBind_3393_, lean_box(0), lean_box(0), v_getFileName_3396_, v___f_3417_);
return v___x_3418_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3___boxed(lean_object* v___x_3421_, lean_object* v_logMessage_3422_, lean_object* v_toBind_3423_, lean_object* v___f_3424_, lean_object* v_toMonadFileMap_3425_, lean_object* v_getFileName_3426_, lean_object* v_a_3427_, lean_object* v_x_3428_, lean_object* v___y_3429_){
_start:
{
uint8_t v___x_919__boxed_3430_; lean_object* v_res_3431_; 
v___x_919__boxed_3430_ = lean_unbox(v___x_3421_);
v_res_3431_ = l_Lean_addTraceAsMessages___redArg___lam__3(v___x_919__boxed_3430_, v_logMessage_3422_, v_toBind_3423_, v___f_3424_, v_toMonadFileMap_3425_, v_getFileName_3426_, v_a_3427_, v_x_3428_, v___y_3429_);
return v_res_3431_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__5(lean_object* v___x_3432_, lean_object* v___f_3433_, lean_object* v_acc_3434_, lean_object* v_l_3435_){
_start:
{
lean_object* v___x_3436_; 
v___x_3436_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_3432_, v___f_3433_, v_acc_3434_, v_l_3435_);
return v___x_3436_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6(lean_object* v_toPure_3437_, uint8_t v___x_3438_, lean_object* v_logMessage_3439_, lean_object* v_toBind_3440_, lean_object* v_toMonadFileMap_3441_, lean_object* v_getFileName_3442_, lean_object* v_inst_3443_, lean_object* v___f_3444_, lean_object* v___f_3445_, lean_object* v___f_3446_, lean_object* v_____s_3447_){
_start:
{
lean_object* v___y_3449_; lean_object* v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3471_; lean_object* v___y_3472_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3477_; lean_object* v_size_3484_; lean_object* v_buckets_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; uint8_t v___x_3490_; 
v_size_3484_ = lean_ctor_get(v_____s_3447_, 0);
lean_inc(v_size_3484_);
v_buckets_3485_ = lean_ctor_get(v_____s_3447_, 1);
lean_inc_ref(v_buckets_3485_);
lean_dec_ref(v_____s_3447_);
v___x_3486_ = lean_mk_empty_array_with_capacity(v_size_3484_);
lean_dec(v_size_3484_);
v___x_3487_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9));
v___x_3488_ = lean_unsigned_to_nat(0u);
v___x_3489_ = lean_array_get_size(v_buckets_3485_);
v___x_3490_ = lean_nat_dec_lt(v___x_3488_, v___x_3489_);
if (v___x_3490_ == 0)
{
lean_dec_ref(v_buckets_3485_);
lean_dec_ref(v___f_3446_);
v___y_3477_ = v___x_3486_;
goto v___jp_3476_;
}
else
{
lean_object* v___f_3491_; size_t v___x_3492_; size_t v___x_3493_; lean_object* v___x_3494_; 
v___f_3491_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__5), 4, 2);
lean_closure_set(v___f_3491_, 0, v___x_3487_);
lean_closure_set(v___f_3491_, 1, v___f_3446_);
v___x_3492_ = ((size_t)0ULL);
v___x_3493_ = lean_usize_of_nat(v___x_3489_);
v___x_3494_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3487_, v___f_3491_, v_buckets_3485_, v___x_3492_, v___x_3493_, v___x_3486_);
v___y_3477_ = v___x_3494_;
goto v___jp_3476_;
}
v___jp_3448_:
{
lean_object* v___x_3450_; lean_object* v___f_3451_; lean_object* v___x_3452_; lean_object* v___f_3453_; size_t v_sz_3454_; size_t v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
v___x_3450_ = lean_box(0);
v___f_3451_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3451_, 0, v___x_3450_);
lean_closure_set(v___f_3451_, 1, v_toPure_3437_);
v___x_3452_ = lean_box(v___x_3438_);
lean_inc(v_toBind_3440_);
v___f_3453_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__3___boxed), 9, 6);
lean_closure_set(v___f_3453_, 0, v___x_3452_);
lean_closure_set(v___f_3453_, 1, v_logMessage_3439_);
lean_closure_set(v___f_3453_, 2, v_toBind_3440_);
lean_closure_set(v___f_3453_, 3, v___f_3451_);
lean_closure_set(v___f_3453_, 4, v_toMonadFileMap_3441_);
lean_closure_set(v___f_3453_, 5, v_getFileName_3442_);
v_sz_3454_ = lean_array_size(v___y_3449_);
v___x_3455_ = ((size_t)0ULL);
v___x_3456_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3443_, v___y_3449_, v___f_3453_, v_sz_3454_, v___x_3455_, v___x_3450_);
v___x_3457_ = lean_apply_4(v_toBind_3440_, lean_box(0), lean_box(0), v___x_3456_, v___f_3444_);
return v___x_3457_;
}
v___jp_3458_:
{
size_t v___x_3463_; lean_object* v___x_3464_; uint8_t v___x_3465_; 
v___x_3463_ = lean_usize_of_nat(v___y_3461_);
v___x_3464_ = lean_usize_to_nat(v___x_3463_);
v___x_3465_ = lean_nat_dec_eq(v___x_3464_, v___y_3461_);
lean_dec(v___x_3464_);
if (v___x_3465_ == 0)
{
lean_object* v___x_3466_; 
v___x_3466_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3445_, v___y_3461_, v___y_3460_, v___y_3459_, v___y_3462_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3462_);
lean_dec(v___y_3461_);
v___y_3449_ = v___x_3466_;
goto v___jp_3448_;
}
else
{
size_t v_lo_3467_; size_t v_hi_3468_; lean_object* v___x_3469_; 
v_lo_3467_ = lean_usize_of_nat(v___y_3459_);
lean_dec(v___y_3459_);
v_hi_3468_ = lean_usize_of_nat(v___y_3462_);
lean_dec(v___y_3462_);
v___x_3469_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_3445_, v___y_3461_, v___y_3460_, v_lo_3467_, v_hi_3468_, v_lo_3467_, v_lo_3467_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3461_);
v___y_3449_ = v___x_3469_;
goto v___jp_3448_;
}
}
v___jp_3470_:
{
uint8_t v___x_3475_; 
v___x_3475_ = lean_nat_dec_le(v___y_3474_, v___y_3471_);
if (v___x_3475_ == 0)
{
lean_dec(v___y_3471_);
lean_inc(v___y_3474_);
v___y_3459_ = v___y_3474_;
v___y_3460_ = v___y_3472_;
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___y_3474_;
goto v___jp_3458_;
}
else
{
v___y_3459_ = v___y_3474_;
v___y_3460_ = v___y_3472_;
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___y_3471_;
goto v___jp_3458_;
}
}
v___jp_3476_:
{
lean_object* v___x_3478_; lean_object* v___x_3479_; uint8_t v___x_3480_; 
v___x_3478_ = lean_array_get_size(v___y_3477_);
v___x_3479_ = lean_unsigned_to_nat(0u);
v___x_3480_ = lean_nat_dec_eq(v___x_3478_, v___x_3479_);
if (v___x_3480_ == 0)
{
lean_object* v___x_3481_; lean_object* v___x_3482_; uint8_t v___x_3483_; 
v___x_3481_ = lean_unsigned_to_nat(1u);
v___x_3482_ = lean_nat_sub(v___x_3478_, v___x_3481_);
v___x_3483_ = lean_nat_dec_le(v___x_3479_, v___x_3482_);
if (v___x_3483_ == 0)
{
lean_inc(v___x_3482_);
v___y_3471_ = v___x_3482_;
v___y_3472_ = v___y_3477_;
v___y_3473_ = v___x_3478_;
v___y_3474_ = v___x_3482_;
goto v___jp_3470_;
}
else
{
v___y_3471_ = v___x_3482_;
v___y_3472_ = v___y_3477_;
v___y_3473_ = v___x_3478_;
v___y_3474_ = v___x_3479_;
goto v___jp_3470_;
}
}
else
{
lean_dec_ref(v___f_3445_);
v___y_3449_ = v___y_3477_;
goto v___jp_3448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6___boxed(lean_object* v_toPure_3495_, lean_object* v___x_3496_, lean_object* v_logMessage_3497_, lean_object* v_toBind_3498_, lean_object* v_toMonadFileMap_3499_, lean_object* v_getFileName_3500_, lean_object* v_inst_3501_, lean_object* v___f_3502_, lean_object* v___f_3503_, lean_object* v___f_3504_, lean_object* v_____s_3505_){
_start:
{
uint8_t v___x_999__boxed_3506_; lean_object* v_res_3507_; 
v___x_999__boxed_3506_ = lean_unbox(v___x_3496_);
v_res_3507_ = l_Lean_addTraceAsMessages___redArg___lam__6(v_toPure_3495_, v___x_999__boxed_3506_, v_logMessage_3497_, v_toBind_3498_, v_toMonadFileMap_3499_, v_getFileName_3500_, v_inst_3501_, v___f_3502_, v___f_3503_, v___f_3504_, v_____s_3505_);
return v_res_3507_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7(lean_object* v_traceElem_3508_, lean_object* v___f_3509_, lean_object* v___f_3510_, lean_object* v_____s_3511_, lean_object* v_toPure_3512_, uint8_t v___x_3513_, lean_object* v_____do__lift_3514_){
_start:
{
lean_object* v_ref_3515_; lean_object* v_msg_3516_; lean_object* v___x_3518_; uint8_t v_isShared_3519_; uint8_t v_isSharedCheck_3540_; 
v_ref_3515_ = lean_ctor_get(v_traceElem_3508_, 0);
v_msg_3516_ = lean_ctor_get(v_traceElem_3508_, 1);
v_isSharedCheck_3540_ = !lean_is_exclusive(v_traceElem_3508_);
if (v_isSharedCheck_3540_ == 0)
{
v___x_3518_ = v_traceElem_3508_;
v_isShared_3519_ = v_isSharedCheck_3540_;
goto v_resetjp_3517_;
}
else
{
lean_inc(v_msg_3516_);
lean_inc(v_ref_3515_);
lean_dec(v_traceElem_3508_);
v___x_3518_ = lean_box(0);
v_isShared_3519_ = v_isSharedCheck_3540_;
goto v_resetjp_3517_;
}
v_resetjp_3517_:
{
lean_object* v___y_3521_; lean_object* v___y_3522_; lean_object* v_ref_3532_; lean_object* v___y_3534_; lean_object* v___x_3537_; 
v_ref_3532_ = l_Lean_replaceRef(v_ref_3515_, v_____do__lift_3514_);
lean_dec(v_ref_3515_);
v___x_3537_ = l_Lean_Syntax_getPos_x3f(v_ref_3532_, v___x_3513_);
if (!lean_is_scalar(v___x_3537_))
{
lean_object* v_val_3539_; 
v_val_3539_ = lean_ctor_get(v___x_3537_, 0);
lean_inc(v_val_3539_);
lean_dec_ref_known(v___x_3537_, 1);
v___y_3534_ = v_val_3539_;
goto v___jp_3533_;
}
else
{
lean_object* v___x_3538_; 
v___x_3538_ = lean_unsigned_to_nat(0u);
v___y_3534_ = v___x_3538_;
goto v___jp_3533_;
}
v___jp_3520_:
{
lean_object* v___x_3524_; 
if (v_isShared_3519_ == 0)
{
lean_ctor_set(v___x_3518_, 1, v___y_3522_);
lean_ctor_set(v___x_3518_, 0, v___y_3521_);
v___x_3524_ = v___x_3518_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3531_; 
v_reuseFailAlloc_3531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3531_, 0, v___y_3521_);
lean_ctor_set(v_reuseFailAlloc_3531_, 1, v___y_3522_);
v___x_3524_ = v_reuseFailAlloc_3531_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v_pos2traces_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3525_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__1));
lean_inc_ref(v___x_3524_);
lean_inc_ref(v___f_3510_);
lean_inc_ref(v___f_3509_);
v___x_3526_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(v___f_3509_, v___f_3510_, v_____s_3511_, v___x_3524_, v___x_3525_);
v___x_3527_ = lean_array_push(v___x_3526_, v_msg_3516_);
v_pos2traces_3528_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_3509_, v___f_3510_, v_____s_3511_, v___x_3524_, v___x_3527_);
v___x_3529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3529_, 0, v_pos2traces_3528_);
v___x_3530_ = lean_apply_2(v_toPure_3512_, lean_box(0), v___x_3529_);
return v___x_3530_;
}
}
v___jp_3533_:
{
lean_object* v___x_3535_; 
v___x_3535_ = l_Lean_Syntax_getTailPos_x3f(v_ref_3532_, v___x_3513_);
lean_dec(v_ref_3532_);
if (!lean_is_scalar(v___x_3535_))
{
lean_object* v_val_3536_; 
v_val_3536_ = lean_ctor_get(v___x_3535_, 0);
lean_inc(v_val_3536_);
lean_dec_ref_known(v___x_3535_, 1);
v___y_3521_ = v___y_3534_;
v___y_3522_ = v_val_3536_;
goto v___jp_3520_;
}
else
{
lean_inc(v___y_3534_);
v___y_3521_ = v___y_3534_;
v___y_3522_ = v___y_3534_;
goto v___jp_3520_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7___boxed(lean_object* v_traceElem_3541_, lean_object* v___f_3542_, lean_object* v___f_3543_, lean_object* v_____s_3544_, lean_object* v_toPure_3545_, lean_object* v___x_3546_, lean_object* v_____do__lift_3547_){
_start:
{
uint8_t v___x_1115__boxed_3548_; lean_object* v_res_3549_; 
v___x_1115__boxed_3548_ = lean_unbox(v___x_3546_);
v_res_3549_ = l_Lean_addTraceAsMessages___redArg___lam__7(v_traceElem_3541_, v___f_3542_, v___f_3543_, v_____s_3544_, v_toPure_3545_, v___x_1115__boxed_3548_, v_____do__lift_3547_);
lean_dec(v_____do__lift_3547_);
return v_res_3549_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8(lean_object* v_inst_3550_, lean_object* v___f_3551_, lean_object* v___f_3552_, lean_object* v_toPure_3553_, uint8_t v___x_3554_, lean_object* v_toBind_3555_, lean_object* v_traceElem_3556_, lean_object* v_____s_3557_){
_start:
{
lean_object* v_getRef_3558_; lean_object* v___x_3559_; lean_object* v___f_3560_; lean_object* v___x_3561_; 
v_getRef_3558_ = lean_ctor_get(v_inst_3550_, 0);
lean_inc(v_getRef_3558_);
lean_dec_ref(v_inst_3550_);
v___x_3559_ = lean_box(v___x_3554_);
v___f_3560_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__7___boxed), 7, 6);
lean_closure_set(v___f_3560_, 0, v_traceElem_3556_);
lean_closure_set(v___f_3560_, 1, v___f_3551_);
lean_closure_set(v___f_3560_, 2, v___f_3552_);
lean_closure_set(v___f_3560_, 3, v_____s_3557_);
lean_closure_set(v___f_3560_, 4, v_toPure_3553_);
lean_closure_set(v___f_3560_, 5, v___x_3559_);
v___x_3561_ = lean_apply_4(v_toBind_3555_, lean_box(0), lean_box(0), v_getRef_3558_, v___f_3560_);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8___boxed(lean_object* v_inst_3562_, lean_object* v___f_3563_, lean_object* v___f_3564_, lean_object* v_toPure_3565_, lean_object* v___x_3566_, lean_object* v_toBind_3567_, lean_object* v_traceElem_3568_, lean_object* v_____s_3569_){
_start:
{
uint8_t v___x_1175__boxed_3570_; lean_object* v_res_3571_; 
v___x_1175__boxed_3570_ = lean_unbox(v___x_3566_);
v_res_3571_ = l_Lean_addTraceAsMessages___redArg___lam__8(v_inst_3562_, v___f_3563_, v___f_3564_, v_toPure_3565_, v___x_1175__boxed_3570_, v_toBind_3567_, v_traceElem_3568_, v_____s_3569_);
return v_res_3571_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__0(void){
_start:
{
lean_object* v___x_3572_; lean_object* v___f_3573_; 
v___x_3572_ = lean_alloc_closure((void*)(l_instDecidableEqRaw___boxed), 2, 0);
v___f_3573_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3573_, 0, v___x_3572_);
return v___f_3573_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__1(void){
_start:
{
lean_object* v___f_3574_; lean_object* v___f_3575_; 
v___f_3574_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__0, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__0_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__0);
v___f_3575_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3575_, 0, v___f_3574_);
lean_closure_set(v___f_3575_, 1, v___f_3574_);
return v___f_3575_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__2(void){
_start:
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; 
v___x_3576_ = lean_box(0);
v___x_3577_ = lean_unsigned_to_nat(16u);
v___x_3578_ = lean_mk_array(v___x_3577_, v___x_3576_);
return v___x_3578_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v_pos2traces_3581_; 
v___x_3579_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__2, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__2_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__2);
v___x_3580_ = lean_unsigned_to_nat(0u);
v_pos2traces_3581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_3581_, 0, v___x_3580_);
lean_ctor_set(v_pos2traces_3581_, 1, v___x_3579_);
return v_pos2traces_3581_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9(lean_object* v_inst_3582_, lean_object* v___f_3583_, lean_object* v_toPure_3584_, lean_object* v_toBind_3585_, lean_object* v_inst_3586_, lean_object* v___f_3587_, lean_object* v_traces_3588_){
_start:
{
uint8_t v___x_3589_; 
v___x_3589_ = l_Lean_PersistentArray_isEmpty___redArg(v_traces_3588_);
if (v___x_3589_ == 0)
{
lean_object* v___f_3590_; lean_object* v___x_3591_; lean_object* v___f_3592_; lean_object* v_pos2traces_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___f_3590_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__1, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__1_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__1);
v___x_3591_ = lean_box(v___x_3589_);
lean_inc(v_toBind_3585_);
v___f_3592_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__8___boxed), 8, 6);
lean_closure_set(v___f_3592_, 0, v_inst_3582_);
lean_closure_set(v___f_3592_, 1, v___f_3590_);
lean_closure_set(v___f_3592_, 2, v___f_3583_);
lean_closure_set(v___f_3592_, 3, v_toPure_3584_);
lean_closure_set(v___f_3592_, 4, v___x_3591_);
lean_closure_set(v___f_3592_, 5, v_toBind_3585_);
v_pos2traces_3593_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__3, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__3_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__3);
v___x_3594_ = l_Lean_PersistentArray_forIn___redArg(v_inst_3586_, v_traces_3588_, v_pos2traces_3593_, v___f_3592_);
v___x_3595_ = lean_apply_4(v_toBind_3585_, lean_box(0), lean_box(0), v___x_3594_, v___f_3587_);
return v___x_3595_;
}
else
{
lean_object* v___x_3596_; lean_object* v___x_3597_; 
lean_dec(v___f_3587_);
lean_dec_ref(v_inst_3586_);
lean_dec(v_toBind_3585_);
lean_dec_ref(v___f_3583_);
lean_dec_ref(v_inst_3582_);
v___x_3596_ = lean_box(0);
v___x_3597_ = lean_apply_2(v_toPure_3584_, lean_box(0), v___x_3596_);
return v___x_3597_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___boxed(lean_object* v_inst_3598_, lean_object* v___f_3599_, lean_object* v_toPure_3600_, lean_object* v_toBind_3601_, lean_object* v_inst_3602_, lean_object* v___f_3603_, lean_object* v_traces_3604_){
_start:
{
lean_object* v_res_3605_; 
v_res_3605_ = l_Lean_addTraceAsMessages___redArg___lam__9(v_inst_3598_, v___f_3599_, v_toPure_3600_, v_toBind_3601_, v_inst_3602_, v___f_3603_, v_traces_3604_);
lean_dec_ref(v_traces_3604_);
return v_res_3605_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10(lean_object* v_toPure_3606_, lean_object* v_logMessage_3607_, lean_object* v_toBind_3608_, lean_object* v_toMonadFileMap_3609_, lean_object* v_getFileName_3610_, lean_object* v_inst_3611_, lean_object* v___f_3612_, lean_object* v___f_3613_, lean_object* v___f_3614_, lean_object* v_inst_3615_, lean_object* v___f_3616_, lean_object* v_inst_3617_, lean_object* v_____do__lift_3618_){
_start:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3622_ = l_Lean_KVMap_instValueBool;
v___x_3623_ = l_Lean_KVMap_instValueString;
v___x_3624_ = l_Lean_trace_profiler_output;
v___x_3625_ = l_Lean_Option_get_x3f___redArg(v___x_3623_, v_____do__lift_3618_, v___x_3624_);
if (!lean_is_scalar(v___x_3625_))
{
lean_dec_ref_known(v___x_3625_, 1);
lean_dec_ref(v_inst_3617_);
lean_dec_ref(v___f_3616_);
lean_dec_ref(v_inst_3615_);
lean_dec_ref(v___f_3614_);
lean_dec_ref(v___f_3613_);
lean_dec(v___f_3612_);
lean_dec_ref(v_inst_3611_);
lean_dec(v_getFileName_3610_);
lean_dec(v_toMonadFileMap_3609_);
lean_dec(v_toBind_3608_);
lean_dec(v_logMessage_3607_);
goto v___jp_3619_;
}
else
{
lean_object* v___x_3626_; lean_object* v___x_3627_; uint8_t v___x_3628_; 
v___x_3626_ = l_Lean_trace_profiler_serve;
v___x_3627_ = l_Lean_Option_get___redArg(v___x_3622_, v_____do__lift_3618_, v___x_3626_);
v___x_3628_ = lean_unbox(v___x_3627_);
lean_dec(v___x_3627_);
if (v___x_3628_ == 0)
{
uint8_t v___x_3629_; lean_object* v___x_3630_; lean_object* v___f_3631_; lean_object* v___f_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; 
v___x_3629_ = 1;
v___x_3630_ = lean_box(v___x_3629_);
lean_inc_ref_n(v_inst_3611_, 2);
lean_inc_n(v_toBind_3608_, 2);
lean_inc(v_toPure_3606_);
v___f_3631_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__6___boxed), 11, 10);
lean_closure_set(v___f_3631_, 0, v_toPure_3606_);
lean_closure_set(v___f_3631_, 1, v___x_3630_);
lean_closure_set(v___f_3631_, 2, v_logMessage_3607_);
lean_closure_set(v___f_3631_, 3, v_toBind_3608_);
lean_closure_set(v___f_3631_, 4, v_toMonadFileMap_3609_);
lean_closure_set(v___f_3631_, 5, v_getFileName_3610_);
lean_closure_set(v___f_3631_, 6, v_inst_3611_);
lean_closure_set(v___f_3631_, 7, v___f_3612_);
lean_closure_set(v___f_3631_, 8, v___f_3613_);
lean_closure_set(v___f_3631_, 9, v___f_3614_);
v___f_3632_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__9___boxed), 7, 6);
lean_closure_set(v___f_3632_, 0, v_inst_3615_);
lean_closure_set(v___f_3632_, 1, v___f_3616_);
lean_closure_set(v___f_3632_, 2, v_toPure_3606_);
lean_closure_set(v___f_3632_, 3, v_toBind_3608_);
lean_closure_set(v___f_3632_, 4, v_inst_3611_);
lean_closure_set(v___f_3632_, 5, v___f_3631_);
v___x_3633_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_3611_, v_inst_3617_);
v___x_3634_ = lean_apply_4(v_toBind_3608_, lean_box(0), lean_box(0), v___x_3633_, v___f_3632_);
return v___x_3634_;
}
else
{
lean_dec_ref(v_inst_3617_);
lean_dec_ref(v___f_3616_);
lean_dec_ref(v_inst_3615_);
lean_dec_ref(v___f_3614_);
lean_dec_ref(v___f_3613_);
lean_dec(v___f_3612_);
lean_dec_ref(v_inst_3611_);
lean_dec(v_getFileName_3610_);
lean_dec(v_toMonadFileMap_3609_);
lean_dec(v_toBind_3608_);
lean_dec(v_logMessage_3607_);
goto v___jp_3619_;
}
}
v___jp_3619_:
{
lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3620_ = lean_box(0);
v___x_3621_ = lean_apply_2(v_toPure_3606_, lean_box(0), v___x_3620_);
return v___x_3621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10___boxed(lean_object* v_toPure_3635_, lean_object* v_logMessage_3636_, lean_object* v_toBind_3637_, lean_object* v_toMonadFileMap_3638_, lean_object* v_getFileName_3639_, lean_object* v_inst_3640_, lean_object* v___f_3641_, lean_object* v___f_3642_, lean_object* v___f_3643_, lean_object* v_inst_3644_, lean_object* v___f_3645_, lean_object* v_inst_3646_, lean_object* v_____do__lift_3647_){
_start:
{
lean_object* v_res_3648_; 
v_res_3648_ = l_Lean_addTraceAsMessages___redArg___lam__10(v_toPure_3635_, v_logMessage_3636_, v_toBind_3637_, v_toMonadFileMap_3638_, v_getFileName_3639_, v_inst_3640_, v___f_3641_, v___f_3642_, v___f_3643_, v_inst_3644_, v___f_3645_, v_inst_3646_, v_____do__lift_3647_);
lean_dec_ref(v_____do__lift_3647_);
return v_res_3648_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg(lean_object* v_inst_3654_, lean_object* v_inst_3655_, lean_object* v_inst_3656_, lean_object* v_inst_3657_, lean_object* v_inst_3658_){
_start:
{
lean_object* v___f_3659_; lean_object* v_toApplicative_3660_; lean_object* v_toBind_3661_; lean_object* v_getOptionsUnrestricted_3662_; lean_object* v_toPure_3663_; lean_object* v_toMonadFileMap_3664_; lean_object* v_getFileName_3665_; lean_object* v_logMessage_3666_; lean_object* v___f_3667_; lean_object* v___f_3668_; lean_object* v___f_3669_; lean_object* v___f_3670_; lean_object* v___x_3671_; 
v___f_3659_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__1));
v_toApplicative_3660_ = lean_ctor_get(v_inst_3655_, 0);
v_toBind_3661_ = lean_ctor_get(v_inst_3655_, 1);
lean_inc_n(v_toBind_3661_, 2);
v_getOptionsUnrestricted_3662_ = lean_ctor_get(v_inst_3654_, 1);
lean_inc(v_getOptionsUnrestricted_3662_);
lean_dec_ref(v_inst_3654_);
v_toPure_3663_ = lean_ctor_get(v_toApplicative_3660_, 1);
lean_inc_n(v_toPure_3663_, 2);
v_toMonadFileMap_3664_ = lean_ctor_get(v_inst_3657_, 0);
lean_inc(v_toMonadFileMap_3664_);
v_getFileName_3665_ = lean_ctor_get(v_inst_3657_, 2);
lean_inc(v_getFileName_3665_);
v_logMessage_3666_ = lean_ctor_get(v_inst_3657_, 4);
lean_inc(v_logMessage_3666_);
lean_dec_ref(v_inst_3657_);
v___f_3667_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__2));
v___f_3668_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__3));
v___f_3669_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3669_, 0, v_toPure_3663_);
v___f_3670_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__10___boxed), 13, 12);
lean_closure_set(v___f_3670_, 0, v_toPure_3663_);
lean_closure_set(v___f_3670_, 1, v_logMessage_3666_);
lean_closure_set(v___f_3670_, 2, v_toBind_3661_);
lean_closure_set(v___f_3670_, 3, v_toMonadFileMap_3664_);
lean_closure_set(v___f_3670_, 4, v_getFileName_3665_);
lean_closure_set(v___f_3670_, 5, v_inst_3655_);
lean_closure_set(v___f_3670_, 6, v___f_3669_);
lean_closure_set(v___f_3670_, 7, v___f_3667_);
lean_closure_set(v___f_3670_, 8, v___f_3668_);
lean_closure_set(v___f_3670_, 9, v_inst_3656_);
lean_closure_set(v___f_3670_, 10, v___f_3659_);
lean_closure_set(v___f_3670_, 11, v_inst_3658_);
v___x_3671_ = lean_apply_4(v_toBind_3661_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3662_, v___f_3670_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages(lean_object* v_m_3672_, lean_object* v_inst_3673_, lean_object* v_inst_3674_, lean_object* v_inst_3675_, lean_object* v_inst_3676_, lean_object* v_inst_3677_){
_start:
{
lean_object* v___x_3678_; 
v___x_3678_ = l_Lean_addTraceAsMessages___redArg(v_inst_3673_, v_inst_3674_, v_inst_3675_, v_inst_3676_, v_inst_3677_);
return v___x_3678_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; 
v___x_3720_ = lean_unsigned_to_nat(2826257906u);
v___x_3721_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__17_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3722_ = l_Lean_Name_num___override(v___x_3721_, v___x_3720_);
return v___x_3722_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; 
v___x_3724_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__19_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3725_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3726_ = l_Lean_Name_str___override(v___x_3725_, v___x_3724_);
return v___x_3726_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; 
v___x_3728_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__21_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3729_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3730_ = l_Lean_Name_str___override(v___x_3729_, v___x_3728_);
return v___x_3730_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; 
v___x_3731_ = lean_unsigned_to_nat(2u);
v___x_3732_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3733_ = l_Lean_Name_num___override(v___x_3732_, v___x_3731_);
return v___x_3733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3735_; uint8_t v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; 
v___x_3735_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3736_ = 0;
v___x_3737_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3738_ = l_Lean_registerTraceClass(v___x_3735_, v___x_3736_, v___x_3737_);
return v___x_3738_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2____boxed(lean_object* v_a_3739_){
_start:
{
lean_object* v_res_3740_; 
v_res_3740_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_();
return v_res_3740_;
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
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3842689300____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_inheritedTraceOptions = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_inheritedTraceOptions);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_threshold = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_threshold);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_useHeartbeats = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_useHeartbeats);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_output = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_output);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_serve = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_serve);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trace_profiler_output_pp = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trace_profiler_output_pp);
lean_dec_ref(res);
res = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_();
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
