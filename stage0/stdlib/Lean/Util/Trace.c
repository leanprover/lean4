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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_addTrace___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___redArg___lam__0___closed__0;
static const lean_string_object l_Lean_addTrace___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_addTrace___redArg___lam__0___closed__1_value;
static const lean_array_object l_Lean_addTrace___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_addTrace___redArg___lam__0___closed__2_value;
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
static const lean_ctor_object l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_addTrace___redArg___lam__0___closed__1_value),((lean_object*)&l___private_Lean_Util_Trace_0__Lean_initFn___closed__2_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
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
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0;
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
static lean_once_cell_t l_Lean_trace_profiler_threshold_unitAdjusted___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_trace_profiler_threshold_unitAdjusted___closed__0;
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
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_214_) == 0)
{
uint8_t v___x_215_; 
v___x_215_ = 0;
return v___x_215_;
}
else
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
if (lean_obj_tag(v___x_258_) == 0)
{
goto v___jp_252_;
}
else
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
static double _init_l_Lean_addTrace___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_505_; double v___x_506_; 
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_float_of_nat(v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__0(lean_object* v_cls_510_, lean_object* v_msg_511_, lean_object* v_ref_512_, lean_object* v_s_513_){
_start:
{
uint64_t v_tid_514_; lean_object* v_traces_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_531_; 
v_tid_514_ = lean_ctor_get_uint64(v_s_513_, sizeof(void*)*1);
v_traces_515_ = lean_ctor_get(v_s_513_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v_s_513_);
if (v_isSharedCheck_531_ == 0)
{
v___x_517_ = v_s_513_;
v_isShared_518_ = v_isSharedCheck_531_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_traces_515_);
lean_dec(v_s_513_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_531_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
lean_object* v___x_519_; double v___x_520_; uint8_t v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_519_ = lean_box(0);
v___x_520_ = lean_float_once(&l_Lean_addTrace___redArg___lam__0___closed__0, &l_Lean_addTrace___redArg___lam__0___closed__0_once, _init_l_Lean_addTrace___redArg___lam__0___closed__0);
v___x_521_ = 0;
v___x_522_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__1));
v___x_523_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_523_, 0, v_cls_510_);
lean_ctor_set(v___x_523_, 1, v___x_519_);
lean_ctor_set(v___x_523_, 2, v___x_522_);
lean_ctor_set_float(v___x_523_, sizeof(void*)*3, v___x_520_);
lean_ctor_set_float(v___x_523_, sizeof(void*)*3 + 8, v___x_520_);
lean_ctor_set_uint8(v___x_523_, sizeof(void*)*3 + 16, v___x_521_);
v___x_524_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__2));
v___x_525_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_525_, 0, v___x_523_);
lean_ctor_set(v___x_525_, 1, v_msg_511_);
lean_ctor_set(v___x_525_, 2, v___x_524_);
v___x_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_526_, 0, v_ref_512_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
v___x_527_ = l_Lean_PersistentArray_push___redArg(v_traces_515_, v___x_526_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 0, v___x_527_);
v___x_529_ = v___x_517_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_527_);
lean_ctor_set_uint64(v_reuseFailAlloc_530_, sizeof(void*)*1, v_tid_514_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__1(lean_object* v_inst_532_, lean_object* v_cls_533_, lean_object* v_ref_534_, lean_object* v_msg_535_){
_start:
{
lean_object* v_modifyTraceState_536_; lean_object* v___f_537_; lean_object* v___x_538_; 
v_modifyTraceState_536_ = lean_ctor_get(v_inst_532_, 0);
lean_inc(v_modifyTraceState_536_);
lean_dec_ref(v_inst_532_);
v___f_537_ = lean_alloc_closure((void*)(l_Lean_addTrace___redArg___lam__0), 4, 3);
lean_closure_set(v___f_537_, 0, v_cls_533_);
lean_closure_set(v___f_537_, 1, v_msg_535_);
lean_closure_set(v___f_537_, 2, v_ref_534_);
v___x_538_ = lean_apply_1(v_modifyTraceState_536_, v___f_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg___lam__2(lean_object* v_inst_539_, lean_object* v_cls_540_, lean_object* v_inst_541_, lean_object* v_msg_542_, lean_object* v_toBind_543_, lean_object* v_ref_544_){
_start:
{
lean_object* v___f_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___f_545_ = lean_alloc_closure((void*)(l_Lean_addTrace___redArg___lam__1), 4, 3);
lean_closure_set(v___f_545_, 0, v_inst_539_);
lean_closure_set(v___f_545_, 1, v_cls_540_);
lean_closure_set(v___f_545_, 2, v_ref_544_);
v___x_546_ = lean_apply_1(v_inst_541_, v_msg_542_);
v___x_547_ = lean_apply_4(v_toBind_543_, lean_box(0), lean_box(0), v___x_546_, v___f_545_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___redArg(lean_object* v_inst_548_, lean_object* v_inst_549_, lean_object* v_inst_550_, lean_object* v_inst_551_, lean_object* v_cls_552_, lean_object* v_msg_553_){
_start:
{
lean_object* v_toBind_554_; lean_object* v_getRef_555_; lean_object* v___f_556_; lean_object* v___x_557_; 
v_toBind_554_ = lean_ctor_get(v_inst_548_, 1);
lean_inc_n(v_toBind_554_, 2);
lean_dec_ref(v_inst_548_);
v_getRef_555_ = lean_ctor_get(v_inst_550_, 0);
lean_inc(v_getRef_555_);
lean_dec_ref(v_inst_550_);
v___f_556_ = lean_alloc_closure((void*)(l_Lean_addTrace___redArg___lam__2), 6, 5);
lean_closure_set(v___f_556_, 0, v_inst_549_);
lean_closure_set(v___f_556_, 1, v_cls_552_);
lean_closure_set(v___f_556_, 2, v_inst_551_);
lean_closure_set(v___f_556_, 3, v_msg_553_);
lean_closure_set(v___f_556_, 4, v_toBind_554_);
v___x_557_ = lean_apply_4(v_toBind_554_, lean_box(0), lean_box(0), v_getRef_555_, v___f_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace(lean_object* v_m_558_, lean_object* v_inst_559_, lean_object* v_inst_560_, lean_object* v_inst_561_, lean_object* v_inst_562_, lean_object* v_cls_563_, lean_object* v_msg_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_addTrace___redArg(v_inst_559_, v_inst_560_, v_inst_561_, v_inst_562_, v_cls_563_, v_msg_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_trace___redArg___lam__0(lean_object* v_toPure_566_, lean_object* v_msg_567_, lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_inst_570_, lean_object* v_inst_571_, lean_object* v_cls_572_, uint8_t v_____do__lift_573_){
_start:
{
if (v_____do__lift_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; 
lean_dec(v_cls_572_);
lean_dec(v_inst_571_);
lean_dec_ref(v_inst_570_);
lean_dec_ref(v_inst_569_);
lean_dec_ref(v_inst_568_);
lean_dec_ref(v_msg_567_);
v___x_574_ = lean_box(0);
v___x_575_ = lean_apply_2(v_toPure_566_, lean_box(0), v___x_574_);
return v___x_575_;
}
else
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
lean_dec(v_toPure_566_);
v___x_576_ = lean_box(0);
v___x_577_ = lean_apply_1(v_msg_567_, v___x_576_);
v___x_578_ = l_Lean_addTrace___redArg(v_inst_568_, v_inst_569_, v_inst_570_, v_inst_571_, v_cls_572_, v___x_577_);
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace___redArg___lam__0___boxed(lean_object* v_toPure_579_, lean_object* v_msg_580_, lean_object* v_inst_581_, lean_object* v_inst_582_, lean_object* v_inst_583_, lean_object* v_inst_584_, lean_object* v_cls_585_, lean_object* v_____do__lift_586_){
_start:
{
uint8_t v_____do__lift_126__boxed_587_; lean_object* v_res_588_; 
v_____do__lift_126__boxed_587_ = lean_unbox(v_____do__lift_586_);
v_res_588_ = l_Lean_trace___redArg___lam__0(v_toPure_579_, v_msg_580_, v_inst_581_, v_inst_582_, v_inst_583_, v_inst_584_, v_cls_585_, v_____do__lift_126__boxed_587_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_trace___redArg(lean_object* v_inst_589_, lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_inst_592_, lean_object* v_inst_593_, lean_object* v_cls_594_, lean_object* v_msg_595_){
_start:
{
lean_object* v_toApplicative_596_; lean_object* v_toBind_597_; lean_object* v_getInheritedTraceOptions_598_; lean_object* v_toPure_599_; lean_object* v___f_600_; lean_object* v___f_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v_toApplicative_596_ = lean_ctor_get(v_inst_589_, 0);
v_toBind_597_ = lean_ctor_get(v_inst_589_, 1);
lean_inc_n(v_toBind_597_, 3);
v_getInheritedTraceOptions_598_ = lean_ctor_get(v_inst_590_, 2);
lean_inc(v_getInheritedTraceOptions_598_);
v_toPure_599_ = lean_ctor_get(v_toApplicative_596_, 1);
lean_inc_n(v_toPure_599_, 2);
lean_inc(v_cls_594_);
v___f_600_ = lean_alloc_closure((void*)(l_Lean_trace___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_600_, 0, v_toPure_599_);
lean_closure_set(v___f_600_, 1, v_msg_595_);
lean_closure_set(v___f_600_, 2, v_inst_589_);
lean_closure_set(v___f_600_, 3, v_inst_590_);
lean_closure_set(v___f_600_, 4, v_inst_591_);
lean_closure_set(v___f_600_, 5, v_inst_592_);
lean_closure_set(v___f_600_, 6, v_cls_594_);
v___f_601_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_601_, 0, v_inst_593_);
lean_closure_set(v___f_601_, 1, v_toPure_599_);
lean_closure_set(v___f_601_, 2, v_cls_594_);
lean_closure_set(v___f_601_, 3, v_toBind_597_);
v___x_602_ = lean_apply_4(v_toBind_597_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_598_, v___f_601_);
v___x_603_ = lean_apply_4(v_toBind_597_, lean_box(0), lean_box(0), v___x_602_, v___f_600_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_trace(lean_object* v_m_604_, lean_object* v_inst_605_, lean_object* v_inst_606_, lean_object* v_inst_607_, lean_object* v_inst_608_, lean_object* v_inst_609_, lean_object* v_cls_610_, lean_object* v_msg_611_){
_start:
{
lean_object* v_toApplicative_612_; lean_object* v_toBind_613_; lean_object* v_getInheritedTraceOptions_614_; lean_object* v_toPure_615_; lean_object* v___f_616_; lean_object* v___f_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v_toApplicative_612_ = lean_ctor_get(v_inst_605_, 0);
v_toBind_613_ = lean_ctor_get(v_inst_605_, 1);
lean_inc_n(v_toBind_613_, 3);
v_getInheritedTraceOptions_614_ = lean_ctor_get(v_inst_606_, 2);
lean_inc(v_getInheritedTraceOptions_614_);
v_toPure_615_ = lean_ctor_get(v_toApplicative_612_, 1);
lean_inc_n(v_toPure_615_, 2);
lean_inc(v_cls_610_);
v___f_616_ = lean_alloc_closure((void*)(l_Lean_trace___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_616_, 0, v_toPure_615_);
lean_closure_set(v___f_616_, 1, v_msg_611_);
lean_closure_set(v___f_616_, 2, v_inst_605_);
lean_closure_set(v___f_616_, 3, v_inst_606_);
lean_closure_set(v___f_616_, 4, v_inst_607_);
lean_closure_set(v___f_616_, 5, v_inst_608_);
lean_closure_set(v___f_616_, 6, v_cls_610_);
v___f_617_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_617_, 0, v_inst_609_);
lean_closure_set(v___f_617_, 1, v_toPure_615_);
lean_closure_set(v___f_617_, 2, v_cls_610_);
lean_closure_set(v___f_617_, 3, v_toBind_613_);
v___x_618_ = lean_apply_4(v_toBind_613_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_614_, v___f_617_);
v___x_619_ = lean_apply_4(v_toBind_613_, lean_box(0), lean_box(0), v___x_618_, v___f_616_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__0(lean_object* v_inst_620_, lean_object* v_inst_621_, lean_object* v_inst_622_, lean_object* v_inst_623_, lean_object* v_cls_624_, lean_object* v_msg_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l_Lean_addTrace___redArg(v_inst_620_, v_inst_621_, v_inst_622_, v_inst_623_, v_cls_624_, v_msg_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__1(lean_object* v_toPure_627_, lean_object* v_toBind_628_, lean_object* v_mkMsg_629_, lean_object* v___f_630_, uint8_t v_____do__lift_631_){
_start:
{
if (v_____do__lift_631_ == 0)
{
lean_object* v___x_632_; lean_object* v___x_633_; 
lean_dec(v___f_630_);
lean_dec(v_mkMsg_629_);
lean_dec(v_toBind_628_);
v___x_632_ = lean_box(0);
v___x_633_ = lean_apply_2(v_toPure_627_, lean_box(0), v___x_632_);
return v___x_633_;
}
else
{
lean_object* v___x_634_; 
lean_dec(v_toPure_627_);
v___x_634_ = lean_apply_4(v_toBind_628_, lean_box(0), lean_box(0), v_mkMsg_629_, v___f_630_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg___lam__1___boxed(lean_object* v_toPure_635_, lean_object* v_toBind_636_, lean_object* v_mkMsg_637_, lean_object* v___f_638_, lean_object* v_____do__lift_639_){
_start:
{
uint8_t v_____do__lift_132__boxed_640_; lean_object* v_res_641_; 
v_____do__lift_132__boxed_640_ = lean_unbox(v_____do__lift_639_);
v_res_641_ = l_Lean_traceM___redArg___lam__1(v_toPure_635_, v_toBind_636_, v_mkMsg_637_, v___f_638_, v_____do__lift_132__boxed_640_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM___redArg(lean_object* v_inst_642_, lean_object* v_inst_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_cls_647_, lean_object* v_mkMsg_648_){
_start:
{
lean_object* v_toApplicative_649_; lean_object* v_toBind_650_; lean_object* v_getInheritedTraceOptions_651_; lean_object* v_toPure_652_; lean_object* v___f_653_; lean_object* v___f_654_; lean_object* v___f_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v_toApplicative_649_ = lean_ctor_get(v_inst_642_, 0);
v_toBind_650_ = lean_ctor_get(v_inst_642_, 1);
lean_inc_n(v_toBind_650_, 4);
v_getInheritedTraceOptions_651_ = lean_ctor_get(v_inst_643_, 2);
lean_inc(v_getInheritedTraceOptions_651_);
v_toPure_652_ = lean_ctor_get(v_toApplicative_649_, 1);
lean_inc_n(v_toPure_652_, 2);
lean_inc(v_cls_647_);
v___f_653_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__0), 6, 5);
lean_closure_set(v___f_653_, 0, v_inst_642_);
lean_closure_set(v___f_653_, 1, v_inst_643_);
lean_closure_set(v___f_653_, 2, v_inst_644_);
lean_closure_set(v___f_653_, 3, v_inst_645_);
lean_closure_set(v___f_653_, 4, v_cls_647_);
v___f_654_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_654_, 0, v_toPure_652_);
lean_closure_set(v___f_654_, 1, v_toBind_650_);
lean_closure_set(v___f_654_, 2, v_mkMsg_648_);
lean_closure_set(v___f_654_, 3, v___f_653_);
v___f_655_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_655_, 0, v_inst_646_);
lean_closure_set(v___f_655_, 1, v_toPure_652_);
lean_closure_set(v___f_655_, 2, v_cls_647_);
lean_closure_set(v___f_655_, 3, v_toBind_650_);
v___x_656_ = lean_apply_4(v_toBind_650_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_651_, v___f_655_);
v___x_657_ = lean_apply_4(v_toBind_650_, lean_box(0), lean_box(0), v___x_656_, v___f_654_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_traceM(lean_object* v_m_658_, lean_object* v_inst_659_, lean_object* v_inst_660_, lean_object* v_inst_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_cls_664_, lean_object* v_mkMsg_665_){
_start:
{
lean_object* v_toApplicative_666_; lean_object* v_toBind_667_; lean_object* v_getInheritedTraceOptions_668_; lean_object* v_toPure_669_; lean_object* v___f_670_; lean_object* v___f_671_; lean_object* v___f_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v_toApplicative_666_ = lean_ctor_get(v_inst_659_, 0);
v_toBind_667_ = lean_ctor_get(v_inst_659_, 1);
lean_inc_n(v_toBind_667_, 4);
v_getInheritedTraceOptions_668_ = lean_ctor_get(v_inst_660_, 2);
lean_inc(v_getInheritedTraceOptions_668_);
v_toPure_669_ = lean_ctor_get(v_toApplicative_666_, 1);
lean_inc_n(v_toPure_669_, 2);
lean_inc(v_cls_664_);
v___f_670_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__0), 6, 5);
lean_closure_set(v___f_670_, 0, v_inst_659_);
lean_closure_set(v___f_670_, 1, v_inst_660_);
lean_closure_set(v___f_670_, 2, v_inst_661_);
lean_closure_set(v___f_670_, 3, v_inst_662_);
lean_closure_set(v___f_670_, 4, v_cls_664_);
v___f_671_ = lean_alloc_closure((void*)(l_Lean_traceM___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_671_, 0, v_toPure_669_);
lean_closure_set(v___f_671_, 1, v_toBind_667_);
lean_closure_set(v___f_671_, 2, v_mkMsg_665_);
lean_closure_set(v___f_671_, 3, v___f_670_);
v___f_672_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_672_, 0, v_inst_663_);
lean_closure_set(v___f_672_, 1, v_toPure_669_);
lean_closure_set(v___f_672_, 2, v_cls_664_);
lean_closure_set(v___f_672_, 3, v_toBind_667_);
v___x_673_ = lean_apply_4(v_toBind_667_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_668_, v___f_672_);
v___x_674_ = lean_apply_4(v_toBind_667_, lean_box(0), lean_box(0), v___x_673_, v___f_671_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1(lean_object* v_x_675_){
_start:
{
lean_object* v_msg_676_; 
v_msg_676_ = lean_ctor_get(v_x_675_, 1);
lean_inc_ref(v_msg_676_);
return v_msg_676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1___boxed(lean_object* v_x_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__1(v_x_677_);
lean_dec_ref(v_x_677_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__0(lean_object* v_ref_679_, lean_object* v_msg_680_, lean_object* v_oldTraces_681_, lean_object* v_s_682_){
_start:
{
uint64_t v_tid_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_692_; 
v_tid_683_ = lean_ctor_get_uint64(v_s_682_, sizeof(void*)*1);
v_isSharedCheck_692_ = !lean_is_exclusive(v_s_682_);
if (v_isSharedCheck_692_ == 0)
{
lean_object* v_unused_693_; 
v_unused_693_ = lean_ctor_get(v_s_682_, 0);
lean_dec(v_unused_693_);
v___x_685_ = v_s_682_;
v_isShared_686_ = v_isSharedCheck_692_;
goto v_resetjp_684_;
}
else
{
lean_dec(v_s_682_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_692_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_687_, 0, v_ref_679_);
lean_ctor_set(v___x_687_, 1, v_msg_680_);
v___x_688_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_681_, v___x_687_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 0, v___x_688_);
v___x_690_ = v___x_685_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_688_);
lean_ctor_set_uint64(v_reuseFailAlloc_691_, sizeof(void*)*1, v_tid_683_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__2(lean_object* v_ref_694_, lean_object* v_oldTraces_695_, lean_object* v_modifyTraceState_696_, lean_object* v_msg_697_){
_start:
{
lean_object* v___f_698_; lean_object* v___x_699_; 
v___f_698_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__0), 4, 3);
lean_closure_set(v___f_698_, 0, v_ref_694_);
lean_closure_set(v___f_698_, 1, v_msg_697_);
lean_closure_set(v___f_698_, 2, v_oldTraces_695_);
v___x_699_ = lean_apply_1(v_modifyTraceState_696_, v___f_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3(lean_object* v___f_719_, lean_object* v_data_720_, lean_object* v_msg_721_, lean_object* v_inst_722_, lean_object* v_toBind_723_, lean_object* v___f_724_, lean_object* v_____do__lift_725_){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; size_t v_sz_728_; size_t v___x_729_; lean_object* v___x_730_; lean_object* v_msg_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_726_ = l_Lean_PersistentArray_toArray___redArg(v_____do__lift_725_);
v___x_727_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9));
v_sz_728_ = lean_array_size(v___x_726_);
v___x_729_ = ((size_t)0ULL);
v___x_730_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_727_, v___f_719_, v_sz_728_, v___x_729_, v___x_726_);
v_msg_731_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_731_, 0, v_data_720_);
lean_ctor_set(v_msg_731_, 1, v_msg_721_);
lean_ctor_set(v_msg_731_, 2, v___x_730_);
v___x_732_ = lean_apply_1(v_inst_722_, v_msg_731_);
v___x_733_ = lean_apply_4(v_toBind_723_, lean_box(0), lean_box(0), v___x_732_, v___f_724_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___boxed(lean_object* v___f_734_, lean_object* v_data_735_, lean_object* v_msg_736_, lean_object* v_inst_737_, lean_object* v_toBind_738_, lean_object* v___f_739_, lean_object* v_____do__lift_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3(v___f_734_, v_data_735_, v_msg_736_, v_inst_737_, v_toBind_738_, v___f_739_, v_____do__lift_740_);
lean_dec_ref(v_____do__lift_740_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4(lean_object* v_ref_742_, lean_object* v_withRef_743_, lean_object* v___x_744_, lean_object* v_oldRef_745_){
_start:
{
lean_object* v_ref_746_; lean_object* v___x_747_; 
v_ref_746_ = l_Lean_replaceRef(v_ref_742_, v_oldRef_745_);
v___x_747_ = lean_apply_3(v_withRef_743_, lean_box(0), v_ref_746_, v___x_744_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed(lean_object* v_ref_748_, lean_object* v_withRef_749_, lean_object* v___x_750_, lean_object* v_oldRef_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4(v_ref_748_, v_withRef_749_, v___x_750_, v_oldRef_751_);
lean_dec(v_oldRef_751_);
lean_dec(v_ref_748_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(lean_object* v_inst_754_, lean_object* v_inst_755_, lean_object* v_inst_756_, lean_object* v_inst_757_, lean_object* v_oldTraces_758_, lean_object* v_data_759_, lean_object* v_ref_760_, lean_object* v_msg_761_){
_start:
{
lean_object* v_toApplicative_762_; lean_object* v_toBind_763_; lean_object* v_modifyTraceState_764_; lean_object* v_getTraceState_765_; lean_object* v_toPure_766_; lean_object* v_getRef_767_; lean_object* v_withRef_768_; lean_object* v___f_769_; lean_object* v___x_770_; lean_object* v___f_771_; lean_object* v___f_772_; lean_object* v___f_773_; lean_object* v___x_774_; lean_object* v___f_775_; lean_object* v___x_776_; 
v_toApplicative_762_ = lean_ctor_get(v_inst_754_, 0);
lean_inc_ref(v_toApplicative_762_);
v_toBind_763_ = lean_ctor_get(v_inst_754_, 1);
lean_inc_n(v_toBind_763_, 4);
lean_dec_ref(v_inst_754_);
v_modifyTraceState_764_ = lean_ctor_get(v_inst_755_, 0);
lean_inc(v_modifyTraceState_764_);
v_getTraceState_765_ = lean_ctor_get(v_inst_755_, 1);
lean_inc(v_getTraceState_765_);
lean_dec_ref(v_inst_755_);
v_toPure_766_ = lean_ctor_get(v_toApplicative_762_, 1);
lean_inc(v_toPure_766_);
lean_dec_ref(v_toApplicative_762_);
v_getRef_767_ = lean_ctor_get(v_inst_756_, 0);
lean_inc(v_getRef_767_);
v_withRef_768_ = lean_ctor_get(v_inst_756_, 1);
lean_inc(v_withRef_768_);
lean_dec_ref(v_inst_756_);
v___f_769_ = lean_alloc_closure((void*)(l_Lean_getTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_769_, 0, v_toPure_766_);
v___x_770_ = lean_apply_4(v_toBind_763_, lean_box(0), lean_box(0), v_getTraceState_765_, v___f_769_);
v___f_771_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___closed__0));
lean_inc(v_ref_760_);
v___f_772_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__2), 4, 3);
lean_closure_set(v___f_772_, 0, v_ref_760_);
lean_closure_set(v___f_772_, 1, v_oldTraces_758_);
lean_closure_set(v___f_772_, 2, v_modifyTraceState_764_);
v___f_773_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_773_, 0, v___f_771_);
lean_closure_set(v___f_773_, 1, v_data_759_);
lean_closure_set(v___f_773_, 2, v_msg_761_);
lean_closure_set(v___f_773_, 3, v_inst_757_);
lean_closure_set(v___f_773_, 4, v_toBind_763_);
lean_closure_set(v___f_773_, 5, v___f_772_);
v___x_774_ = lean_apply_4(v_toBind_763_, lean_box(0), lean_box(0), v___x_770_, v___f_773_);
v___f_775_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_775_, 0, v_ref_760_);
lean_closure_set(v___f_775_, 1, v_withRef_768_);
lean_closure_set(v___f_775_, 2, v___x_774_);
v___x_776_ = lean_apply_4(v_toBind_763_, lean_box(0), lean_box(0), v_getRef_767_, v___f_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode(lean_object* v_m_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_inst_781_, lean_object* v_oldTraces_782_, lean_object* v_data_783_, lean_object* v_ref_784_, lean_object* v_msg_785_){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_778_, v_inst_779_, v_inst_780_, v_inst_781_, v_oldTraces_782_, v_data_783_, v_ref_784_, v_msg_785_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(lean_object* v_name_787_, lean_object* v_decl_788_, lean_object* v_ref_789_){
_start:
{
lean_object* v_defValue_791_; lean_object* v_descr_792_; lean_object* v_deprecation_x3f_793_; lean_object* v___x_794_; uint8_t v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v_defValue_791_ = lean_ctor_get(v_decl_788_, 0);
v_descr_792_ = lean_ctor_get(v_decl_788_, 1);
v_deprecation_x3f_793_ = lean_ctor_get(v_decl_788_, 2);
v___x_794_ = lean_alloc_ctor(1, 0, 1);
v___x_795_ = lean_unbox(v_defValue_791_);
lean_ctor_set_uint8(v___x_794_, 0, v___x_795_);
lean_inc(v_deprecation_x3f_793_);
lean_inc_ref(v_descr_792_);
lean_inc_n(v_name_787_, 2);
v___x_796_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_796_, 0, v_name_787_);
lean_ctor_set(v___x_796_, 1, v_ref_789_);
lean_ctor_set(v___x_796_, 2, v___x_794_);
lean_ctor_set(v___x_796_, 3, v_descr_792_);
lean_ctor_set(v___x_796_, 4, v_deprecation_x3f_793_);
v___x_797_ = lean_register_option(v_name_787_, v___x_796_);
if (lean_obj_tag(v___x_797_) == 0)
{
lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_805_; 
v_isSharedCheck_805_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; 
v_unused_806_ = lean_ctor_get(v___x_797_, 0);
lean_dec(v_unused_806_);
v___x_799_ = v___x_797_;
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
else
{
lean_dec(v___x_797_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_801_; lean_object* v___x_803_; 
lean_inc(v_defValue_791_);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v_name_787_);
lean_ctor_set(v___x_801_, 1, v_defValue_791_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 0, v___x_801_);
v___x_803_ = v___x_799_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_801_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
else
{
lean_object* v_a_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_814_; 
lean_dec(v_name_787_);
v_a_807_ = lean_ctor_get(v___x_797_, 0);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_814_ == 0)
{
v___x_809_ = v___x_797_;
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_a_807_);
lean_dec(v___x_797_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v___x_812_; 
if (v_isShared_810_ == 0)
{
v___x_812_ = v___x_809_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_a_807_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
return v___x_812_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_815_, lean_object* v_decl_816_, lean_object* v_ref_817_, lean_object* v_a_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v_name_815_, v_decl_816_, v_ref_817_);
lean_dec_ref(v_decl_816_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_835_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_836_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_837_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_));
v___x_838_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_835_, v___x_836_, v___x_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4____boxed(lean_object* v_a_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4_();
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(lean_object* v_name_841_, lean_object* v_decl_842_, lean_object* v_ref_843_){
_start:
{
lean_object* v_defValue_845_; lean_object* v_descr_846_; lean_object* v_deprecation_x3f_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v_defValue_845_ = lean_ctor_get(v_decl_842_, 0);
v_descr_846_ = lean_ctor_get(v_decl_842_, 1);
v_deprecation_x3f_847_ = lean_ctor_get(v_decl_842_, 2);
lean_inc(v_defValue_845_);
v___x_848_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_848_, 0, v_defValue_845_);
lean_inc(v_deprecation_x3f_847_);
lean_inc_ref(v_descr_846_);
lean_inc_n(v_name_841_, 2);
v___x_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_849_, 0, v_name_841_);
lean_ctor_set(v___x_849_, 1, v_ref_843_);
lean_ctor_set(v___x_849_, 2, v___x_848_);
lean_ctor_set(v___x_849_, 3, v_descr_846_);
lean_ctor_set(v___x_849_, 4, v_deprecation_x3f_847_);
v___x_850_ = lean_register_option(v_name_841_, v___x_849_);
if (lean_obj_tag(v___x_850_) == 0)
{
lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_858_; 
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_850_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; 
v_unused_859_ = lean_ctor_get(v___x_850_, 0);
lean_dec(v_unused_859_);
v___x_852_ = v___x_850_;
v_isShared_853_ = v_isSharedCheck_858_;
goto v_resetjp_851_;
}
else
{
lean_dec(v___x_850_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_858_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_854_; lean_object* v___x_856_; 
lean_inc(v_defValue_845_);
v___x_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_854_, 0, v_name_841_);
lean_ctor_set(v___x_854_, 1, v_defValue_845_);
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 0, v___x_854_);
v___x_856_ = v___x_852_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_854_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
else
{
lean_object* v_a_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_867_; 
lean_dec(v_name_841_);
v_a_860_ = lean_ctor_get(v___x_850_, 0);
v_isSharedCheck_867_ = !lean_is_exclusive(v___x_850_);
if (v_isSharedCheck_867_ == 0)
{
v___x_862_ = v___x_850_;
v_isShared_863_ = v_isSharedCheck_867_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_a_860_);
lean_dec(v___x_850_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_867_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v___x_865_; 
if (v_isShared_863_ == 0)
{
v___x_865_ = v___x_862_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_a_860_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_868_, lean_object* v_decl_869_, lean_object* v_ref_870_, lean_object* v_a_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(v_name_868_, v_decl_869_, v_ref_870_);
lean_dec_ref(v_decl_869_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_889_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_890_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_891_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_));
v___x_892_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4__spec__0(v___x_889_, v___x_890_, v___x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4____boxed(lean_object* v_a_893_){
_start:
{
lean_object* v_res_894_; 
v_res_894_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2834694386____hygCtx___hyg_4_();
return v_res_894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_912_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_913_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_914_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_));
v___x_915_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_912_, v___x_913_, v___x_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4____boxed(lean_object* v_a_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_3737982518____hygCtx___hyg_4_();
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(lean_object* v_name_918_, lean_object* v_decl_919_, lean_object* v_ref_920_){
_start:
{
lean_object* v_defValue_922_; lean_object* v_descr_923_; lean_object* v_deprecation_x3f_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v_defValue_922_ = lean_ctor_get(v_decl_919_, 0);
v_descr_923_ = lean_ctor_get(v_decl_919_, 1);
v_deprecation_x3f_924_ = lean_ctor_get(v_decl_919_, 2);
lean_inc(v_defValue_922_);
v___x_925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_925_, 0, v_defValue_922_);
lean_inc(v_deprecation_x3f_924_);
lean_inc_ref(v_descr_923_);
lean_inc_n(v_name_918_, 2);
v___x_926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_926_, 0, v_name_918_);
lean_ctor_set(v___x_926_, 1, v_ref_920_);
lean_ctor_set(v___x_926_, 2, v___x_925_);
lean_ctor_set(v___x_926_, 3, v_descr_923_);
lean_ctor_set(v___x_926_, 4, v_deprecation_x3f_924_);
v___x_927_ = lean_register_option(v_name_918_, v___x_926_);
if (lean_obj_tag(v___x_927_) == 0)
{
lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_935_; 
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_927_);
if (v_isSharedCheck_935_ == 0)
{
lean_object* v_unused_936_; 
v_unused_936_ = lean_ctor_get(v___x_927_, 0);
lean_dec(v_unused_936_);
v___x_929_ = v___x_927_;
v_isShared_930_ = v_isSharedCheck_935_;
goto v_resetjp_928_;
}
else
{
lean_dec(v___x_927_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_935_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v___x_931_; lean_object* v___x_933_; 
lean_inc(v_defValue_922_);
v___x_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_931_, 0, v_name_918_);
lean_ctor_set(v___x_931_, 1, v_defValue_922_);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 0, v___x_931_);
v___x_933_ = v___x_929_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_931_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
else
{
lean_object* v_a_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_944_; 
lean_dec(v_name_918_);
v_a_937_ = lean_ctor_get(v___x_927_, 0);
v_isSharedCheck_944_ = !lean_is_exclusive(v___x_927_);
if (v_isSharedCheck_944_ == 0)
{
v___x_939_ = v___x_927_;
v_isShared_940_ = v_isSharedCheck_944_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_a_937_);
lean_dec(v___x_927_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_944_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v___x_942_; 
if (v_isShared_940_ == 0)
{
v___x_942_ = v___x_939_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_a_937_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_945_, lean_object* v_decl_946_, lean_object* v_ref_947_, lean_object* v_a_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(v_name_945_, v_decl_946_, v_ref_947_);
lean_dec_ref(v_decl_946_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_966_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_967_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_968_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_));
v___x_969_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4__spec__0(v___x_966_, v___x_967_, v___x_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4____boxed(lean_object* v_a_970_){
_start:
{
lean_object* v_res_971_; 
v_res_971_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_545552135____hygCtx___hyg_4_();
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_989_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_990_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_991_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_));
v___x_992_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_989_, v___x_990_, v___x_991_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4____boxed(lean_object* v_a_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1925802394____hygCtx___hyg_4_();
return v_res_994_;
}
}
LEAN_EXPORT uint8_t l_Lean_trace_profiler_isExporting(lean_object* v_opts_995_){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_996_ = l_Lean_KVMap_instValueBool;
v___x_997_ = l_Lean_KVMap_instValueString;
v___x_998_ = l_Lean_trace_profiler_output;
v___x_999_ = l_Lean_Option_get_x3f___redArg(v___x_997_, v_opts_995_, v___x_998_);
if (lean_obj_tag(v___x_999_) == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_1000_ = l_Lean_trace_profiler_serve;
v___x_1001_ = l_Lean_Option_get___redArg(v___x_996_, v_opts_995_, v___x_1000_);
v___x_1002_ = lean_unbox(v___x_1001_);
lean_dec(v___x_1001_);
return v___x_1002_;
}
else
{
uint8_t v___x_1003_; 
lean_dec_ref_known(v___x_999_, 1);
v___x_1003_ = 1;
return v___x_1003_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace_profiler_isExporting___boxed(lean_object* v_opts_1004_){
_start:
{
uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_res_1005_ = l_Lean_trace_profiler_isExporting(v_opts_1004_);
lean_dec_ref(v_opts_1004_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1026_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_1027_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__3_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_1028_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__4_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_));
v___x_1029_ = l_Lean_Option_register___at___00__private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_1728529786____hygCtx___hyg_4__spec__0(v___x_1026_, v___x_1027_, v___x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4____boxed(lean_object* v_a_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_4169215340____hygCtx___hyg_4_();
return v_res_1031_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1032_; double v___x_1033_; 
v___x_1032_ = lean_unsigned_to_nat(1000000000u);
v___x_1033_ = lean_float_of_nat(v___x_1032_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(lean_object* v_start_1034_, lean_object* v_a_1035_, lean_object* v_toPure_1036_, lean_object* v_stop_1037_){
_start:
{
double v___x_1038_; double v___x_1039_; double v___x_1040_; double v___x_1041_; double v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1038_ = lean_float_of_nat(v_start_1034_);
v___x_1039_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0, &l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0);
v___x_1040_ = lean_float_div(v___x_1038_, v___x_1039_);
v___x_1041_ = lean_float_of_nat(v_stop_1037_);
v___x_1042_ = lean_float_div(v___x_1041_, v___x_1039_);
v___x_1043_ = lean_box_float(v___x_1040_);
v___x_1044_ = lean_box_float(v___x_1042_);
v___x_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1043_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1046_, 0, v_a_1035_);
lean_ctor_set(v___x_1046_, 1, v___x_1045_);
v___x_1047_ = lean_apply_2(v_toPure_1036_, lean_box(0), v___x_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed(lean_object* v_start_1048_, lean_object* v_a_1049_, lean_object* v_toPure_1050_, lean_object* v_stop_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0(v_start_1048_, v_a_1049_, v_toPure_1050_, v_stop_1051_);
lean_dec(v_stop_1051_);
lean_dec(v_start_1048_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1(lean_object* v_start_1053_, lean_object* v_toPure_1054_, lean_object* v_toBind_1055_, lean_object* v___x_1056_, lean_object* v_a_1057_){
_start:
{
lean_object* v___f_1058_; lean_object* v___x_1059_; 
v___f_1058_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1058_, 0, v_start_1053_);
lean_closure_set(v___f_1058_, 1, v_a_1057_);
lean_closure_set(v___f_1058_, 2, v_toPure_1054_);
v___x_1059_ = lean_apply_4(v_toBind_1055_, lean_box(0), lean_box(0), v___x_1056_, v___f_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2(lean_object* v_toPure_1060_, lean_object* v_toBind_1061_, lean_object* v___x_1062_, lean_object* v_act_1063_, lean_object* v_start_1064_){
_start:
{
lean_object* v___f_1065_; lean_object* v___x_1066_; 
lean_inc(v_toBind_1061_);
v___f_1065_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1065_, 0, v_start_1064_);
lean_closure_set(v___f_1065_, 1, v_toPure_1060_);
lean_closure_set(v___f_1065_, 2, v_toBind_1061_);
lean_closure_set(v___f_1065_, 3, v___x_1062_);
v___x_1066_ = lean_apply_4(v_toBind_1061_, lean_box(0), lean_box(0), v_act_1063_, v___f_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(lean_object* v_start_1067_, lean_object* v_a_1068_, lean_object* v_toPure_1069_, lean_object* v_stop_1070_){
_start:
{
double v___x_1071_; double v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1071_ = lean_float_of_nat(v_start_1067_);
v___x_1072_ = lean_float_of_nat(v_stop_1070_);
v___x_1073_ = lean_box_float(v___x_1071_);
v___x_1074_ = lean_box_float(v___x_1072_);
v___x_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1073_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1076_, 0, v_a_1068_);
lean_ctor_set(v___x_1076_, 1, v___x_1075_);
v___x_1077_ = lean_apply_2(v_toPure_1069_, lean_box(0), v___x_1076_);
return v___x_1077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed(lean_object* v_start_1078_, lean_object* v_a_1079_, lean_object* v_toPure_1080_, lean_object* v_stop_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3(v_start_1078_, v_a_1079_, v_toPure_1080_, v_stop_1081_);
lean_dec(v_stop_1081_);
lean_dec(v_start_1078_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4(lean_object* v_start_1083_, lean_object* v_toPure_1084_, lean_object* v_toBind_1085_, lean_object* v___x_1086_, lean_object* v_a_1087_){
_start:
{
lean_object* v___f_1088_; lean_object* v___x_1089_; 
v___f_1088_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1088_, 0, v_start_1083_);
lean_closure_set(v___f_1088_, 1, v_a_1087_);
lean_closure_set(v___f_1088_, 2, v_toPure_1084_);
v___x_1089_ = lean_apply_4(v_toBind_1085_, lean_box(0), lean_box(0), v___x_1086_, v___f_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5(lean_object* v_toPure_1090_, lean_object* v_toBind_1091_, lean_object* v___x_1092_, lean_object* v_act_1093_, lean_object* v_start_1094_){
_start:
{
lean_object* v___f_1095_; lean_object* v___x_1096_; 
lean_inc(v_toBind_1091_);
v___f_1095_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1095_, 0, v_start_1094_);
lean_closure_set(v___f_1095_, 1, v_toPure_1090_);
lean_closure_set(v___f_1095_, 2, v_toBind_1091_);
lean_closure_set(v___f_1095_, 3, v___x_1092_);
v___x_1096_ = lean_apply_4(v_toBind_1091_, lean_box(0), lean_box(0), v_act_1093_, v___f_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(lean_object* v_inst_1099_, lean_object* v_inst_1100_, lean_object* v_opts_1101_, lean_object* v_act_1102_){
_start:
{
lean_object* v___x_1103_; lean_object* v_toApplicative_1104_; lean_object* v_toBind_1105_; lean_object* v_toPure_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v___x_1103_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1104_ = lean_ctor_get(v_inst_1099_, 0);
lean_inc_ref(v_toApplicative_1104_);
v_toBind_1105_ = lean_ctor_get(v_inst_1099_, 1);
lean_inc(v_toBind_1105_);
lean_dec_ref(v_inst_1099_);
v_toPure_1106_ = lean_ctor_get(v_toApplicative_1104_, 1);
lean_inc(v_toPure_1106_);
lean_dec_ref(v_toApplicative_1104_);
v___x_1107_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1108_ = l_Lean_Option_get___redArg(v___x_1103_, v_opts_1101_, v___x_1107_);
v___x_1109_ = lean_unbox(v___x_1108_);
lean_dec(v___x_1108_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___f_1112_; lean_object* v___x_1113_; 
v___x_1110_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1111_ = lean_apply_2(v_inst_1100_, lean_box(0), v___x_1110_);
lean_inc(v___x_1111_);
lean_inc(v_toBind_1105_);
v___f_1112_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1112_, 0, v_toPure_1106_);
lean_closure_set(v___f_1112_, 1, v_toBind_1105_);
lean_closure_set(v___f_1112_, 2, v___x_1111_);
lean_closure_set(v___f_1112_, 3, v_act_1102_);
v___x_1113_ = lean_apply_4(v_toBind_1105_, lean_box(0), lean_box(0), v___x_1111_, v___f_1112_);
return v___x_1113_;
}
else
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___f_1116_; lean_object* v___x_1117_; 
v___x_1114_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1115_ = lean_apply_2(v_inst_1100_, lean_box(0), v___x_1114_);
lean_inc(v___x_1115_);
lean_inc(v_toBind_1105_);
v___f_1116_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1116_, 0, v_toPure_1106_);
lean_closure_set(v___f_1116_, 1, v_toBind_1105_);
lean_closure_set(v___f_1116_, 2, v___x_1115_);
lean_closure_set(v___f_1116_, 3, v_act_1102_);
v___x_1117_ = lean_apply_4(v_toBind_1105_, lean_box(0), lean_box(0), v___x_1115_, v___f_1116_);
return v___x_1117_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___boxed(lean_object* v_inst_1118_, lean_object* v_inst_1119_, lean_object* v_opts_1120_, lean_object* v_act_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg(v_inst_1118_, v_inst_1119_, v_opts_1120_, v_act_1121_);
lean_dec_ref(v_opts_1120_);
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop(lean_object* v_00_u03b1_1123_, lean_object* v_m_1124_, lean_object* v_inst_1125_, lean_object* v_inst_1126_, lean_object* v_opts_1127_, lean_object* v_act_1128_){
_start:
{
lean_object* v___x_1129_; lean_object* v_toApplicative_1130_; lean_object* v_toBind_1131_; lean_object* v_toPure_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v___x_1129_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1130_ = lean_ctor_get(v_inst_1125_, 0);
lean_inc_ref(v_toApplicative_1130_);
v_toBind_1131_ = lean_ctor_get(v_inst_1125_, 1);
lean_inc(v_toBind_1131_);
lean_dec_ref(v_inst_1125_);
v_toPure_1132_ = lean_ctor_get(v_toApplicative_1130_, 1);
lean_inc(v_toPure_1132_);
lean_dec_ref(v_toApplicative_1130_);
v___x_1133_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1134_ = l_Lean_Option_get___redArg(v___x_1129_, v_opts_1127_, v___x_1133_);
v___x_1135_ = lean_unbox(v___x_1134_);
lean_dec(v___x_1134_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___f_1138_; lean_object* v___x_1139_; 
v___x_1136_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1137_ = lean_apply_2(v_inst_1126_, lean_box(0), v___x_1136_);
lean_inc(v___x_1137_);
lean_inc(v_toBind_1131_);
v___f_1138_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1138_, 0, v_toPure_1132_);
lean_closure_set(v___f_1138_, 1, v_toBind_1131_);
lean_closure_set(v___f_1138_, 2, v___x_1137_);
lean_closure_set(v___f_1138_, 3, v_act_1128_);
v___x_1139_ = lean_apply_4(v_toBind_1131_, lean_box(0), lean_box(0), v___x_1137_, v___f_1138_);
return v___x_1139_;
}
else
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___f_1142_; lean_object* v___x_1143_; 
v___x_1140_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1141_ = lean_apply_2(v_inst_1126_, lean_box(0), v___x_1140_);
lean_inc(v___x_1141_);
lean_inc(v_toBind_1131_);
v___f_1142_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1142_, 0, v_toPure_1132_);
lean_closure_set(v___f_1142_, 1, v_toBind_1131_);
lean_closure_set(v___f_1142_, 2, v___x_1141_);
lean_closure_set(v___f_1142_, 3, v_act_1128_);
v___x_1143_ = lean_apply_4(v_toBind_1131_, lean_box(0), lean_box(0), v___x_1141_, v___f_1142_);
return v___x_1143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withStartStop___boxed(lean_object* v_00_u03b1_1144_, lean_object* v_m_1145_, lean_object* v_inst_1146_, lean_object* v_inst_1147_, lean_object* v_opts_1148_, lean_object* v_act_1149_){
_start:
{
lean_object* v_res_1150_; 
v_res_1150_ = l___private_Lean_Util_Trace_0__Lean_withStartStop(v_00_u03b1_1144_, v_m_1145_, v_inst_1146_, v_inst_1147_, v_opts_1148_, v_act_1149_);
lean_dec_ref(v_opts_1148_);
return v_res_1150_;
}
}
static double _init_l_Lean_trace_profiler_threshold_unitAdjusted___closed__0(void){
_start:
{
lean_object* v___x_1151_; double v___x_1152_; 
v___x_1151_ = lean_unsigned_to_nat(1000u);
v___x_1152_ = lean_float_of_nat(v___x_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT double l_Lean_trace_profiler_threshold_unitAdjusted(lean_object* v_o_1153_){
_start:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; uint8_t v___x_1158_; 
v___x_1154_ = l_Lean_KVMap_instValueBool;
v___x_1155_ = l_Lean_KVMap_instValueNat;
v___x_1156_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1157_ = l_Lean_Option_get___redArg(v___x_1154_, v_o_1153_, v___x_1156_);
v___x_1158_ = lean_unbox(v___x_1157_);
lean_dec(v___x_1157_);
if (v___x_1158_ == 0)
{
lean_object* v___x_1159_; lean_object* v___x_1160_; double v___x_1161_; double v___x_1162_; double v___x_1163_; 
v___x_1159_ = l_Lean_trace_profiler_threshold;
v___x_1160_ = l_Lean_Option_get___redArg(v___x_1155_, v_o_1153_, v___x_1159_);
v___x_1161_ = lean_float_of_nat(v___x_1160_);
lean_dec(v___x_1160_);
v___x_1162_ = lean_float_once(&l_Lean_trace_profiler_threshold_unitAdjusted___closed__0, &l_Lean_trace_profiler_threshold_unitAdjusted___closed__0_once, _init_l_Lean_trace_profiler_threshold_unitAdjusted___closed__0);
v___x_1163_ = lean_float_div(v___x_1161_, v___x_1162_);
return v___x_1163_;
}
else
{
lean_object* v___x_1164_; lean_object* v___x_1165_; double v___x_1166_; 
v___x_1164_ = l_Lean_trace_profiler_threshold;
v___x_1165_ = l_Lean_Option_get___redArg(v___x_1155_, v_o_1153_, v___x_1164_);
v___x_1166_ = lean_float_of_nat(v___x_1165_);
lean_dec(v___x_1165_);
return v___x_1166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_trace_profiler_threshold_unitAdjusted___boxed(lean_object* v_o_1167_){
_start:
{
double v_res_1168_; lean_object* v_r_1169_; 
v_res_1168_ = l_Lean_trace_profiler_threshold_unitAdjusted(v_o_1167_);
lean_dec_ref(v_o_1167_);
v_r_1169_ = lean_box_float(v_res_1168_);
return v_r_1169_;
}
}
static lean_object* _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0(void){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = l_instMonadExceptOfEIO___redArg();
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg(){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = lean_obj_once(&l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0, &l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once, _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO___redArg___boxed(lean_object* v___dummy_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_Lean_instMonadAlwaysExceptEIO___redArg();
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptEIO(lean_object* v_00_u03b5_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = lean_obj_once(&l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0, &l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0_once, _init_l_Lean_instMonadAlwaysExceptEIO___redArg___closed__0);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT___redArg(lean_object* v_inst_1177_, lean_object* v_always_1178_){
_start:
{
lean_object* v___f_1179_; lean_object* v___f_1180_; lean_object* v___x_1181_; 
lean_inc_ref(v_always_1178_);
v___f_1179_ = lean_alloc_closure((void*)(l_StateT_instMonadExceptOf___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1179_, 0, v_always_1178_);
lean_closure_set(v___f_1179_, 1, v_inst_1177_);
v___f_1180_ = lean_alloc_closure((void*)(l_StateT_instMonadExceptOf___redArg___lam__3), 5, 1);
lean_closure_set(v___f_1180_, 0, v_always_1178_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___f_1179_);
lean_ctor_set(v___x_1181_, 1, v___f_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateT(lean_object* v_m_1182_, lean_object* v_inst_1183_, lean_object* v_00_u03b5_1184_, lean_object* v_00_u03c3_1185_, lean_object* v_always_1186_){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = l_Lean_instMonadAlwaysExceptStateT___redArg(v_inst_1183_, v_always_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(lean_object* v_always_1188_){
_start:
{
lean_object* v___f_1189_; lean_object* v___f_1190_; lean_object* v___x_1191_; 
lean_inc_ref(v_always_1188_);
v___f_1189_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1189_, 0, v_always_1188_);
v___f_1190_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1190_, 0, v_always_1188_);
v___x_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___f_1189_);
lean_ctor_set(v___x_1191_, 1, v___f_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27(lean_object* v_m_1192_, lean_object* v_00_u03b5_1193_, lean_object* v_00_u03c9_1194_, lean_object* v_00_u03c3_1195_, lean_object* v_always_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v_always_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT___redArg(lean_object* v_always_1198_){
_start:
{
lean_object* v___f_1199_; lean_object* v___f_1200_; lean_object* v___x_1201_; 
lean_inc_ref(v_always_1198_);
v___f_1199_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1199_, 0, v_always_1198_);
v___f_1200_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1200_, 0, v_always_1198_);
v___x_1201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___f_1199_);
lean_ctor_set(v___x_1201_, 1, v___f_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptReaderT(lean_object* v_m_1202_, lean_object* v_00_u03b5_1203_, lean_object* v_00_u03c1_1204_, lean_object* v_always_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v_always_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT___redArg(lean_object* v_always_1207_, lean_object* v_inst_1208_, lean_object* v_inst_1209_, lean_object* v_inst_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_1208_, v_inst_1209_, v_inst_1210_, v_always_1207_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadAlwaysExceptMonadCacheT(lean_object* v_00_u03b1_1212_, lean_object* v_m_1213_, lean_object* v_00_u03b5_1214_, lean_object* v_00_u03c9_1215_, lean_object* v_00_u03b2_1216_, lean_object* v_always_1217_, lean_object* v_inst_1218_, lean_object* v_inst_1219_, lean_object* v_inst_1220_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_1218_, v_inst_1219_, v_inst_1220_, v_always_1217_);
return v___x_1221_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultBool___redArg___lam__0(lean_object* v_x_1228_){
_start:
{
if (lean_obj_tag(v_x_1228_) == 0)
{
uint8_t v___x_1229_; 
v___x_1229_ = 2;
return v___x_1229_;
}
else
{
lean_object* v_a_1230_; uint8_t v___x_1231_; 
v_a_1230_ = lean_ctor_get(v_x_1228_, 0);
v___x_1231_ = lean_unbox(v_a_1230_);
if (v___x_1231_ == 0)
{
uint8_t v___x_1232_; 
v___x_1232_ = 1;
return v___x_1232_;
}
else
{
uint8_t v___x_1233_; 
v___x_1233_ = 0;
return v___x_1233_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___lam__0___boxed(lean_object* v_x_1234_){
_start:
{
uint8_t v_res_1235_; lean_object* v_r_1236_; 
v_res_1235_ = l_Lean_instExceptToTraceResultBool___redArg___lam__0(v_x_1234_);
lean_dec_ref(v_x_1234_);
v_r_1236_ = lean_box(v_res_1235_);
return v_r_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg(){
_start:
{
lean_object* v___f_1239_; 
v___f_1239_ = ((lean_object*)(l_Lean_instExceptToTraceResultBool___redArg___closed__0));
return v___f_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool___redArg___boxed(lean_object* v___dummy_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_instExceptToTraceResultBool___redArg();
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultBool(lean_object* v_00_u03b5_1242_){
_start:
{
lean_object* v___f_1243_; 
v___f_1243_ = ((lean_object*)(l_Lean_instExceptToTraceResultBool___redArg___closed__0));
return v___f_1243_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultOption___redArg___lam__0(lean_object* v_x_1244_){
_start:
{
if (lean_obj_tag(v_x_1244_) == 0)
{
uint8_t v___x_1245_; 
v___x_1245_ = 2;
return v___x_1245_;
}
else
{
lean_object* v_a_1246_; 
v_a_1246_ = lean_ctor_get(v_x_1244_, 0);
if (lean_obj_tag(v_a_1246_) == 0)
{
uint8_t v___x_1247_; 
v___x_1247_ = 1;
return v___x_1247_;
}
else
{
uint8_t v___x_1248_; 
v___x_1248_ = 0;
return v___x_1248_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___lam__0___boxed(lean_object* v_x_1249_){
_start:
{
uint8_t v_res_1250_; lean_object* v_r_1251_; 
v_res_1250_ = l_Lean_instExceptToTraceResultOption___redArg___lam__0(v_x_1249_);
lean_dec_ref(v_x_1249_);
v_r_1251_ = lean_box(v_res_1250_);
return v_r_1251_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg(){
_start:
{
lean_object* v___f_1254_; 
v___f_1254_ = ((lean_object*)(l_Lean_instExceptToTraceResultOption___redArg___closed__0));
return v___f_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption___redArg___boxed(lean_object* v___dummy_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Lean_instExceptToTraceResultOption___redArg();
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultOption(lean_object* v_00_u03b1_1257_, lean_object* v_00_u03b5_1258_){
_start:
{
lean_object* v___f_1259_; 
v___f_1259_ = ((lean_object*)(l_Lean_instExceptToTraceResultOption___redArg___closed__0));
return v___f_1259_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResultExpr___redArg___lam__0(lean_object* v_x_1260_){
_start:
{
if (lean_obj_tag(v_x_1260_) == 0)
{
uint8_t v___x_1261_; 
v___x_1261_ = 2;
return v___x_1261_;
}
else
{
lean_object* v_a_1262_; uint8_t v___x_1263_; 
v_a_1262_ = lean_ctor_get(v_x_1260_, 0);
v___x_1263_ = l_Lean_Expr_hasSyntheticSorry(v_a_1262_);
if (v___x_1263_ == 0)
{
uint8_t v___x_1264_; 
v___x_1264_ = 0;
return v___x_1264_;
}
else
{
uint8_t v___x_1265_; 
v___x_1265_ = 1;
return v___x_1265_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed(lean_object* v_x_1266_){
_start:
{
uint8_t v_res_1267_; lean_object* v_r_1268_; 
v_res_1267_ = l_Lean_instExceptToTraceResultExpr___redArg___lam__0(v_x_1266_);
lean_dec_ref(v_x_1266_);
v_r_1268_ = lean_box(v_res_1267_);
return v_r_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg(){
_start:
{
lean_object* v___f_1271_; 
v___f_1271_ = ((lean_object*)(l_Lean_instExceptToTraceResultExpr___redArg___closed__0));
return v___f_1271_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr___redArg___boxed(lean_object* v___dummy_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l_Lean_instExceptToTraceResultExpr___redArg();
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResultExpr(lean_object* v_00_u03b5_1274_){
_start:
{
lean_object* v___f_1275_; 
v___f_1275_ = ((lean_object*)(l_Lean_instExceptToTraceResultExpr___redArg___closed__0));
return v___f_1275_;
}
}
LEAN_EXPORT uint8_t l_Lean_instExceptToTraceResult___redArg___lam__0(lean_object* v_x_1276_){
_start:
{
if (lean_obj_tag(v_x_1276_) == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = 2;
return v___x_1277_;
}
else
{
uint8_t v___x_1278_; 
v___x_1278_ = 0;
return v___x_1278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___lam__0___boxed(lean_object* v_x_1279_){
_start:
{
uint8_t v_res_1280_; lean_object* v_r_1281_; 
v_res_1280_ = l_Lean_instExceptToTraceResult___redArg___lam__0(v_x_1279_);
lean_dec_ref(v_x_1279_);
v_r_1281_ = lean_box(v_res_1280_);
return v_r_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg(){
_start:
{
lean_object* v___f_1284_; 
v___f_1284_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
return v___f_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult___redArg___boxed(lean_object* v___dummy_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l_Lean_instExceptToTraceResult___redArg();
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_instExceptToTraceResult(lean_object* v_00_u03b1_1287_, lean_object* v_00_u03b5_1288_){
_start:
{
lean_object* v___f_1289_; 
v___f_1289_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
return v___f_1289_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___redArg(lean_object* v_inst_1290_, lean_object* v_e_1291_){
_start:
{
lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1292_ = lean_apply_1(v_inst_1290_, v_e_1291_);
v___x_1293_ = lean_unbox(v___x_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___redArg___boxed(lean_object* v_inst_1294_, lean_object* v_e_1295_){
_start:
{
uint8_t v_res_1296_; lean_object* v_r_1297_; 
v_res_1296_ = l_Lean_Except_toTraceResult___redArg(v_inst_1294_, v_e_1295_);
v_r_1297_ = lean_box(v_res_1296_);
return v_r_1297_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult(lean_object* v_00_u03b1_1298_, lean_object* v_00_u03b5_1299_, lean_object* v_inst_1300_, lean_object* v_e_1301_){
_start:
{
lean_object* v___x_1302_; uint8_t v___x_1303_; 
v___x_1302_ = lean_apply_1(v_inst_1300_, v_e_1301_);
v___x_1303_ = lean_unbox(v___x_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___boxed(lean_object* v_00_u03b1_1304_, lean_object* v_00_u03b5_1305_, lean_object* v_inst_1306_, lean_object* v_e_1307_){
_start:
{
uint8_t v_res_1308_; lean_object* v_r_1309_; 
v_res_1308_ = l_Lean_Except_toTraceResult(v_00_u03b1_1304_, v_00_u03b5_1305_, v_inst_1306_, v_e_1307_);
v_r_1309_ = lean_box(v_res_1308_);
return v_r_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0(lean_object* v_oldTraces_1310_, lean_object* v_s_1311_){
_start:
{
uint64_t v_tid_1312_; lean_object* v_traces_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1321_; 
v_tid_1312_ = lean_ctor_get_uint64(v_s_1311_, sizeof(void*)*1);
v_traces_1313_ = lean_ctor_get(v_s_1311_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v_s_1311_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1315_ = v_s_1311_;
v_isShared_1316_ = v_isSharedCheck_1321_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_traces_1313_);
lean_dec(v_s_1311_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1321_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___x_1317_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1310_, v_traces_1313_);
lean_dec_ref(v_traces_1313_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 0, v___x_1317_);
v___x_1319_ = v___x_1315_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v___x_1317_);
lean_ctor_set_uint64(v_reuseFailAlloc_1320_, sizeof(void*)*1, v_tid_1312_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__0));
v___x_1324_ = l_Lean_stringToMessageData(v___x_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(lean_object* v_toPure_1325_, lean_object* v_x_1326_){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___closed__1);
v___x_1328_ = lean_apply_2(v_toPure_1325_, lean_box(0), v___x_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed(lean_object* v_toPure_1329_, lean_object* v_x_1330_){
_start:
{
lean_object* v_res_1331_; 
v_res_1331_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1(v_toPure_1329_, v_x_1330_);
lean_dec(v_x_1330_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2(lean_object* v_inst_1332_, lean_object* v___x_1333_, lean_object* v_fst_1334_, lean_object* v_____r_1335_){
_start:
{
lean_object* v___x_1336_; 
v___x_1336_ = l_MonadExcept_ofExcept___redArg(v_inst_1332_, v___x_1333_, v_fst_1334_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(lean_object* v_inst_1337_, lean_object* v_inst_1338_, lean_object* v_inst_1339_, lean_object* v_inst_1340_, lean_object* v_oldTraces_1341_, lean_object* v_ref_1342_, lean_object* v_toBind_1343_, lean_object* v___f_1344_, lean_object* v_inst_1345_, lean_object* v_fst_1346_, lean_object* v_cls_1347_, uint8_t v_collapsed_1348_, lean_object* v_tag_1349_, lean_object* v___x_1350_, double v_fst_1351_, double v_snd_1352_, lean_object* v_m_1353_){
_start:
{
lean_object* v_data_1355_; lean_object* v_result_1358_; lean_object* v___x_1359_; double v___x_1360_; lean_object* v_data_1361_; uint8_t v___x_1362_; 
v_result_1358_ = lean_apply_1(v_inst_1345_, v_fst_1346_);
v___x_1359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1359_, 0, v_result_1358_);
v___x_1360_ = lean_float_once(&l_Lean_addTrace___redArg___lam__0___closed__0, &l_Lean_addTrace___redArg___lam__0___closed__0_once, _init_l_Lean_addTrace___redArg___lam__0___closed__0);
lean_inc_ref(v_tag_1349_);
lean_inc_ref(v___x_1359_);
lean_inc(v_cls_1347_);
v_data_1361_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1361_, 0, v_cls_1347_);
lean_ctor_set(v_data_1361_, 1, v___x_1359_);
lean_ctor_set(v_data_1361_, 2, v_tag_1349_);
lean_ctor_set_float(v_data_1361_, sizeof(void*)*3, v___x_1360_);
lean_ctor_set_float(v_data_1361_, sizeof(void*)*3 + 8, v___x_1360_);
lean_ctor_set_uint8(v_data_1361_, sizeof(void*)*3 + 16, v_collapsed_1348_);
v___x_1362_ = lean_unbox(v___x_1350_);
if (v___x_1362_ == 0)
{
lean_dec_ref_known(v___x_1359_, 1);
lean_dec_ref(v_tag_1349_);
lean_dec(v_cls_1347_);
v_data_1355_ = v_data_1361_;
goto v___jp_1354_;
}
else
{
lean_object* v_data_1363_; 
lean_dec_ref_known(v_data_1361_, 3);
v_data_1363_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1363_, 0, v_cls_1347_);
lean_ctor_set(v_data_1363_, 1, v___x_1359_);
lean_ctor_set(v_data_1363_, 2, v_tag_1349_);
lean_ctor_set_float(v_data_1363_, sizeof(void*)*3, v_fst_1351_);
lean_ctor_set_float(v_data_1363_, sizeof(void*)*3 + 8, v_snd_1352_);
lean_ctor_set_uint8(v_data_1363_, sizeof(void*)*3 + 16, v_collapsed_1348_);
v_data_1355_ = v_data_1363_;
goto v___jp_1354_;
}
v___jp_1354_:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1356_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_1337_, v_inst_1338_, v_inst_1339_, v_inst_1340_, v_oldTraces_1341_, v_data_1355_, v_ref_1342_, v_m_1353_);
v___x_1357_ = lean_apply_4(v_toBind_1343_, lean_box(0), lean_box(0), v___x_1356_, v___f_1344_);
return v___x_1357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_inst_1364_ = _args[0];
lean_object* v_inst_1365_ = _args[1];
lean_object* v_inst_1366_ = _args[2];
lean_object* v_inst_1367_ = _args[3];
lean_object* v_oldTraces_1368_ = _args[4];
lean_object* v_ref_1369_ = _args[5];
lean_object* v_toBind_1370_ = _args[6];
lean_object* v___f_1371_ = _args[7];
lean_object* v_inst_1372_ = _args[8];
lean_object* v_fst_1373_ = _args[9];
lean_object* v_cls_1374_ = _args[10];
lean_object* v_collapsed_1375_ = _args[11];
lean_object* v_tag_1376_ = _args[12];
lean_object* v___x_1377_ = _args[13];
lean_object* v_fst_1378_ = _args[14];
lean_object* v_snd_1379_ = _args[15];
lean_object* v_m_1380_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1381_; double v_fst_453__boxed_1382_; double v_snd_454__boxed_1383_; lean_object* v_res_1384_; 
v_collapsed_boxed_1381_ = lean_unbox(v_collapsed_1375_);
v_fst_453__boxed_1382_ = lean_unbox_float(v_fst_1378_);
lean_dec_ref(v_fst_1378_);
v_snd_454__boxed_1383_ = lean_unbox_float(v_snd_1379_);
lean_dec_ref(v_snd_1379_);
v_res_1384_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4(v_inst_1364_, v_inst_1365_, v_inst_1366_, v_inst_1367_, v_oldTraces_1368_, v_ref_1369_, v_toBind_1370_, v___f_1371_, v_inst_1372_, v_fst_1373_, v_cls_1374_, v_collapsed_boxed_1381_, v_tag_1376_, v___x_1377_, v_fst_453__boxed_1382_, v_snd_454__boxed_1383_, v_m_1380_);
lean_dec(v___x_1377_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(lean_object* v_always_1385_, lean_object* v_inst_1386_, lean_object* v_inst_1387_, lean_object* v_inst_1388_, lean_object* v_inst_1389_, lean_object* v_oldTraces_1390_, lean_object* v_toBind_1391_, lean_object* v___f_1392_, lean_object* v_inst_1393_, lean_object* v_fst_1394_, lean_object* v_cls_1395_, uint8_t v_collapsed_1396_, lean_object* v_tag_1397_, lean_object* v___x_1398_, double v_fst_1399_, double v_snd_1400_, lean_object* v_msg_1401_, lean_object* v___f_1402_, lean_object* v_ref_1403_){
_start:
{
lean_object* v_tryCatch_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___f_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v_tryCatch_1404_ = lean_ctor_get(v_always_1385_, 1);
lean_inc(v_tryCatch_1404_);
lean_dec_ref(v_always_1385_);
v___x_1405_ = lean_box(v_collapsed_1396_);
v___x_1406_ = lean_box_float(v_fst_1399_);
v___x_1407_ = lean_box_float(v_snd_1400_);
lean_inc_ref(v_fst_1394_);
lean_inc(v_toBind_1391_);
v___f_1408_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__4___boxed), 17, 16);
lean_closure_set(v___f_1408_, 0, v_inst_1386_);
lean_closure_set(v___f_1408_, 1, v_inst_1387_);
lean_closure_set(v___f_1408_, 2, v_inst_1388_);
lean_closure_set(v___f_1408_, 3, v_inst_1389_);
lean_closure_set(v___f_1408_, 4, v_oldTraces_1390_);
lean_closure_set(v___f_1408_, 5, v_ref_1403_);
lean_closure_set(v___f_1408_, 6, v_toBind_1391_);
lean_closure_set(v___f_1408_, 7, v___f_1392_);
lean_closure_set(v___f_1408_, 8, v_inst_1393_);
lean_closure_set(v___f_1408_, 9, v_fst_1394_);
lean_closure_set(v___f_1408_, 10, v_cls_1395_);
lean_closure_set(v___f_1408_, 11, v___x_1405_);
lean_closure_set(v___f_1408_, 12, v_tag_1397_);
lean_closure_set(v___f_1408_, 13, v___x_1398_);
lean_closure_set(v___f_1408_, 14, v___x_1406_);
lean_closure_set(v___f_1408_, 15, v___x_1407_);
v___x_1409_ = lean_apply_1(v_msg_1401_, v_fst_1394_);
v___x_1410_ = lean_apply_3(v_tryCatch_1404_, lean_box(0), v___x_1409_, v___f_1402_);
v___x_1411_ = lean_apply_4(v_toBind_1391_, lean_box(0), lean_box(0), v___x_1410_, v___f_1408_);
return v___x_1411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_always_1412_ = _args[0];
lean_object* v_inst_1413_ = _args[1];
lean_object* v_inst_1414_ = _args[2];
lean_object* v_inst_1415_ = _args[3];
lean_object* v_inst_1416_ = _args[4];
lean_object* v_oldTraces_1417_ = _args[5];
lean_object* v_toBind_1418_ = _args[6];
lean_object* v___f_1419_ = _args[7];
lean_object* v_inst_1420_ = _args[8];
lean_object* v_fst_1421_ = _args[9];
lean_object* v_cls_1422_ = _args[10];
lean_object* v_collapsed_1423_ = _args[11];
lean_object* v_tag_1424_ = _args[12];
lean_object* v___x_1425_ = _args[13];
lean_object* v_fst_1426_ = _args[14];
lean_object* v_snd_1427_ = _args[15];
lean_object* v_msg_1428_ = _args[16];
lean_object* v___f_1429_ = _args[17];
lean_object* v_ref_1430_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_1431_; double v_fst_496__boxed_1432_; double v_snd_497__boxed_1433_; lean_object* v_res_1434_; 
v_collapsed_boxed_1431_ = lean_unbox(v_collapsed_1423_);
v_fst_496__boxed_1432_ = lean_unbox_float(v_fst_1426_);
lean_dec_ref(v_fst_1426_);
v_snd_497__boxed_1433_ = lean_unbox_float(v_snd_1427_);
lean_dec_ref(v_snd_1427_);
v_res_1434_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3(v_always_1412_, v_inst_1413_, v_inst_1414_, v_inst_1415_, v_inst_1416_, v_oldTraces_1417_, v_toBind_1418_, v___f_1419_, v_inst_1420_, v_fst_1421_, v_cls_1422_, v_collapsed_boxed_1431_, v_tag_1424_, v___x_1425_, v_fst_496__boxed_1432_, v_snd_497__boxed_1433_, v_msg_1428_, v___f_1429_, v_ref_1430_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(lean_object* v_inst_1435_, lean_object* v_inst_1436_, lean_object* v_inst_1437_, lean_object* v_inst_1438_, lean_object* v_always_1439_, lean_object* v_inst_1440_, lean_object* v_cls_1441_, uint8_t v_collapsed_1442_, lean_object* v_tag_1443_, lean_object* v_opts_1444_, uint8_t v_clsEnabled_1445_, lean_object* v_oldTraces_1446_, lean_object* v_msg_1447_, lean_object* v_resStartStop_1448_){
_start:
{
lean_object* v___x_1449_; lean_object* v_toApplicative_1450_; lean_object* v_toBind_1451_; lean_object* v___x_1452_; lean_object* v_snd_1453_; lean_object* v_toPure_1454_; lean_object* v_fst_1455_; lean_object* v_fst_1456_; lean_object* v_snd_1457_; lean_object* v___f_1458_; lean_object* v___f_1459_; lean_object* v___f_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___f_1464_; uint8_t v___y_1469_; double v___y_1474_; uint8_t v___x_1479_; 
v___x_1449_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1450_ = lean_ctor_get(v_inst_1435_, 0);
v_toBind_1451_ = lean_ctor_get(v_inst_1435_, 1);
lean_inc_n(v_toBind_1451_, 2);
lean_inc_ref(v_always_1439_);
v___x_1452_ = l_instMonadExceptOfMonadExceptOf___redArg(v_always_1439_);
v_snd_1453_ = lean_ctor_get(v_resStartStop_1448_, 1);
lean_inc(v_snd_1453_);
v_toPure_1454_ = lean_ctor_get(v_toApplicative_1450_, 1);
v_fst_1455_ = lean_ctor_get(v_resStartStop_1448_, 0);
lean_inc_n(v_fst_1455_, 2);
lean_dec_ref(v_resStartStop_1448_);
v_fst_1456_ = lean_ctor_get(v_snd_1453_, 0);
lean_inc_n(v_fst_1456_, 2);
v_snd_1457_ = lean_ctor_get(v_snd_1453_, 1);
lean_inc_n(v_snd_1457_, 2);
lean_dec(v_snd_1453_);
lean_inc_ref(v_oldTraces_1446_);
v___f_1458_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1458_, 0, v_oldTraces_1446_);
lean_inc(v_toPure_1454_);
v___f_1459_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1459_, 0, v_toPure_1454_);
lean_inc_ref(v_inst_1435_);
v___f_1460_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1460_, 0, v_inst_1435_);
lean_closure_set(v___f_1460_, 1, v___x_1452_);
lean_closure_set(v___f_1460_, 2, v_fst_1455_);
v___x_1461_ = l_Lean_trace_profiler;
v___x_1462_ = l_Lean_Option_get___redArg(v___x_1449_, v_opts_1444_, v___x_1461_);
v___x_1463_ = lean_box(v_collapsed_1442_);
lean_inc(v___x_1462_);
lean_inc_ref(v___f_1460_);
lean_inc_ref(v_inst_1437_);
lean_inc_ref(v_inst_1436_);
v___f_1464_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__3___boxed), 19, 18);
lean_closure_set(v___f_1464_, 0, v_always_1439_);
lean_closure_set(v___f_1464_, 1, v_inst_1435_);
lean_closure_set(v___f_1464_, 2, v_inst_1436_);
lean_closure_set(v___f_1464_, 3, v_inst_1437_);
lean_closure_set(v___f_1464_, 4, v_inst_1438_);
lean_closure_set(v___f_1464_, 5, v_oldTraces_1446_);
lean_closure_set(v___f_1464_, 6, v_toBind_1451_);
lean_closure_set(v___f_1464_, 7, v___f_1460_);
lean_closure_set(v___f_1464_, 8, v_inst_1440_);
lean_closure_set(v___f_1464_, 9, v_fst_1455_);
lean_closure_set(v___f_1464_, 10, v_cls_1441_);
lean_closure_set(v___f_1464_, 11, v___x_1463_);
lean_closure_set(v___f_1464_, 12, v_tag_1443_);
lean_closure_set(v___f_1464_, 13, v___x_1462_);
lean_closure_set(v___f_1464_, 14, v_fst_1456_);
lean_closure_set(v___f_1464_, 15, v_snd_1457_);
lean_closure_set(v___f_1464_, 16, v_msg_1447_);
lean_closure_set(v___f_1464_, 17, v___f_1459_);
v___x_1479_ = lean_unbox(v___x_1462_);
if (v___x_1479_ == 0)
{
uint8_t v___x_1480_; 
lean_dec(v_snd_1457_);
lean_dec(v_fst_1456_);
v___x_1480_ = lean_unbox(v___x_1462_);
lean_dec(v___x_1462_);
v___y_1469_ = v___x_1480_;
goto v___jp_1468_;
}
else
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; uint8_t v___x_1484_; 
lean_dec(v___x_1462_);
v___x_1481_ = l_Lean_KVMap_instValueNat;
v___x_1482_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1483_ = l_Lean_Option_get___redArg(v___x_1449_, v_opts_1444_, v___x_1482_);
v___x_1484_ = lean_unbox(v___x_1483_);
lean_dec(v___x_1483_);
if (v___x_1484_ == 0)
{
lean_object* v___x_1485_; lean_object* v___x_1486_; double v___x_1487_; double v___x_1488_; double v___x_1489_; 
v___x_1485_ = l_Lean_trace_profiler_threshold;
v___x_1486_ = l_Lean_Option_get___redArg(v___x_1481_, v_opts_1444_, v___x_1485_);
v___x_1487_ = lean_float_of_nat(v___x_1486_);
lean_dec(v___x_1486_);
v___x_1488_ = lean_float_once(&l_Lean_trace_profiler_threshold_unitAdjusted___closed__0, &l_Lean_trace_profiler_threshold_unitAdjusted___closed__0_once, _init_l_Lean_trace_profiler_threshold_unitAdjusted___closed__0);
v___x_1489_ = lean_float_div(v___x_1487_, v___x_1488_);
v___y_1474_ = v___x_1489_;
goto v___jp_1473_;
}
else
{
lean_object* v___x_1490_; lean_object* v___x_1491_; double v___x_1492_; 
v___x_1490_ = l_Lean_trace_profiler_threshold;
v___x_1491_ = l_Lean_Option_get___redArg(v___x_1481_, v_opts_1444_, v___x_1490_);
v___x_1492_ = lean_float_of_nat(v___x_1491_);
lean_dec(v___x_1491_);
v___y_1474_ = v___x_1492_;
goto v___jp_1473_;
}
}
v___jp_1465_:
{
lean_object* v_getRef_1466_; lean_object* v___x_1467_; 
v_getRef_1466_ = lean_ctor_get(v_inst_1437_, 0);
lean_inc(v_getRef_1466_);
lean_dec_ref(v_inst_1437_);
v___x_1467_ = lean_apply_4(v_toBind_1451_, lean_box(0), lean_box(0), v_getRef_1466_, v___f_1464_);
return v___x_1467_;
}
v___jp_1468_:
{
if (v_clsEnabled_1445_ == 0)
{
if (v___y_1469_ == 0)
{
lean_object* v_modifyTraceState_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; 
lean_dec_ref(v___f_1464_);
lean_dec_ref(v_inst_1437_);
v_modifyTraceState_1470_ = lean_ctor_get(v_inst_1436_, 0);
lean_inc(v_modifyTraceState_1470_);
lean_dec_ref(v_inst_1436_);
v___x_1471_ = lean_apply_1(v_modifyTraceState_1470_, v___f_1458_);
v___x_1472_ = lean_apply_4(v_toBind_1451_, lean_box(0), lean_box(0), v___x_1471_, v___f_1460_);
return v___x_1472_;
}
else
{
lean_dec_ref(v___f_1460_);
lean_dec_ref(v___f_1458_);
lean_dec_ref(v_inst_1436_);
goto v___jp_1465_;
}
}
else
{
lean_dec_ref(v___f_1460_);
lean_dec_ref(v___f_1458_);
lean_dec_ref(v_inst_1436_);
goto v___jp_1465_;
}
}
v___jp_1473_:
{
double v___x_1475_; double v___x_1476_; double v___x_1477_; uint8_t v___x_1478_; 
v___x_1475_ = lean_unbox_float(v_snd_1457_);
lean_dec(v_snd_1457_);
v___x_1476_ = lean_unbox_float(v_fst_1456_);
lean_dec(v_fst_1456_);
v___x_1477_ = lean_float_sub(v___x_1475_, v___x_1476_);
v___x_1478_ = lean_float_decLt(v___y_1474_, v___x_1477_);
v___y_1469_ = v___x_1478_;
goto v___jp_1468_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___boxed(lean_object* v_inst_1493_, lean_object* v_inst_1494_, lean_object* v_inst_1495_, lean_object* v_inst_1496_, lean_object* v_always_1497_, lean_object* v_inst_1498_, lean_object* v_cls_1499_, lean_object* v_collapsed_1500_, lean_object* v_tag_1501_, lean_object* v_opts_1502_, lean_object* v_clsEnabled_1503_, lean_object* v_oldTraces_1504_, lean_object* v_msg_1505_, lean_object* v_resStartStop_1506_){
_start:
{
uint8_t v_collapsed_boxed_1507_; uint8_t v_clsEnabled_boxed_1508_; lean_object* v_res_1509_; 
v_collapsed_boxed_1507_ = lean_unbox(v_collapsed_1500_);
v_clsEnabled_boxed_1508_ = lean_unbox(v_clsEnabled_1503_);
v_res_1509_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1493_, v_inst_1494_, v_inst_1495_, v_inst_1496_, v_always_1497_, v_inst_1498_, v_cls_1499_, v_collapsed_boxed_1507_, v_tag_1501_, v_opts_1502_, v_clsEnabled_boxed_1508_, v_oldTraces_1504_, v_msg_1505_, v_resStartStop_1506_);
lean_dec_ref(v_opts_1502_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_object* v_00_u03b1_1510_, lean_object* v_m_1511_, lean_object* v_inst_1512_, lean_object* v_inst_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_00_u03b5_1516_, lean_object* v_always_1517_, lean_object* v_inst_1518_, lean_object* v_cls_1519_, uint8_t v_collapsed_1520_, lean_object* v_tag_1521_, lean_object* v_opts_1522_, uint8_t v_clsEnabled_1523_, lean_object* v_oldTraces_1524_, lean_object* v_msg_1525_, lean_object* v_resStartStop_1526_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1512_, v_inst_1513_, v_inst_1514_, v_inst_1515_, v_always_1517_, v_inst_1518_, v_cls_1519_, v_collapsed_1520_, v_tag_1521_, v_opts_1522_, v_clsEnabled_1523_, v_oldTraces_1524_, v_msg_1525_, v_resStartStop_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___boxed(lean_object** _args){
lean_object* v_00_u03b1_1528_ = _args[0];
lean_object* v_m_1529_ = _args[1];
lean_object* v_inst_1530_ = _args[2];
lean_object* v_inst_1531_ = _args[3];
lean_object* v_inst_1532_ = _args[4];
lean_object* v_inst_1533_ = _args[5];
lean_object* v_00_u03b5_1534_ = _args[6];
lean_object* v_always_1535_ = _args[7];
lean_object* v_inst_1536_ = _args[8];
lean_object* v_cls_1537_ = _args[9];
lean_object* v_collapsed_1538_ = _args[10];
lean_object* v_tag_1539_ = _args[11];
lean_object* v_opts_1540_ = _args[12];
lean_object* v_clsEnabled_1541_ = _args[13];
lean_object* v_oldTraces_1542_ = _args[14];
lean_object* v_msg_1543_ = _args[15];
lean_object* v_resStartStop_1544_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1545_; uint8_t v_clsEnabled_boxed_1546_; lean_object* v_res_1547_; 
v_collapsed_boxed_1545_ = lean_unbox(v_collapsed_1538_);
v_clsEnabled_boxed_1546_ = lean_unbox(v_clsEnabled_1541_);
v_res_1547_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(v_00_u03b1_1528_, v_m_1529_, v_inst_1530_, v_inst_1531_, v_inst_1532_, v_inst_1533_, v_00_u03b5_1534_, v_always_1535_, v_inst_1536_, v_cls_1537_, v_collapsed_boxed_1545_, v_tag_1539_, v_opts_1540_, v_clsEnabled_boxed_1546_, v_oldTraces_1542_, v_msg_1543_, v_resStartStop_1544_);
lean_dec_ref(v_opts_1540_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0(lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_inst_1551_, lean_object* v_always_1552_, lean_object* v_inst_1553_, lean_object* v_cls_1554_, uint8_t v_collapsed_1555_, lean_object* v_tag_1556_, lean_object* v_opts_1557_, uint8_t v_clsEnabled_1558_, lean_object* v_oldTraces_1559_, lean_object* v_msg_1560_, lean_object* v_resStartStop_1561_){
_start:
{
lean_object* v___x_1562_; 
v___x_1562_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1548_, v_inst_1549_, v_inst_1550_, v_inst_1551_, v_always_1552_, v_inst_1553_, v_cls_1554_, v_collapsed_1555_, v_tag_1556_, v_opts_1557_, v_clsEnabled_1558_, v_oldTraces_1559_, v_msg_1560_, v_resStartStop_1561_);
return v___x_1562_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__0___boxed(lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v_inst_1565_, lean_object* v_inst_1566_, lean_object* v_always_1567_, lean_object* v_inst_1568_, lean_object* v_cls_1569_, lean_object* v_collapsed_1570_, lean_object* v_tag_1571_, lean_object* v_opts_1572_, lean_object* v_clsEnabled_1573_, lean_object* v_oldTraces_1574_, lean_object* v_msg_1575_, lean_object* v_resStartStop_1576_){
_start:
{
uint8_t v_collapsed_boxed_1577_; uint8_t v_clsEnabled_boxed_1578_; lean_object* v_res_1579_; 
v_collapsed_boxed_1577_ = lean_unbox(v_collapsed_1570_);
v_clsEnabled_boxed_1578_ = lean_unbox(v_clsEnabled_1573_);
v_res_1579_ = l_Lean_withTraceNode___redArg___lam__0(v_inst_1563_, v_inst_1564_, v_inst_1565_, v_inst_1566_, v_always_1567_, v_inst_1568_, v_cls_1569_, v_collapsed_boxed_1577_, v_tag_1571_, v_opts_1572_, v_clsEnabled_boxed_1578_, v_oldTraces_1574_, v_msg_1575_, v_resStartStop_1576_);
lean_dec_ref(v_opts_1572_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__1(lean_object* v_toPure_1580_, lean_object* v_ex_1581_){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1582_, 0, v_ex_1581_);
v___x_1583_ = lean_apply_2(v_toPure_1580_, lean_box(0), v___x_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__2(lean_object* v_toPure_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1586_, 0, v_a_1585_);
v___x_1587_ = lean_apply_2(v_toPure_1584_, lean_box(0), v___x_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3(lean_object* v_start_1588_, lean_object* v_a_1589_, lean_object* v_toPure_1590_, lean_object* v_stop_1591_){
_start:
{
double v___x_1592_; double v___x_1593_; double v___x_1594_; double v___x_1595_; double v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1592_ = lean_float_of_nat(v_start_1588_);
v___x_1593_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0, &l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0);
v___x_1594_ = lean_float_div(v___x_1592_, v___x_1593_);
v___x_1595_ = lean_float_of_nat(v_stop_1591_);
v___x_1596_ = lean_float_div(v___x_1595_, v___x_1593_);
v___x_1597_ = lean_box_float(v___x_1594_);
v___x_1598_ = lean_box_float(v___x_1596_);
v___x_1599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1597_);
lean_ctor_set(v___x_1599_, 1, v___x_1598_);
v___x_1600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1600_, 0, v_a_1589_);
lean_ctor_set(v___x_1600_, 1, v___x_1599_);
v___x_1601_ = lean_apply_2(v_toPure_1590_, lean_box(0), v___x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__3___boxed(lean_object* v_start_1602_, lean_object* v_a_1603_, lean_object* v_toPure_1604_, lean_object* v_stop_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Lean_withTraceNode___redArg___lam__3(v_start_1602_, v_a_1603_, v_toPure_1604_, v_stop_1605_);
lean_dec(v_stop_1605_);
lean_dec(v_start_1602_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__4(lean_object* v_start_1607_, lean_object* v_toPure_1608_, lean_object* v_toBind_1609_, lean_object* v___x_1610_, lean_object* v_a_1611_){
_start:
{
lean_object* v___f_1612_; lean_object* v___x_1613_; 
v___f_1612_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1612_, 0, v_start_1607_);
lean_closure_set(v___f_1612_, 1, v_a_1611_);
lean_closure_set(v___f_1612_, 2, v_toPure_1608_);
v___x_1613_ = lean_apply_4(v_toBind_1609_, lean_box(0), lean_box(0), v___x_1610_, v___f_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__5(lean_object* v_toPure_1614_, lean_object* v_toBind_1615_, lean_object* v___x_1616_, lean_object* v___x_1617_, lean_object* v_start_1618_){
_start:
{
lean_object* v___f_1619_; lean_object* v___x_1620_; 
lean_inc(v_toBind_1615_);
v___f_1619_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1619_, 0, v_start_1618_);
lean_closure_set(v___f_1619_, 1, v_toPure_1614_);
lean_closure_set(v___f_1619_, 2, v_toBind_1615_);
lean_closure_set(v___f_1619_, 3, v___x_1616_);
v___x_1620_ = lean_apply_4(v_toBind_1615_, lean_box(0), lean_box(0), v___x_1617_, v___f_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6(lean_object* v_start_1621_, lean_object* v_a_1622_, lean_object* v_toPure_1623_, lean_object* v_stop_1624_){
_start:
{
double v___x_1625_; double v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1625_ = lean_float_of_nat(v_start_1621_);
v___x_1626_ = lean_float_of_nat(v_stop_1624_);
v___x_1627_ = lean_box_float(v___x_1625_);
v___x_1628_ = lean_box_float(v___x_1626_);
v___x_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1627_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
v___x_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1630_, 0, v_a_1622_);
lean_ctor_set(v___x_1630_, 1, v___x_1629_);
v___x_1631_ = lean_apply_2(v_toPure_1623_, lean_box(0), v___x_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__6___boxed(lean_object* v_start_1632_, lean_object* v_a_1633_, lean_object* v_toPure_1634_, lean_object* v_stop_1635_){
_start:
{
lean_object* v_res_1636_; 
v_res_1636_ = l_Lean_withTraceNode___redArg___lam__6(v_start_1632_, v_a_1633_, v_toPure_1634_, v_stop_1635_);
lean_dec(v_stop_1635_);
lean_dec(v_start_1632_);
return v_res_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__7(lean_object* v_start_1637_, lean_object* v_toPure_1638_, lean_object* v_toBind_1639_, lean_object* v___x_1640_, lean_object* v_a_1641_){
_start:
{
lean_object* v___f_1642_; lean_object* v___x_1643_; 
v___f_1642_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__6___boxed), 4, 3);
lean_closure_set(v___f_1642_, 0, v_start_1637_);
lean_closure_set(v___f_1642_, 1, v_a_1641_);
lean_closure_set(v___f_1642_, 2, v_toPure_1638_);
v___x_1643_ = lean_apply_4(v_toBind_1639_, lean_box(0), lean_box(0), v___x_1640_, v___f_1642_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__8(lean_object* v_toPure_1644_, lean_object* v_toBind_1645_, lean_object* v___x_1646_, lean_object* v___x_1647_, lean_object* v_start_1648_){
_start:
{
lean_object* v___f_1649_; lean_object* v___x_1650_; 
lean_inc(v_toBind_1645_);
v___f_1649_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__7), 5, 4);
lean_closure_set(v___f_1649_, 0, v_start_1648_);
lean_closure_set(v___f_1649_, 1, v_toPure_1644_);
lean_closure_set(v___f_1649_, 2, v_toBind_1645_);
lean_closure_set(v___f_1649_, 3, v___x_1646_);
v___x_1650_ = lean_apply_4(v_toBind_1645_, lean_box(0), lean_box(0), v___x_1647_, v___f_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9(lean_object* v_always_1651_, lean_object* v_inst_1652_, lean_object* v_inst_1653_, lean_object* v_inst_1654_, lean_object* v_inst_1655_, lean_object* v_inst_1656_, lean_object* v_cls_1657_, uint8_t v_collapsed_1658_, lean_object* v_tag_1659_, lean_object* v_opts_1660_, uint8_t v_clsEnabled_1661_, lean_object* v_msg_1662_, lean_object* v_toPure_1663_, lean_object* v_toBind_1664_, lean_object* v_k_1665_, lean_object* v___x_1666_, lean_object* v_inst_1667_, lean_object* v_oldTraces_1668_){
_start:
{
lean_object* v_tryCatch_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___f_1672_; lean_object* v___f_1673_; lean_object* v___f_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v_tryCatch_1669_ = lean_ctor_get(v_always_1651_, 1);
lean_inc(v_tryCatch_1669_);
v___x_1670_ = lean_box(v_collapsed_1658_);
v___x_1671_ = lean_box(v_clsEnabled_1661_);
lean_inc_ref(v_opts_1660_);
v___f_1672_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__0___boxed), 14, 13);
lean_closure_set(v___f_1672_, 0, v_inst_1652_);
lean_closure_set(v___f_1672_, 1, v_inst_1653_);
lean_closure_set(v___f_1672_, 2, v_inst_1654_);
lean_closure_set(v___f_1672_, 3, v_inst_1655_);
lean_closure_set(v___f_1672_, 4, v_always_1651_);
lean_closure_set(v___f_1672_, 5, v_inst_1656_);
lean_closure_set(v___f_1672_, 6, v_cls_1657_);
lean_closure_set(v___f_1672_, 7, v___x_1670_);
lean_closure_set(v___f_1672_, 8, v_tag_1659_);
lean_closure_set(v___f_1672_, 9, v_opts_1660_);
lean_closure_set(v___f_1672_, 10, v___x_1671_);
lean_closure_set(v___f_1672_, 11, v_oldTraces_1668_);
lean_closure_set(v___f_1672_, 12, v_msg_1662_);
lean_inc_n(v_toPure_1663_, 2);
v___f_1673_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1673_, 0, v_toPure_1663_);
v___f_1674_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1674_, 0, v_toPure_1663_);
lean_inc(v_toBind_1664_);
v___x_1675_ = lean_apply_4(v_toBind_1664_, lean_box(0), lean_box(0), v_k_1665_, v___f_1674_);
v___x_1676_ = lean_apply_3(v_tryCatch_1669_, lean_box(0), v___x_1675_, v___f_1673_);
v___x_1677_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1678_ = l_Lean_Option_get___redArg(v___x_1666_, v_opts_1660_, v___x_1677_);
lean_dec_ref(v_opts_1660_);
v___x_1679_ = lean_unbox(v___x_1678_);
lean_dec(v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___f_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1680_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_1681_ = lean_apply_2(v_inst_1667_, lean_box(0), v___x_1680_);
lean_inc(v___x_1681_);
lean_inc_n(v_toBind_1664_, 2);
v___f_1682_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1682_, 0, v_toPure_1663_);
lean_closure_set(v___f_1682_, 1, v_toBind_1664_);
lean_closure_set(v___f_1682_, 2, v___x_1681_);
lean_closure_set(v___f_1682_, 3, v___x_1676_);
v___x_1683_ = lean_apply_4(v_toBind_1664_, lean_box(0), lean_box(0), v___x_1681_, v___f_1682_);
v___x_1684_ = lean_apply_4(v_toBind_1664_, lean_box(0), lean_box(0), v___x_1683_, v___f_1672_);
return v___x_1684_;
}
else
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___f_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1685_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_1686_ = lean_apply_2(v_inst_1667_, lean_box(0), v___x_1685_);
lean_inc(v___x_1686_);
lean_inc_n(v_toBind_1664_, 2);
v___f_1687_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__8), 5, 4);
lean_closure_set(v___f_1687_, 0, v_toPure_1663_);
lean_closure_set(v___f_1687_, 1, v_toBind_1664_);
lean_closure_set(v___f_1687_, 2, v___x_1686_);
lean_closure_set(v___f_1687_, 3, v___x_1676_);
v___x_1688_ = lean_apply_4(v_toBind_1664_, lean_box(0), lean_box(0), v___x_1686_, v___f_1687_);
v___x_1689_ = lean_apply_4(v_toBind_1664_, lean_box(0), lean_box(0), v___x_1688_, v___f_1672_);
return v___x_1689_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__9___boxed(lean_object** _args){
lean_object* v_always_1690_ = _args[0];
lean_object* v_inst_1691_ = _args[1];
lean_object* v_inst_1692_ = _args[2];
lean_object* v_inst_1693_ = _args[3];
lean_object* v_inst_1694_ = _args[4];
lean_object* v_inst_1695_ = _args[5];
lean_object* v_cls_1696_ = _args[6];
lean_object* v_collapsed_1697_ = _args[7];
lean_object* v_tag_1698_ = _args[8];
lean_object* v_opts_1699_ = _args[9];
lean_object* v_clsEnabled_1700_ = _args[10];
lean_object* v_msg_1701_ = _args[11];
lean_object* v_toPure_1702_ = _args[12];
lean_object* v_toBind_1703_ = _args[13];
lean_object* v_k_1704_ = _args[14];
lean_object* v___x_1705_ = _args[15];
lean_object* v_inst_1706_ = _args[16];
lean_object* v_oldTraces_1707_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_1708_; uint8_t v_clsEnabled_boxed_1709_; lean_object* v_res_1710_; 
v_collapsed_boxed_1708_ = lean_unbox(v_collapsed_1697_);
v_clsEnabled_boxed_1709_ = lean_unbox(v_clsEnabled_1700_);
v_res_1710_ = l_Lean_withTraceNode___redArg___lam__9(v_always_1690_, v_inst_1691_, v_inst_1692_, v_inst_1693_, v_inst_1694_, v_inst_1695_, v_cls_1696_, v_collapsed_boxed_1708_, v_tag_1698_, v_opts_1699_, v_clsEnabled_boxed_1709_, v_msg_1701_, v_toPure_1702_, v_toBind_1703_, v_k_1704_, v___x_1705_, v_inst_1706_, v_oldTraces_1707_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10(lean_object* v_always_1711_, lean_object* v_inst_1712_, lean_object* v_inst_1713_, lean_object* v_inst_1714_, lean_object* v_inst_1715_, lean_object* v_inst_1716_, lean_object* v_cls_1717_, uint8_t v_collapsed_1718_, lean_object* v_tag_1719_, lean_object* v_opts_1720_, lean_object* v_msg_1721_, lean_object* v_toPure_1722_, lean_object* v_toBind_1723_, lean_object* v_k_1724_, lean_object* v___x_1725_, lean_object* v_inst_1726_, uint8_t v_clsEnabled_1727_){
_start:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___f_1730_; 
v___x_1728_ = lean_box(v_collapsed_1718_);
v___x_1729_ = lean_box(v_clsEnabled_1727_);
lean_inc_ref(v___x_1725_);
lean_inc(v_k_1724_);
lean_inc(v_toBind_1723_);
lean_inc_ref(v_opts_1720_);
lean_inc_ref(v_inst_1713_);
lean_inc_ref(v_inst_1712_);
v___f_1730_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__9___boxed), 18, 17);
lean_closure_set(v___f_1730_, 0, v_always_1711_);
lean_closure_set(v___f_1730_, 1, v_inst_1712_);
lean_closure_set(v___f_1730_, 2, v_inst_1713_);
lean_closure_set(v___f_1730_, 3, v_inst_1714_);
lean_closure_set(v___f_1730_, 4, v_inst_1715_);
lean_closure_set(v___f_1730_, 5, v_inst_1716_);
lean_closure_set(v___f_1730_, 6, v_cls_1717_);
lean_closure_set(v___f_1730_, 7, v___x_1728_);
lean_closure_set(v___f_1730_, 8, v_tag_1719_);
lean_closure_set(v___f_1730_, 9, v_opts_1720_);
lean_closure_set(v___f_1730_, 10, v___x_1729_);
lean_closure_set(v___f_1730_, 11, v_msg_1721_);
lean_closure_set(v___f_1730_, 12, v_toPure_1722_);
lean_closure_set(v___f_1730_, 13, v_toBind_1723_);
lean_closure_set(v___f_1730_, 14, v_k_1724_);
lean_closure_set(v___f_1730_, 15, v___x_1725_);
lean_closure_set(v___f_1730_, 16, v_inst_1726_);
if (v_clsEnabled_1727_ == 0)
{
lean_object* v___x_1734_; lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1734_ = l_Lean_trace_profiler;
v___x_1735_ = l_Lean_Option_get___redArg(v___x_1725_, v_opts_1720_, v___x_1734_);
lean_dec_ref(v_opts_1720_);
v___x_1736_ = lean_unbox(v___x_1735_);
lean_dec(v___x_1735_);
if (v___x_1736_ == 0)
{
lean_dec_ref(v___f_1730_);
lean_dec(v_toBind_1723_);
lean_dec_ref(v_inst_1713_);
lean_dec_ref(v_inst_1712_);
return v_k_1724_;
}
else
{
lean_dec(v_k_1724_);
goto v___jp_1731_;
}
}
else
{
lean_dec_ref(v___x_1725_);
lean_dec(v_k_1724_);
lean_dec_ref(v_opts_1720_);
goto v___jp_1731_;
}
v___jp_1731_:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_1712_, v_inst_1713_);
v___x_1733_ = lean_apply_4(v_toBind_1723_, lean_box(0), lean_box(0), v___x_1732_, v___f_1730_);
return v___x_1733_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_always_1737_ = _args[0];
lean_object* v_inst_1738_ = _args[1];
lean_object* v_inst_1739_ = _args[2];
lean_object* v_inst_1740_ = _args[3];
lean_object* v_inst_1741_ = _args[4];
lean_object* v_inst_1742_ = _args[5];
lean_object* v_cls_1743_ = _args[6];
lean_object* v_collapsed_1744_ = _args[7];
lean_object* v_tag_1745_ = _args[8];
lean_object* v_opts_1746_ = _args[9];
lean_object* v_msg_1747_ = _args[10];
lean_object* v_toPure_1748_ = _args[11];
lean_object* v_toBind_1749_ = _args[12];
lean_object* v_k_1750_ = _args[13];
lean_object* v___x_1751_ = _args[14];
lean_object* v_inst_1752_ = _args[15];
lean_object* v_clsEnabled_1753_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1754_; uint8_t v_clsEnabled_boxed_1755_; lean_object* v_res_1756_; 
v_collapsed_boxed_1754_ = lean_unbox(v_collapsed_1744_);
v_clsEnabled_boxed_1755_ = lean_unbox(v_clsEnabled_1753_);
v_res_1756_ = l_Lean_withTraceNode___redArg___lam__10(v_always_1737_, v_inst_1738_, v_inst_1739_, v_inst_1740_, v_inst_1741_, v_inst_1742_, v_cls_1743_, v_collapsed_boxed_1754_, v_tag_1745_, v_opts_1746_, v_msg_1747_, v_toPure_1748_, v_toBind_1749_, v_k_1750_, v___x_1751_, v_inst_1752_, v_clsEnabled_boxed_1755_);
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__12(lean_object* v_toPure_1757_, lean_object* v_cls_1758_, lean_object* v_toBind_1759_, lean_object* v_getOptionsUnrestricted_1760_, lean_object* v_____do__lift_1761_){
_start:
{
lean_object* v___f_1762_; lean_object* v___x_1763_; 
v___f_1762_ = lean_alloc_closure((void*)(l_Lean_isTracingEnabledFor___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1762_, 0, v_toPure_1757_);
lean_closure_set(v___f_1762_, 1, v_cls_1758_);
lean_closure_set(v___f_1762_, 2, v_____do__lift_1761_);
v___x_1763_ = lean_apply_4(v_toBind_1759_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1760_, v___f_1762_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11(lean_object* v_k_1764_, lean_object* v_inst_1765_, lean_object* v_toApplicative_1766_, lean_object* v_always_1767_, lean_object* v_inst_1768_, lean_object* v_inst_1769_, lean_object* v_inst_1770_, lean_object* v_inst_1771_, lean_object* v_cls_1772_, uint8_t v_collapsed_1773_, lean_object* v_tag_1774_, lean_object* v_msg_1775_, lean_object* v_toBind_1776_, lean_object* v___x_1777_, lean_object* v_inst_1778_, lean_object* v_getOptionsUnrestricted_1779_, lean_object* v_opts_1780_){
_start:
{
uint8_t v_hasTrace_1781_; 
v_hasTrace_1781_ = lean_ctor_get_uint8(v_opts_1780_, sizeof(void*)*1);
if (v_hasTrace_1781_ == 0)
{
lean_dec_ref(v_opts_1780_);
lean_dec(v_getOptionsUnrestricted_1779_);
lean_dec(v_inst_1778_);
lean_dec_ref(v___x_1777_);
lean_dec(v_toBind_1776_);
lean_dec(v_msg_1775_);
lean_dec_ref(v_tag_1774_);
lean_dec(v_cls_1772_);
lean_dec_ref(v_inst_1771_);
lean_dec(v_inst_1770_);
lean_dec_ref(v_inst_1769_);
lean_dec_ref(v_inst_1768_);
lean_dec_ref(v_always_1767_);
lean_dec_ref(v_toApplicative_1766_);
lean_dec_ref(v_inst_1765_);
return v_k_1764_;
}
else
{
lean_object* v_getInheritedTraceOptions_1782_; lean_object* v_toPure_1783_; lean_object* v___x_1784_; lean_object* v___f_1785_; lean_object* v___f_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v_getInheritedTraceOptions_1782_ = lean_ctor_get(v_inst_1765_, 2);
lean_inc(v_getInheritedTraceOptions_1782_);
v_toPure_1783_ = lean_ctor_get(v_toApplicative_1766_, 1);
lean_inc_n(v_toPure_1783_, 2);
lean_dec_ref(v_toApplicative_1766_);
v___x_1784_ = lean_box(v_collapsed_1773_);
lean_inc_n(v_toBind_1776_, 3);
lean_inc(v_cls_1772_);
v___f_1785_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1785_, 0, v_always_1767_);
lean_closure_set(v___f_1785_, 1, v_inst_1768_);
lean_closure_set(v___f_1785_, 2, v_inst_1765_);
lean_closure_set(v___f_1785_, 3, v_inst_1769_);
lean_closure_set(v___f_1785_, 4, v_inst_1770_);
lean_closure_set(v___f_1785_, 5, v_inst_1771_);
lean_closure_set(v___f_1785_, 6, v_cls_1772_);
lean_closure_set(v___f_1785_, 7, v___x_1784_);
lean_closure_set(v___f_1785_, 8, v_tag_1774_);
lean_closure_set(v___f_1785_, 9, v_opts_1780_);
lean_closure_set(v___f_1785_, 10, v_msg_1775_);
lean_closure_set(v___f_1785_, 11, v_toPure_1783_);
lean_closure_set(v___f_1785_, 12, v_toBind_1776_);
lean_closure_set(v___f_1785_, 13, v_k_1764_);
lean_closure_set(v___f_1785_, 14, v___x_1777_);
lean_closure_set(v___f_1785_, 15, v_inst_1778_);
v___f_1786_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_1786_, 0, v_toPure_1783_);
lean_closure_set(v___f_1786_, 1, v_cls_1772_);
lean_closure_set(v___f_1786_, 2, v_toBind_1776_);
lean_closure_set(v___f_1786_, 3, v_getOptionsUnrestricted_1779_);
v___x_1787_ = lean_apply_4(v_toBind_1776_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_1782_, v___f_1786_);
v___x_1788_ = lean_apply_4(v_toBind_1776_, lean_box(0), lean_box(0), v___x_1787_, v___f_1785_);
return v___x_1788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_k_1789_ = _args[0];
lean_object* v_inst_1790_ = _args[1];
lean_object* v_toApplicative_1791_ = _args[2];
lean_object* v_always_1792_ = _args[3];
lean_object* v_inst_1793_ = _args[4];
lean_object* v_inst_1794_ = _args[5];
lean_object* v_inst_1795_ = _args[6];
lean_object* v_inst_1796_ = _args[7];
lean_object* v_cls_1797_ = _args[8];
lean_object* v_collapsed_1798_ = _args[9];
lean_object* v_tag_1799_ = _args[10];
lean_object* v_msg_1800_ = _args[11];
lean_object* v_toBind_1801_ = _args[12];
lean_object* v___x_1802_ = _args[13];
lean_object* v_inst_1803_ = _args[14];
lean_object* v_getOptionsUnrestricted_1804_ = _args[15];
lean_object* v_opts_1805_ = _args[16];
_start:
{
uint8_t v_collapsed_boxed_1806_; lean_object* v_res_1807_; 
v_collapsed_boxed_1806_ = lean_unbox(v_collapsed_1798_);
v_res_1807_ = l_Lean_withTraceNode___redArg___lam__11(v_k_1789_, v_inst_1790_, v_toApplicative_1791_, v_always_1792_, v_inst_1793_, v_inst_1794_, v_inst_1795_, v_inst_1796_, v_cls_1797_, v_collapsed_boxed_1806_, v_tag_1799_, v_msg_1800_, v_toBind_1801_, v___x_1802_, v_inst_1803_, v_getOptionsUnrestricted_1804_, v_opts_1805_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg(lean_object* v_inst_1808_, lean_object* v_inst_1809_, lean_object* v_inst_1810_, lean_object* v_inst_1811_, lean_object* v_inst_1812_, lean_object* v_always_1813_, lean_object* v_inst_1814_, lean_object* v_inst_1815_, lean_object* v_cls_1816_, lean_object* v_msg_1817_, lean_object* v_k_1818_, uint8_t v_collapsed_1819_, lean_object* v_tag_1820_){
_start:
{
lean_object* v___x_1821_; lean_object* v_toApplicative_1822_; lean_object* v_toBind_1823_; lean_object* v_getOptionsUnrestricted_1824_; lean_object* v___x_1825_; lean_object* v___f_1826_; lean_object* v___x_1827_; 
v___x_1821_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1822_ = lean_ctor_get(v_inst_1808_, 0);
lean_inc_ref(v_toApplicative_1822_);
v_toBind_1823_ = lean_ctor_get(v_inst_1808_, 1);
lean_inc_n(v_toBind_1823_, 2);
v_getOptionsUnrestricted_1824_ = lean_ctor_get(v_inst_1812_, 1);
lean_inc_n(v_getOptionsUnrestricted_1824_, 2);
lean_dec_ref(v_inst_1812_);
v___x_1825_ = lean_box(v_collapsed_1819_);
v___f_1826_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_1826_, 0, v_k_1818_);
lean_closure_set(v___f_1826_, 1, v_inst_1809_);
lean_closure_set(v___f_1826_, 2, v_toApplicative_1822_);
lean_closure_set(v___f_1826_, 3, v_always_1813_);
lean_closure_set(v___f_1826_, 4, v_inst_1808_);
lean_closure_set(v___f_1826_, 5, v_inst_1810_);
lean_closure_set(v___f_1826_, 6, v_inst_1811_);
lean_closure_set(v___f_1826_, 7, v_inst_1815_);
lean_closure_set(v___f_1826_, 8, v_cls_1816_);
lean_closure_set(v___f_1826_, 9, v___x_1825_);
lean_closure_set(v___f_1826_, 10, v_tag_1820_);
lean_closure_set(v___f_1826_, 11, v_msg_1817_);
lean_closure_set(v___f_1826_, 12, v_toBind_1823_);
lean_closure_set(v___f_1826_, 13, v___x_1821_);
lean_closure_set(v___f_1826_, 14, v_inst_1814_);
lean_closure_set(v___f_1826_, 15, v_getOptionsUnrestricted_1824_);
v___x_1827_ = lean_apply_4(v_toBind_1823_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1824_, v___f_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___redArg___boxed(lean_object* v_inst_1828_, lean_object* v_inst_1829_, lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_inst_1832_, lean_object* v_always_1833_, lean_object* v_inst_1834_, lean_object* v_inst_1835_, lean_object* v_cls_1836_, lean_object* v_msg_1837_, lean_object* v_k_1838_, lean_object* v_collapsed_1839_, lean_object* v_tag_1840_){
_start:
{
uint8_t v_collapsed_boxed_1841_; lean_object* v_res_1842_; 
v_collapsed_boxed_1841_ = lean_unbox(v_collapsed_1839_);
v_res_1842_ = l_Lean_withTraceNode___redArg(v_inst_1828_, v_inst_1829_, v_inst_1830_, v_inst_1831_, v_inst_1832_, v_always_1833_, v_inst_1834_, v_inst_1835_, v_cls_1836_, v_msg_1837_, v_k_1838_, v_collapsed_boxed_1841_, v_tag_1840_);
return v_res_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode(lean_object* v_00_u03b1_1843_, lean_object* v_m_1844_, lean_object* v_inst_1845_, lean_object* v_inst_1846_, lean_object* v_inst_1847_, lean_object* v_inst_1848_, lean_object* v_inst_1849_, lean_object* v_00_u03b5_1850_, lean_object* v_always_1851_, lean_object* v_inst_1852_, lean_object* v_inst_1853_, lean_object* v_cls_1854_, lean_object* v_msg_1855_, lean_object* v_k_1856_, uint8_t v_collapsed_1857_, lean_object* v_tag_1858_){
_start:
{
lean_object* v___x_1859_; lean_object* v_toApplicative_1860_; lean_object* v_toBind_1861_; lean_object* v_getOptionsUnrestricted_1862_; lean_object* v___x_1863_; lean_object* v___f_1864_; lean_object* v___x_1865_; 
v___x_1859_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1860_ = lean_ctor_get(v_inst_1845_, 0);
lean_inc_ref(v_toApplicative_1860_);
v_toBind_1861_ = lean_ctor_get(v_inst_1845_, 1);
lean_inc_n(v_toBind_1861_, 2);
v_getOptionsUnrestricted_1862_ = lean_ctor_get(v_inst_1849_, 1);
lean_inc_n(v_getOptionsUnrestricted_1862_, 2);
lean_dec_ref(v_inst_1849_);
v___x_1863_ = lean_box(v_collapsed_1857_);
v___f_1864_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_1864_, 0, v_k_1856_);
lean_closure_set(v___f_1864_, 1, v_inst_1846_);
lean_closure_set(v___f_1864_, 2, v_toApplicative_1860_);
lean_closure_set(v___f_1864_, 3, v_always_1851_);
lean_closure_set(v___f_1864_, 4, v_inst_1845_);
lean_closure_set(v___f_1864_, 5, v_inst_1847_);
lean_closure_set(v___f_1864_, 6, v_inst_1848_);
lean_closure_set(v___f_1864_, 7, v_inst_1853_);
lean_closure_set(v___f_1864_, 8, v_cls_1854_);
lean_closure_set(v___f_1864_, 9, v___x_1863_);
lean_closure_set(v___f_1864_, 10, v_tag_1858_);
lean_closure_set(v___f_1864_, 11, v_msg_1855_);
lean_closure_set(v___f_1864_, 12, v_toBind_1861_);
lean_closure_set(v___f_1864_, 13, v___x_1859_);
lean_closure_set(v___f_1864_, 14, v_inst_1852_);
lean_closure_set(v___f_1864_, 15, v_getOptionsUnrestricted_1862_);
v___x_1865_ = lean_apply_4(v_toBind_1861_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_1862_, v___f_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode___boxed(lean_object* v_00_u03b1_1866_, lean_object* v_m_1867_, lean_object* v_inst_1868_, lean_object* v_inst_1869_, lean_object* v_inst_1870_, lean_object* v_inst_1871_, lean_object* v_inst_1872_, lean_object* v_00_u03b5_1873_, lean_object* v_always_1874_, lean_object* v_inst_1875_, lean_object* v_inst_1876_, lean_object* v_cls_1877_, lean_object* v_msg_1878_, lean_object* v_k_1879_, lean_object* v_collapsed_1880_, lean_object* v_tag_1881_){
_start:
{
uint8_t v_collapsed_boxed_1882_; lean_object* v_res_1883_; 
v_collapsed_boxed_1882_ = lean_unbox(v_collapsed_1880_);
v_res_1883_ = l_Lean_withTraceNode(v_00_u03b1_1866_, v_m_1867_, v_inst_1868_, v_inst_1869_, v_inst_1870_, v_inst_1871_, v_inst_1872_, v_00_u03b5_1873_, v_always_1874_, v_inst_1875_, v_inst_1876_, v_cls_1877_, v_msg_1878_, v_k_1879_, v_collapsed_boxed_1882_, v_tag_1881_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0(lean_object* v_self_1884_){
_start:
{
lean_object* v_fst_1885_; 
v_fst_1885_ = lean_ctor_get(v_self_1884_, 0);
lean_inc(v_fst_1885_);
return v_fst_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__0___boxed(lean_object* v_self_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l_Lean_withTraceNode_x27___redArg___lam__0(v_self_1886_);
lean_dec_ref(v_self_1886_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__1(lean_object* v_toPure_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1890_, 0, v_a_1889_);
v___x_1891_ = lean_apply_2(v_toPure_1888_, lean_box(0), v___x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__2(lean_object* v_toPure_1892_, lean_object* v_ex_1893_){
_start:
{
lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1894_, 0, v_ex_1893_);
v___x_1895_ = lean_apply_2(v_toPure_1892_, lean_box(0), v___x_1894_);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__3(lean_object* v_toPure_1896_, lean_object* v_x_1897_){
_start:
{
if (lean_obj_tag(v_x_1897_) == 0)
{
lean_object* v_a_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v_a_1898_ = lean_ctor_get(v_x_1897_, 0);
lean_inc(v_a_1898_);
lean_dec_ref_known(v_x_1897_, 1);
v___x_1899_ = l_Lean_Exception_toMessageData(v_a_1898_);
lean_dec(v_a_1898_);
v___x_1900_ = lean_apply_2(v_toPure_1896_, lean_box(0), v___x_1899_);
return v___x_1900_;
}
else
{
lean_object* v_a_1901_; lean_object* v_snd_1902_; lean_object* v___x_1903_; 
v_a_1901_ = lean_ctor_get(v_x_1897_, 0);
lean_inc(v_a_1901_);
lean_dec_ref_known(v_x_1897_, 1);
v_snd_1902_ = lean_ctor_get(v_a_1901_, 1);
lean_inc(v_snd_1902_);
lean_dec(v_a_1901_);
v___x_1903_ = lean_apply_2(v_toPure_1896_, lean_box(0), v_snd_1902_);
return v___x_1903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6(lean_object* v_inst_1904_, lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_inst_1907_, lean_object* v_inst_1908_, lean_object* v___f_1909_, lean_object* v_cls_1910_, uint8_t v_collapsed_1911_, lean_object* v_tag_1912_, lean_object* v_opts_1913_, uint8_t v_clsEnabled_1914_, lean_object* v_oldTraces_1915_, lean_object* v_msg_1916_, lean_object* v_resStartStop_1917_){
_start:
{
lean_object* v___x_1918_; 
v___x_1918_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg(v_inst_1904_, v_inst_1905_, v_inst_1906_, v_inst_1907_, v_inst_1908_, v___f_1909_, v_cls_1910_, v_collapsed_1911_, v_tag_1912_, v_opts_1913_, v_clsEnabled_1914_, v_oldTraces_1915_, v_msg_1916_, v_resStartStop_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__6___boxed(lean_object* v_inst_1919_, lean_object* v_inst_1920_, lean_object* v_inst_1921_, lean_object* v_inst_1922_, lean_object* v_inst_1923_, lean_object* v___f_1924_, lean_object* v_cls_1925_, lean_object* v_collapsed_1926_, lean_object* v_tag_1927_, lean_object* v_opts_1928_, lean_object* v_clsEnabled_1929_, lean_object* v_oldTraces_1930_, lean_object* v_msg_1931_, lean_object* v_resStartStop_1932_){
_start:
{
uint8_t v_collapsed_boxed_1933_; uint8_t v_clsEnabled_boxed_1934_; lean_object* v_res_1935_; 
v_collapsed_boxed_1933_ = lean_unbox(v_collapsed_1926_);
v_clsEnabled_boxed_1934_ = lean_unbox(v_clsEnabled_1929_);
v_res_1935_ = l_Lean_withTraceNode_x27___redArg___lam__6(v_inst_1919_, v_inst_1920_, v_inst_1921_, v_inst_1922_, v_inst_1923_, v___f_1924_, v_cls_1925_, v_collapsed_boxed_1933_, v_tag_1927_, v_opts_1928_, v_clsEnabled_boxed_1934_, v_oldTraces_1930_, v_msg_1931_, v_resStartStop_1932_);
lean_dec_ref(v_opts_1928_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4(lean_object* v_start_1936_, lean_object* v_a_1937_, lean_object* v_toPure_1938_, lean_object* v_stop_1939_){
_start:
{
double v___x_1940_; double v___x_1941_; double v___x_1942_; double v___x_1943_; double v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1940_ = lean_float_of_nat(v_start_1936_);
v___x_1941_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0, &l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___lam__0___closed__0);
v___x_1942_ = lean_float_div(v___x_1940_, v___x_1941_);
v___x_1943_ = lean_float_of_nat(v_stop_1939_);
v___x_1944_ = lean_float_div(v___x_1943_, v___x_1941_);
v___x_1945_ = lean_box_float(v___x_1942_);
v___x_1946_ = lean_box_float(v___x_1944_);
v___x_1947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1947_, 0, v___x_1945_);
lean_ctor_set(v___x_1947_, 1, v___x_1946_);
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v_a_1937_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
v___x_1949_ = lean_apply_2(v_toPure_1938_, lean_box(0), v___x_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__4___boxed(lean_object* v_start_1950_, lean_object* v_a_1951_, lean_object* v_toPure_1952_, lean_object* v_stop_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Lean_withTraceNode_x27___redArg___lam__4(v_start_1950_, v_a_1951_, v_toPure_1952_, v_stop_1953_);
lean_dec(v_stop_1953_);
lean_dec(v_start_1950_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__5(lean_object* v_start_1955_, lean_object* v_toPure_1956_, lean_object* v_toBind_1957_, lean_object* v___x_1958_, lean_object* v_a_1959_){
_start:
{
lean_object* v___f_1960_; lean_object* v___x_1961_; 
v___f_1960_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_1960_, 0, v_start_1955_);
lean_closure_set(v___f_1960_, 1, v_a_1959_);
lean_closure_set(v___f_1960_, 2, v_toPure_1956_);
v___x_1961_ = lean_apply_4(v_toBind_1957_, lean_box(0), lean_box(0), v___x_1958_, v___f_1960_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__7(lean_object* v_toPure_1962_, lean_object* v_toBind_1963_, lean_object* v___x_1964_, lean_object* v___x_1965_, lean_object* v_start_1966_){
_start:
{
lean_object* v___f_1967_; lean_object* v___x_1968_; 
lean_inc(v_toBind_1963_);
v___f_1967_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1967_, 0, v_start_1966_);
lean_closure_set(v___f_1967_, 1, v_toPure_1962_);
lean_closure_set(v___f_1967_, 2, v_toBind_1963_);
lean_closure_set(v___f_1967_, 3, v___x_1964_);
v___x_1968_ = lean_apply_4(v_toBind_1963_, lean_box(0), lean_box(0), v___x_1965_, v___f_1967_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8(lean_object* v_start_1969_, lean_object* v_a_1970_, lean_object* v_toPure_1971_, lean_object* v_stop_1972_){
_start:
{
double v___x_1973_; double v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; 
v___x_1973_ = lean_float_of_nat(v_start_1969_);
v___x_1974_ = lean_float_of_nat(v_stop_1972_);
v___x_1975_ = lean_box_float(v___x_1973_);
v___x_1976_ = lean_box_float(v___x_1974_);
v___x_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1975_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
v___x_1978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1978_, 0, v_a_1970_);
lean_ctor_set(v___x_1978_, 1, v___x_1977_);
v___x_1979_ = lean_apply_2(v_toPure_1971_, lean_box(0), v___x_1978_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__8___boxed(lean_object* v_start_1980_, lean_object* v_a_1981_, lean_object* v_toPure_1982_, lean_object* v_stop_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l_Lean_withTraceNode_x27___redArg___lam__8(v_start_1980_, v_a_1981_, v_toPure_1982_, v_stop_1983_);
lean_dec(v_stop_1983_);
lean_dec(v_start_1980_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__9(lean_object* v_start_1985_, lean_object* v_toPure_1986_, lean_object* v_toBind_1987_, lean_object* v___x_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v___f_1990_; lean_object* v___x_1991_; 
v___f_1990_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__8___boxed), 4, 3);
lean_closure_set(v___f_1990_, 0, v_start_1985_);
lean_closure_set(v___f_1990_, 1, v_a_1989_);
lean_closure_set(v___f_1990_, 2, v_toPure_1986_);
v___x_1991_ = lean_apply_4(v_toBind_1987_, lean_box(0), lean_box(0), v___x_1988_, v___f_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__10(lean_object* v_toPure_1992_, lean_object* v_toBind_1993_, lean_object* v___x_1994_, lean_object* v___x_1995_, lean_object* v_start_1996_){
_start:
{
lean_object* v___f_1997_; lean_object* v___x_1998_; 
lean_inc(v_toBind_1993_);
v___f_1997_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__9), 5, 4);
lean_closure_set(v___f_1997_, 0, v_start_1996_);
lean_closure_set(v___f_1997_, 1, v_toPure_1992_);
lean_closure_set(v___f_1997_, 2, v_toBind_1993_);
lean_closure_set(v___f_1997_, 3, v___x_1994_);
v___x_1998_ = lean_apply_4(v_toBind_1993_, lean_box(0), lean_box(0), v___x_1995_, v___f_1997_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11(lean_object* v_inst_1999_, lean_object* v_inst_2000_, lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_inst_2003_, lean_object* v___f_2004_, lean_object* v_cls_2005_, uint8_t v_collapsed_2006_, lean_object* v_tag_2007_, lean_object* v_opts_2008_, uint8_t v_clsEnabled_2009_, lean_object* v_msg_2010_, lean_object* v_toBind_2011_, lean_object* v_k_2012_, lean_object* v___f_2013_, lean_object* v___f_2014_, lean_object* v___x_2015_, lean_object* v_inst_2016_, lean_object* v_toPure_2017_, lean_object* v_oldTraces_2018_){
_start:
{
lean_object* v_tryCatch_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___f_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; uint8_t v___x_2027_; 
v_tryCatch_2019_ = lean_ctor_get(v_inst_1999_, 1);
lean_inc(v_tryCatch_2019_);
v___x_2020_ = lean_box(v_collapsed_2006_);
v___x_2021_ = lean_box(v_clsEnabled_2009_);
lean_inc_ref(v_opts_2008_);
v___f_2022_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__6___boxed), 14, 13);
lean_closure_set(v___f_2022_, 0, v_inst_2000_);
lean_closure_set(v___f_2022_, 1, v_inst_2001_);
lean_closure_set(v___f_2022_, 2, v_inst_2002_);
lean_closure_set(v___f_2022_, 3, v_inst_2003_);
lean_closure_set(v___f_2022_, 4, v_inst_1999_);
lean_closure_set(v___f_2022_, 5, v___f_2004_);
lean_closure_set(v___f_2022_, 6, v_cls_2005_);
lean_closure_set(v___f_2022_, 7, v___x_2020_);
lean_closure_set(v___f_2022_, 8, v_tag_2007_);
lean_closure_set(v___f_2022_, 9, v_opts_2008_);
lean_closure_set(v___f_2022_, 10, v___x_2021_);
lean_closure_set(v___f_2022_, 11, v_oldTraces_2018_);
lean_closure_set(v___f_2022_, 12, v_msg_2010_);
lean_inc(v_toBind_2011_);
v___x_2023_ = lean_apply_4(v_toBind_2011_, lean_box(0), lean_box(0), v_k_2012_, v___f_2013_);
v___x_2024_ = lean_apply_3(v_tryCatch_2019_, lean_box(0), v___x_2023_, v___f_2014_);
v___x_2025_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2026_ = l_Lean_Option_get___redArg(v___x_2015_, v_opts_2008_, v___x_2025_);
lean_dec_ref(v_opts_2008_);
v___x_2027_ = lean_unbox(v___x_2026_);
lean_dec(v___x_2026_);
if (v___x_2027_ == 0)
{
lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___f_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2028_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_2029_ = lean_apply_2(v_inst_2016_, lean_box(0), v___x_2028_);
lean_inc(v___x_2029_);
lean_inc_n(v_toBind_2011_, 2);
v___f_2030_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__7), 5, 4);
lean_closure_set(v___f_2030_, 0, v_toPure_2017_);
lean_closure_set(v___f_2030_, 1, v_toBind_2011_);
lean_closure_set(v___f_2030_, 2, v___x_2029_);
lean_closure_set(v___f_2030_, 3, v___x_2024_);
v___x_2031_ = lean_apply_4(v_toBind_2011_, lean_box(0), lean_box(0), v___x_2029_, v___f_2030_);
v___x_2032_ = lean_apply_4(v_toBind_2011_, lean_box(0), lean_box(0), v___x_2031_, v___f_2022_);
return v___x_2032_;
}
else
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___f_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2033_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_2034_ = lean_apply_2(v_inst_2016_, lean_box(0), v___x_2033_);
lean_inc(v___x_2034_);
lean_inc_n(v_toBind_2011_, 2);
v___f_2035_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__10), 5, 4);
lean_closure_set(v___f_2035_, 0, v_toPure_2017_);
lean_closure_set(v___f_2035_, 1, v_toBind_2011_);
lean_closure_set(v___f_2035_, 2, v___x_2034_);
lean_closure_set(v___f_2035_, 3, v___x_2024_);
v___x_2036_ = lean_apply_4(v_toBind_2011_, lean_box(0), lean_box(0), v___x_2034_, v___f_2035_);
v___x_2037_ = lean_apply_4(v_toBind_2011_, lean_box(0), lean_box(0), v___x_2036_, v___f_2022_);
return v___x_2037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_2038_ = _args[0];
lean_object* v_inst_2039_ = _args[1];
lean_object* v_inst_2040_ = _args[2];
lean_object* v_inst_2041_ = _args[3];
lean_object* v_inst_2042_ = _args[4];
lean_object* v___f_2043_ = _args[5];
lean_object* v_cls_2044_ = _args[6];
lean_object* v_collapsed_2045_ = _args[7];
lean_object* v_tag_2046_ = _args[8];
lean_object* v_opts_2047_ = _args[9];
lean_object* v_clsEnabled_2048_ = _args[10];
lean_object* v_msg_2049_ = _args[11];
lean_object* v_toBind_2050_ = _args[12];
lean_object* v_k_2051_ = _args[13];
lean_object* v___f_2052_ = _args[14];
lean_object* v___f_2053_ = _args[15];
lean_object* v___x_2054_ = _args[16];
lean_object* v_inst_2055_ = _args[17];
lean_object* v_toPure_2056_ = _args[18];
lean_object* v_oldTraces_2057_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2058_; uint8_t v_clsEnabled_boxed_2059_; lean_object* v_res_2060_; 
v_collapsed_boxed_2058_ = lean_unbox(v_collapsed_2045_);
v_clsEnabled_boxed_2059_ = lean_unbox(v_clsEnabled_2048_);
v_res_2060_ = l_Lean_withTraceNode_x27___redArg___lam__11(v_inst_2038_, v_inst_2039_, v_inst_2040_, v_inst_2041_, v_inst_2042_, v___f_2043_, v_cls_2044_, v_collapsed_boxed_2058_, v_tag_2046_, v_opts_2047_, v_clsEnabled_boxed_2059_, v_msg_2049_, v_toBind_2050_, v_k_2051_, v___f_2052_, v___f_2053_, v___x_2054_, v_inst_2055_, v_toPure_2056_, v_oldTraces_2057_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12(lean_object* v_inst_2061_, lean_object* v_inst_2062_, lean_object* v_inst_2063_, lean_object* v_inst_2064_, lean_object* v_inst_2065_, lean_object* v___f_2066_, lean_object* v_cls_2067_, uint8_t v_collapsed_2068_, lean_object* v_tag_2069_, lean_object* v_opts_2070_, lean_object* v_msg_2071_, lean_object* v_toBind_2072_, lean_object* v_k_2073_, lean_object* v___f_2074_, lean_object* v___f_2075_, lean_object* v___x_2076_, lean_object* v_inst_2077_, lean_object* v_toPure_2078_, uint8_t v_clsEnabled_2079_){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___f_2082_; 
v___x_2080_ = lean_box(v_collapsed_2068_);
v___x_2081_ = lean_box(v_clsEnabled_2079_);
lean_inc_ref(v___x_2076_);
lean_inc(v_k_2073_);
lean_inc(v_toBind_2072_);
lean_inc_ref(v_opts_2070_);
lean_inc_ref(v_inst_2063_);
lean_inc_ref(v_inst_2062_);
v___f_2082_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__11___boxed), 20, 19);
lean_closure_set(v___f_2082_, 0, v_inst_2061_);
lean_closure_set(v___f_2082_, 1, v_inst_2062_);
lean_closure_set(v___f_2082_, 2, v_inst_2063_);
lean_closure_set(v___f_2082_, 3, v_inst_2064_);
lean_closure_set(v___f_2082_, 4, v_inst_2065_);
lean_closure_set(v___f_2082_, 5, v___f_2066_);
lean_closure_set(v___f_2082_, 6, v_cls_2067_);
lean_closure_set(v___f_2082_, 7, v___x_2080_);
lean_closure_set(v___f_2082_, 8, v_tag_2069_);
lean_closure_set(v___f_2082_, 9, v_opts_2070_);
lean_closure_set(v___f_2082_, 10, v___x_2081_);
lean_closure_set(v___f_2082_, 11, v_msg_2071_);
lean_closure_set(v___f_2082_, 12, v_toBind_2072_);
lean_closure_set(v___f_2082_, 13, v_k_2073_);
lean_closure_set(v___f_2082_, 14, v___f_2074_);
lean_closure_set(v___f_2082_, 15, v___f_2075_);
lean_closure_set(v___f_2082_, 16, v___x_2076_);
lean_closure_set(v___f_2082_, 17, v_inst_2077_);
lean_closure_set(v___f_2082_, 18, v_toPure_2078_);
if (v_clsEnabled_2079_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
v___x_2086_ = l_Lean_trace_profiler;
v___x_2087_ = l_Lean_Option_get___redArg(v___x_2076_, v_opts_2070_, v___x_2086_);
lean_dec_ref(v_opts_2070_);
v___x_2088_ = lean_unbox(v___x_2087_);
lean_dec(v___x_2087_);
if (v___x_2088_ == 0)
{
lean_dec_ref(v___f_2082_);
lean_dec(v_toBind_2072_);
lean_dec_ref(v_inst_2063_);
lean_dec_ref(v_inst_2062_);
return v_k_2073_;
}
else
{
lean_dec(v_k_2073_);
goto v___jp_2083_;
}
}
else
{
lean_dec_ref(v___x_2076_);
lean_dec(v_k_2073_);
lean_dec_ref(v_opts_2070_);
goto v___jp_2083_;
}
v___jp_2083_:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2084_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_2062_, v_inst_2063_);
v___x_2085_ = lean_apply_4(v_toBind_2072_, lean_box(0), lean_box(0), v___x_2084_, v___f_2082_);
return v___x_2085_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_inst_2089_ = _args[0];
lean_object* v_inst_2090_ = _args[1];
lean_object* v_inst_2091_ = _args[2];
lean_object* v_inst_2092_ = _args[3];
lean_object* v_inst_2093_ = _args[4];
lean_object* v___f_2094_ = _args[5];
lean_object* v_cls_2095_ = _args[6];
lean_object* v_collapsed_2096_ = _args[7];
lean_object* v_tag_2097_ = _args[8];
lean_object* v_opts_2098_ = _args[9];
lean_object* v_msg_2099_ = _args[10];
lean_object* v_toBind_2100_ = _args[11];
lean_object* v_k_2101_ = _args[12];
lean_object* v___f_2102_ = _args[13];
lean_object* v___f_2103_ = _args[14];
lean_object* v___x_2104_ = _args[15];
lean_object* v_inst_2105_ = _args[16];
lean_object* v_toPure_2106_ = _args[17];
lean_object* v_clsEnabled_2107_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_2108_; uint8_t v_clsEnabled_boxed_2109_; lean_object* v_res_2110_; 
v_collapsed_boxed_2108_ = lean_unbox(v_collapsed_2096_);
v_clsEnabled_boxed_2109_ = lean_unbox(v_clsEnabled_2107_);
v_res_2110_ = l_Lean_withTraceNode_x27___redArg___lam__12(v_inst_2089_, v_inst_2090_, v_inst_2091_, v_inst_2092_, v_inst_2093_, v___f_2094_, v_cls_2095_, v_collapsed_boxed_2108_, v_tag_2097_, v_opts_2098_, v_msg_2099_, v_toBind_2100_, v_k_2101_, v___f_2102_, v___f_2103_, v___x_2104_, v_inst_2105_, v_toPure_2106_, v_clsEnabled_boxed_2109_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13(lean_object* v_k_2111_, lean_object* v_inst_2112_, lean_object* v_inst_2113_, lean_object* v_inst_2114_, lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v___f_2117_, lean_object* v_cls_2118_, uint8_t v_collapsed_2119_, lean_object* v_tag_2120_, lean_object* v_msg_2121_, lean_object* v_toBind_2122_, lean_object* v___f_2123_, lean_object* v___f_2124_, lean_object* v___x_2125_, lean_object* v_inst_2126_, lean_object* v_toPure_2127_, lean_object* v___f_2128_, lean_object* v_opts_2129_){
_start:
{
uint8_t v_hasTrace_2130_; 
v_hasTrace_2130_ = lean_ctor_get_uint8(v_opts_2129_, sizeof(void*)*1);
if (v_hasTrace_2130_ == 0)
{
lean_dec_ref(v_opts_2129_);
lean_dec(v___f_2128_);
lean_dec(v_toPure_2127_);
lean_dec(v_inst_2126_);
lean_dec_ref(v___x_2125_);
lean_dec(v___f_2124_);
lean_dec(v___f_2123_);
lean_dec(v_toBind_2122_);
lean_dec(v_msg_2121_);
lean_dec_ref(v_tag_2120_);
lean_dec(v_cls_2118_);
lean_dec_ref(v___f_2117_);
lean_dec(v_inst_2116_);
lean_dec_ref(v_inst_2115_);
lean_dec_ref(v_inst_2114_);
lean_dec_ref(v_inst_2113_);
lean_dec_ref(v_inst_2112_);
return v_k_2111_;
}
else
{
lean_object* v_getInheritedTraceOptions_2131_; lean_object* v___x_2132_; lean_object* v___f_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v_getInheritedTraceOptions_2131_ = lean_ctor_get(v_inst_2112_, 2);
lean_inc(v_getInheritedTraceOptions_2131_);
v___x_2132_ = lean_box(v_collapsed_2119_);
lean_inc_n(v_toBind_2122_, 2);
v___f_2133_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__12___boxed), 19, 18);
lean_closure_set(v___f_2133_, 0, v_inst_2113_);
lean_closure_set(v___f_2133_, 1, v_inst_2114_);
lean_closure_set(v___f_2133_, 2, v_inst_2112_);
lean_closure_set(v___f_2133_, 3, v_inst_2115_);
lean_closure_set(v___f_2133_, 4, v_inst_2116_);
lean_closure_set(v___f_2133_, 5, v___f_2117_);
lean_closure_set(v___f_2133_, 6, v_cls_2118_);
lean_closure_set(v___f_2133_, 7, v___x_2132_);
lean_closure_set(v___f_2133_, 8, v_tag_2120_);
lean_closure_set(v___f_2133_, 9, v_opts_2129_);
lean_closure_set(v___f_2133_, 10, v_msg_2121_);
lean_closure_set(v___f_2133_, 11, v_toBind_2122_);
lean_closure_set(v___f_2133_, 12, v_k_2111_);
lean_closure_set(v___f_2133_, 13, v___f_2123_);
lean_closure_set(v___f_2133_, 14, v___f_2124_);
lean_closure_set(v___f_2133_, 15, v___x_2125_);
lean_closure_set(v___f_2133_, 16, v_inst_2126_);
lean_closure_set(v___f_2133_, 17, v_toPure_2127_);
v___x_2134_ = lean_apply_4(v_toBind_2122_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_2131_, v___f_2128_);
v___x_2135_ = lean_apply_4(v_toBind_2122_, lean_box(0), lean_box(0), v___x_2134_, v___f_2133_);
return v___x_2135_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___lam__13___boxed(lean_object** _args){
lean_object* v_k_2136_ = _args[0];
lean_object* v_inst_2137_ = _args[1];
lean_object* v_inst_2138_ = _args[2];
lean_object* v_inst_2139_ = _args[3];
lean_object* v_inst_2140_ = _args[4];
lean_object* v_inst_2141_ = _args[5];
lean_object* v___f_2142_ = _args[6];
lean_object* v_cls_2143_ = _args[7];
lean_object* v_collapsed_2144_ = _args[8];
lean_object* v_tag_2145_ = _args[9];
lean_object* v_msg_2146_ = _args[10];
lean_object* v_toBind_2147_ = _args[11];
lean_object* v___f_2148_ = _args[12];
lean_object* v___f_2149_ = _args[13];
lean_object* v___x_2150_ = _args[14];
lean_object* v_inst_2151_ = _args[15];
lean_object* v_toPure_2152_ = _args[16];
lean_object* v___f_2153_ = _args[17];
lean_object* v_opts_2154_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_2155_; lean_object* v_res_2156_; 
v_collapsed_boxed_2155_ = lean_unbox(v_collapsed_2144_);
v_res_2156_ = l_Lean_withTraceNode_x27___redArg___lam__13(v_k_2136_, v_inst_2137_, v_inst_2138_, v_inst_2139_, v_inst_2140_, v_inst_2141_, v___f_2142_, v_cls_2143_, v_collapsed_boxed_2155_, v_tag_2145_, v_msg_2146_, v_toBind_2147_, v___f_2148_, v___f_2149_, v___x_2150_, v_inst_2151_, v_toPure_2152_, v___f_2153_, v_opts_2154_);
return v_res_2156_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg(lean_object* v_inst_2158_, lean_object* v_inst_2159_, lean_object* v_inst_2160_, lean_object* v_inst_2161_, lean_object* v_inst_2162_, lean_object* v_inst_2163_, lean_object* v_inst_2164_, lean_object* v_cls_2165_, lean_object* v_k_2166_, uint8_t v_collapsed_2167_, lean_object* v_tag_2168_){
_start:
{
lean_object* v_toApplicative_2169_; lean_object* v_toFunctor_2170_; lean_object* v_toBind_2171_; lean_object* v_toPure_2172_; lean_object* v_map_2173_; lean_object* v___x_2174_; lean_object* v_getOptionsUnrestricted_2175_; lean_object* v___f_2176_; lean_object* v___f_2177_; lean_object* v___f_2178_; lean_object* v_msg_2179_; lean_object* v___f_2180_; lean_object* v___f_2181_; lean_object* v___x_2182_; lean_object* v___f_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v_toApplicative_2169_ = lean_ctor_get(v_inst_2158_, 0);
v_toFunctor_2170_ = lean_ctor_get(v_toApplicative_2169_, 0);
v_toBind_2171_ = lean_ctor_get(v_inst_2158_, 1);
lean_inc_n(v_toBind_2171_, 3);
v_toPure_2172_ = lean_ctor_get(v_toApplicative_2169_, 1);
lean_inc_n(v_toPure_2172_, 5);
v_map_2173_ = lean_ctor_get(v_toFunctor_2170_, 0);
lean_inc(v_map_2173_);
v___x_2174_ = l_Lean_KVMap_instValueBool;
v_getOptionsUnrestricted_2175_ = lean_ctor_get(v_inst_2162_, 1);
lean_inc_n(v_getOptionsUnrestricted_2175_, 2);
lean_dec_ref(v_inst_2162_);
v___f_2176_ = ((lean_object*)(l_Lean_withTraceNode_x27___redArg___closed__0));
v___f_2177_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2177_, 0, v_toPure_2172_);
v___f_2178_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2178_, 0, v_toPure_2172_);
v_msg_2179_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__3), 2, 1);
lean_closure_set(v_msg_2179_, 0, v_toPure_2172_);
v___f_2180_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
lean_inc(v_cls_2165_);
v___f_2181_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_2181_, 0, v_toPure_2172_);
lean_closure_set(v___f_2181_, 1, v_cls_2165_);
lean_closure_set(v___f_2181_, 2, v_toBind_2171_);
lean_closure_set(v___f_2181_, 3, v_getOptionsUnrestricted_2175_);
v___x_2182_ = lean_box(v_collapsed_2167_);
v___f_2183_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_2183_, 0, v_k_2166_);
lean_closure_set(v___f_2183_, 1, v_inst_2159_);
lean_closure_set(v___f_2183_, 2, v_inst_2163_);
lean_closure_set(v___f_2183_, 3, v_inst_2158_);
lean_closure_set(v___f_2183_, 4, v_inst_2160_);
lean_closure_set(v___f_2183_, 5, v_inst_2161_);
lean_closure_set(v___f_2183_, 6, v___f_2180_);
lean_closure_set(v___f_2183_, 7, v_cls_2165_);
lean_closure_set(v___f_2183_, 8, v___x_2182_);
lean_closure_set(v___f_2183_, 9, v_tag_2168_);
lean_closure_set(v___f_2183_, 10, v_msg_2179_);
lean_closure_set(v___f_2183_, 11, v_toBind_2171_);
lean_closure_set(v___f_2183_, 12, v___f_2177_);
lean_closure_set(v___f_2183_, 13, v___f_2178_);
lean_closure_set(v___f_2183_, 14, v___x_2174_);
lean_closure_set(v___f_2183_, 15, v_inst_2164_);
lean_closure_set(v___f_2183_, 16, v_toPure_2172_);
lean_closure_set(v___f_2183_, 17, v___f_2181_);
v___x_2184_ = lean_apply_4(v_toBind_2171_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2175_, v___f_2183_);
v___x_2185_ = lean_apply_4(v_map_2173_, lean_box(0), lean_box(0), v___f_2176_, v___x_2184_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___redArg___boxed(lean_object* v_inst_2186_, lean_object* v_inst_2187_, lean_object* v_inst_2188_, lean_object* v_inst_2189_, lean_object* v_inst_2190_, lean_object* v_inst_2191_, lean_object* v_inst_2192_, lean_object* v_cls_2193_, lean_object* v_k_2194_, lean_object* v_collapsed_2195_, lean_object* v_tag_2196_){
_start:
{
uint8_t v_collapsed_boxed_2197_; lean_object* v_res_2198_; 
v_collapsed_boxed_2197_ = lean_unbox(v_collapsed_2195_);
v_res_2198_ = l_Lean_withTraceNode_x27___redArg(v_inst_2186_, v_inst_2187_, v_inst_2188_, v_inst_2189_, v_inst_2190_, v_inst_2191_, v_inst_2192_, v_cls_2193_, v_k_2194_, v_collapsed_boxed_2197_, v_tag_2196_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27(lean_object* v_00_u03b1_2199_, lean_object* v_m_2200_, lean_object* v_inst_2201_, lean_object* v_inst_2202_, lean_object* v_inst_2203_, lean_object* v_inst_2204_, lean_object* v_inst_2205_, lean_object* v_inst_2206_, lean_object* v_inst_2207_, lean_object* v_cls_2208_, lean_object* v_k_2209_, uint8_t v_collapsed_2210_, lean_object* v_tag_2211_){
_start:
{
lean_object* v_toApplicative_2212_; lean_object* v_toFunctor_2213_; lean_object* v_toBind_2214_; lean_object* v_toPure_2215_; lean_object* v_map_2216_; lean_object* v___x_2217_; lean_object* v_getOptionsUnrestricted_2218_; lean_object* v___f_2219_; lean_object* v___f_2220_; lean_object* v___f_2221_; lean_object* v_msg_2222_; lean_object* v___f_2223_; lean_object* v___f_2224_; lean_object* v___x_2225_; lean_object* v___f_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v_toApplicative_2212_ = lean_ctor_get(v_inst_2201_, 0);
v_toFunctor_2213_ = lean_ctor_get(v_toApplicative_2212_, 0);
v_toBind_2214_ = lean_ctor_get(v_inst_2201_, 1);
lean_inc_n(v_toBind_2214_, 3);
v_toPure_2215_ = lean_ctor_get(v_toApplicative_2212_, 1);
lean_inc_n(v_toPure_2215_, 5);
v_map_2216_ = lean_ctor_get(v_toFunctor_2213_, 0);
lean_inc(v_map_2216_);
v___x_2217_ = l_Lean_KVMap_instValueBool;
v_getOptionsUnrestricted_2218_ = lean_ctor_get(v_inst_2205_, 1);
lean_inc_n(v_getOptionsUnrestricted_2218_, 2);
lean_dec_ref(v_inst_2205_);
v___f_2219_ = ((lean_object*)(l_Lean_withTraceNode_x27___redArg___closed__0));
v___f_2220_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2220_, 0, v_toPure_2215_);
v___f_2221_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2221_, 0, v_toPure_2215_);
v_msg_2222_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__3), 2, 1);
lean_closure_set(v_msg_2222_, 0, v_toPure_2215_);
v___f_2223_ = ((lean_object*)(l_Lean_instExceptToTraceResult___redArg___closed__0));
lean_inc(v_cls_2208_);
v___f_2224_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_2224_, 0, v_toPure_2215_);
lean_closure_set(v___f_2224_, 1, v_cls_2208_);
lean_closure_set(v___f_2224_, 2, v_toBind_2214_);
lean_closure_set(v___f_2224_, 3, v_getOptionsUnrestricted_2218_);
v___x_2225_ = lean_box(v_collapsed_2210_);
v___f_2226_ = lean_alloc_closure((void*)(l_Lean_withTraceNode_x27___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_2226_, 0, v_k_2209_);
lean_closure_set(v___f_2226_, 1, v_inst_2202_);
lean_closure_set(v___f_2226_, 2, v_inst_2206_);
lean_closure_set(v___f_2226_, 3, v_inst_2201_);
lean_closure_set(v___f_2226_, 4, v_inst_2203_);
lean_closure_set(v___f_2226_, 5, v_inst_2204_);
lean_closure_set(v___f_2226_, 6, v___f_2223_);
lean_closure_set(v___f_2226_, 7, v_cls_2208_);
lean_closure_set(v___f_2226_, 8, v___x_2225_);
lean_closure_set(v___f_2226_, 9, v_tag_2211_);
lean_closure_set(v___f_2226_, 10, v_msg_2222_);
lean_closure_set(v___f_2226_, 11, v_toBind_2214_);
lean_closure_set(v___f_2226_, 12, v___f_2220_);
lean_closure_set(v___f_2226_, 13, v___f_2221_);
lean_closure_set(v___f_2226_, 14, v___x_2217_);
lean_closure_set(v___f_2226_, 15, v_inst_2207_);
lean_closure_set(v___f_2226_, 16, v_toPure_2215_);
lean_closure_set(v___f_2226_, 17, v___f_2224_);
v___x_2227_ = lean_apply_4(v_toBind_2214_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2218_, v___f_2226_);
v___x_2228_ = lean_apply_4(v_map_2216_, lean_box(0), lean_box(0), v___f_2219_, v___x_2227_);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNode_x27___boxed(lean_object* v_00_u03b1_2229_, lean_object* v_m_2230_, lean_object* v_inst_2231_, lean_object* v_inst_2232_, lean_object* v_inst_2233_, lean_object* v_inst_2234_, lean_object* v_inst_2235_, lean_object* v_inst_2236_, lean_object* v_inst_2237_, lean_object* v_cls_2238_, lean_object* v_k_2239_, lean_object* v_collapsed_2240_, lean_object* v_tag_2241_){
_start:
{
uint8_t v_collapsed_boxed_2242_; lean_object* v_res_2243_; 
v_collapsed_boxed_2242_ = lean_unbox(v_collapsed_2240_);
v_res_2243_ = l_Lean_withTraceNode_x27(v_00_u03b1_2229_, v_m_2230_, v_inst_2231_, v_inst_2232_, v_inst_2233_, v_inst_2234_, v_inst_2235_, v_inst_2236_, v_inst_2237_, v_cls_2238_, v_k_2239_, v_collapsed_boxed_2242_, v_tag_2241_);
return v_res_2243_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__4(void){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2252_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__3));
v___x_2253_ = l_Lean_mkAtom(v___x_2252_);
return v___x_2253_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__5(void){
_start:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2254_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__4, &l_Lean_registerTraceClass___auto__1___closed__4_once, _init_l_Lean_registerTraceClass___auto__1___closed__4);
v___x_2255_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2256_ = lean_array_push(v___x_2255_, v___x_2254_);
return v___x_2256_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__6(void){
_start:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2257_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__5, &l_Lean_registerTraceClass___auto__1___closed__5_once, _init_l_Lean_registerTraceClass___auto__1___closed__5);
v___x_2258_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__2));
v___x_2259_ = lean_box(2);
v___x_2260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2259_);
lean_ctor_set(v___x_2260_, 1, v___x_2258_);
lean_ctor_set(v___x_2260_, 2, v___x_2257_);
return v___x_2260_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__7(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__6, &l_Lean_registerTraceClass___auto__1___closed__6_once, _init_l_Lean_registerTraceClass___auto__1___closed__6);
v___x_2262_ = lean_obj_once(&l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13, &l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13_once, _init_l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__13);
v___x_2263_ = lean_array_push(v___x_2262_, v___x_2261_);
return v___x_2263_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__8(void){
_start:
{
lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; 
v___x_2264_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__7, &l_Lean_registerTraceClass___auto__1___closed__7_once, _init_l_Lean_registerTraceClass___auto__1___closed__7);
v___x_2265_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__11));
v___x_2266_ = lean_box(2);
v___x_2267_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2266_);
lean_ctor_set(v___x_2267_, 1, v___x_2265_);
lean_ctor_set(v___x_2267_, 2, v___x_2264_);
return v___x_2267_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__9(void){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2268_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__8, &l_Lean_registerTraceClass___auto__1___closed__8_once, _init_l_Lean_registerTraceClass___auto__1___closed__8);
v___x_2269_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2270_ = lean_array_push(v___x_2269_, v___x_2268_);
return v___x_2270_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__10(void){
_start:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2271_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__9, &l_Lean_registerTraceClass___auto__1___closed__9_once, _init_l_Lean_registerTraceClass___auto__1___closed__9);
v___x_2272_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2273_ = lean_box(2);
v___x_2274_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
lean_ctor_set(v___x_2274_, 1, v___x_2272_);
lean_ctor_set(v___x_2274_, 2, v___x_2271_);
return v___x_2274_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__11(void){
_start:
{
lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v___x_2275_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__10, &l_Lean_registerTraceClass___auto__1___closed__10_once, _init_l_Lean_registerTraceClass___auto__1___closed__10);
v___x_2276_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2277_ = lean_array_push(v___x_2276_, v___x_2275_);
return v___x_2277_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__12(void){
_start:
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2278_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__11, &l_Lean_registerTraceClass___auto__1___closed__11_once, _init_l_Lean_registerTraceClass___auto__1___closed__11);
v___x_2279_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__7));
v___x_2280_ = lean_box(2);
v___x_2281_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2280_);
lean_ctor_set(v___x_2281_, 1, v___x_2279_);
lean_ctor_set(v___x_2281_, 2, v___x_2278_);
return v___x_2281_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__13(void){
_start:
{
lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v___x_2282_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__12, &l_Lean_registerTraceClass___auto__1___closed__12_once, _init_l_Lean_registerTraceClass___auto__1___closed__12);
v___x_2283_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__5));
v___x_2284_ = lean_array_push(v___x_2283_, v___x_2282_);
return v___x_2284_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1___closed__14(void){
_start:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___x_2285_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__13, &l_Lean_registerTraceClass___auto__1___closed__13_once, _init_l_Lean_registerTraceClass___auto__1___closed__13);
v___x_2286_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__4));
v___x_2287_ = lean_box(2);
v___x_2288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2288_, 0, v___x_2287_);
lean_ctor_set(v___x_2288_, 1, v___x_2286_);
lean_ctor_set(v___x_2288_, 2, v___x_2285_);
return v___x_2288_;
}
}
static lean_object* _init_l_Lean_registerTraceClass___auto__1(void){
_start:
{
lean_object* v___x_2289_; 
v___x_2289_ = lean_obj_once(&l_Lean_registerTraceClass___auto__1___closed__14, &l_Lean_registerTraceClass___auto__1___closed__14_once, _init_l_Lean_registerTraceClass___auto__1___closed__14);
return v___x_2289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2290_, lean_object* v_x_2291_){
_start:
{
if (lean_obj_tag(v_x_2291_) == 0)
{
return v_x_2290_;
}
else
{
lean_object* v_key_2292_; lean_object* v_value_2293_; lean_object* v_tail_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2320_; 
v_key_2292_ = lean_ctor_get(v_x_2291_, 0);
v_value_2293_ = lean_ctor_get(v_x_2291_, 1);
v_tail_2294_ = lean_ctor_get(v_x_2291_, 2);
v_isSharedCheck_2320_ = !lean_is_exclusive(v_x_2291_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2296_ = v_x_2291_;
v_isShared_2297_ = v_isSharedCheck_2320_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_tail_2294_);
lean_inc(v_value_2293_);
lean_inc(v_key_2292_);
lean_dec(v_x_2291_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2320_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2298_; uint64_t v___y_2300_; 
v___x_2298_ = lean_array_get_size(v_x_2290_);
if (lean_obj_tag(v_key_2292_) == 0)
{
uint64_t v___x_2318_; 
v___x_2318_ = 1723ULL;
v___y_2300_ = v___x_2318_;
goto v___jp_2299_;
}
else
{
uint64_t v_hash_2319_; 
v_hash_2319_ = lean_ctor_get_uint64(v_key_2292_, sizeof(void*)*2);
v___y_2300_ = v_hash_2319_;
goto v___jp_2299_;
}
v___jp_2299_:
{
uint64_t v___x_2301_; uint64_t v___x_2302_; uint64_t v_fold_2303_; uint64_t v___x_2304_; uint64_t v___x_2305_; uint64_t v___x_2306_; size_t v___x_2307_; size_t v___x_2308_; size_t v___x_2309_; size_t v___x_2310_; size_t v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2314_; 
v___x_2301_ = 32ULL;
v___x_2302_ = lean_uint64_shift_right(v___y_2300_, v___x_2301_);
v_fold_2303_ = lean_uint64_xor(v___y_2300_, v___x_2302_);
v___x_2304_ = 16ULL;
v___x_2305_ = lean_uint64_shift_right(v_fold_2303_, v___x_2304_);
v___x_2306_ = lean_uint64_xor(v_fold_2303_, v___x_2305_);
v___x_2307_ = lean_uint64_to_usize(v___x_2306_);
v___x_2308_ = lean_usize_of_nat(v___x_2298_);
v___x_2309_ = ((size_t)1ULL);
v___x_2310_ = lean_usize_sub(v___x_2308_, v___x_2309_);
v___x_2311_ = lean_usize_land(v___x_2307_, v___x_2310_);
v___x_2312_ = lean_array_uget_borrowed(v_x_2290_, v___x_2311_);
lean_inc(v___x_2312_);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 2, v___x_2312_);
v___x_2314_ = v___x_2296_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v_key_2292_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v_value_2293_);
lean_ctor_set(v_reuseFailAlloc_2317_, 2, v___x_2312_);
v___x_2314_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
lean_object* v___x_2315_; 
v___x_2315_ = lean_array_uset(v_x_2290_, v___x_2311_, v___x_2314_);
v_x_2290_ = v___x_2315_;
v_x_2291_ = v_tail_2294_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(lean_object* v_i_2321_, lean_object* v_source_2322_, lean_object* v_target_2323_){
_start:
{
lean_object* v___x_2324_; uint8_t v___x_2325_; 
v___x_2324_ = lean_array_get_size(v_source_2322_);
v___x_2325_ = lean_nat_dec_lt(v_i_2321_, v___x_2324_);
if (v___x_2325_ == 0)
{
lean_dec_ref(v_source_2322_);
lean_dec(v_i_2321_);
return v_target_2323_;
}
else
{
lean_object* v_es_2326_; lean_object* v___x_2327_; lean_object* v_source_2328_; lean_object* v_target_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v_es_2326_ = lean_array_fget(v_source_2322_, v_i_2321_);
v___x_2327_ = lean_box(0);
v_source_2328_ = lean_array_fset(v_source_2322_, v_i_2321_, v___x_2327_);
v_target_2329_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(v_target_2323_, v_es_2326_);
v___x_2330_ = lean_unsigned_to_nat(1u);
v___x_2331_ = lean_nat_add(v_i_2321_, v___x_2330_);
lean_dec(v_i_2321_);
v_i_2321_ = v___x_2331_;
v_source_2322_ = v_source_2328_;
v_target_2323_ = v_target_2329_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(lean_object* v_data_2333_){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v_nbuckets_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; 
v___x_2334_ = lean_array_get_size(v_data_2333_);
v___x_2335_ = lean_unsigned_to_nat(2u);
v_nbuckets_2336_ = lean_nat_mul(v___x_2334_, v___x_2335_);
v___x_2337_ = lean_unsigned_to_nat(0u);
v___x_2338_ = lean_box(0);
v___x_2339_ = lean_mk_array(v_nbuckets_2336_, v___x_2338_);
v___x_2340_ = lean_array_propagate_mark(v_data_2333_, v___x_2339_);
v___x_2341_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(v___x_2337_, v_data_2333_, v___x_2340_);
return v___x_2341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(lean_object* v_m_2342_, lean_object* v_a_2343_, lean_object* v_b_2344_){
_start:
{
lean_object* v_size_2345_; lean_object* v_buckets_2346_; lean_object* v___x_2347_; uint64_t v___y_2349_; 
v_size_2345_ = lean_ctor_get(v_m_2342_, 0);
v_buckets_2346_ = lean_ctor_get(v_m_2342_, 1);
v___x_2347_ = lean_array_get_size(v_buckets_2346_);
if (lean_obj_tag(v_a_2343_) == 0)
{
uint64_t v___x_2386_; 
v___x_2386_ = 1723ULL;
v___y_2349_ = v___x_2386_;
goto v___jp_2348_;
}
else
{
uint64_t v_hash_2387_; 
v_hash_2387_ = lean_ctor_get_uint64(v_a_2343_, sizeof(void*)*2);
v___y_2349_ = v_hash_2387_;
goto v___jp_2348_;
}
v___jp_2348_:
{
uint64_t v___x_2350_; uint64_t v___x_2351_; uint64_t v_fold_2352_; uint64_t v___x_2353_; uint64_t v___x_2354_; uint64_t v___x_2355_; size_t v___x_2356_; size_t v___x_2357_; size_t v___x_2358_; size_t v___x_2359_; size_t v___x_2360_; lean_object* v_bkt_2361_; uint8_t v___x_2362_; 
v___x_2350_ = 32ULL;
v___x_2351_ = lean_uint64_shift_right(v___y_2349_, v___x_2350_);
v_fold_2352_ = lean_uint64_xor(v___y_2349_, v___x_2351_);
v___x_2353_ = 16ULL;
v___x_2354_ = lean_uint64_shift_right(v_fold_2352_, v___x_2353_);
v___x_2355_ = lean_uint64_xor(v_fold_2352_, v___x_2354_);
v___x_2356_ = lean_uint64_to_usize(v___x_2355_);
v___x_2357_ = lean_usize_of_nat(v___x_2347_);
v___x_2358_ = ((size_t)1ULL);
v___x_2359_ = lean_usize_sub(v___x_2357_, v___x_2358_);
v___x_2360_ = lean_usize_land(v___x_2356_, v___x_2359_);
v_bkt_2361_ = lean_array_uget_borrowed(v_buckets_2346_, v___x_2360_);
v___x_2362_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_Trace_0__Lean_checkTraceOption_go_spec__0_spec__0___redArg(v_a_2343_, v_bkt_2361_);
if (v___x_2362_ == 0)
{
lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2383_; 
lean_inc_ref(v_buckets_2346_);
lean_inc(v_size_2345_);
v_isSharedCheck_2383_ = !lean_is_exclusive(v_m_2342_);
if (v_isSharedCheck_2383_ == 0)
{
lean_object* v_unused_2384_; lean_object* v_unused_2385_; 
v_unused_2384_ = lean_ctor_get(v_m_2342_, 1);
lean_dec(v_unused_2384_);
v_unused_2385_ = lean_ctor_get(v_m_2342_, 0);
lean_dec(v_unused_2385_);
v___x_2364_ = v_m_2342_;
v_isShared_2365_ = v_isSharedCheck_2383_;
goto v_resetjp_2363_;
}
else
{
lean_dec(v_m_2342_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2383_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2366_; lean_object* v_size_x27_2367_; lean_object* v___x_2368_; lean_object* v_buckets_x27_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; uint8_t v___x_2375_; 
v___x_2366_ = lean_unsigned_to_nat(1u);
v_size_x27_2367_ = lean_nat_add(v_size_2345_, v___x_2366_);
lean_dec(v_size_2345_);
lean_inc(v_bkt_2361_);
v___x_2368_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2368_, 0, v_a_2343_);
lean_ctor_set(v___x_2368_, 1, v_b_2344_);
lean_ctor_set(v___x_2368_, 2, v_bkt_2361_);
v_buckets_x27_2369_ = lean_array_uset(v_buckets_2346_, v___x_2360_, v___x_2368_);
v___x_2370_ = lean_unsigned_to_nat(4u);
v___x_2371_ = lean_nat_mul(v_size_x27_2367_, v___x_2370_);
v___x_2372_ = lean_unsigned_to_nat(3u);
v___x_2373_ = lean_nat_div(v___x_2371_, v___x_2372_);
lean_dec(v___x_2371_);
v___x_2374_ = lean_array_get_size(v_buckets_x27_2369_);
v___x_2375_ = lean_nat_dec_le(v___x_2373_, v___x_2374_);
lean_dec(v___x_2373_);
if (v___x_2375_ == 0)
{
lean_object* v_val_2376_; lean_object* v___x_2378_; 
v_val_2376_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(v_buckets_x27_2369_);
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 1, v_val_2376_);
lean_ctor_set(v___x_2364_, 0, v_size_x27_2367_);
v___x_2378_ = v___x_2364_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v_size_x27_2367_);
lean_ctor_set(v_reuseFailAlloc_2379_, 1, v_val_2376_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
return v___x_2378_;
}
}
else
{
lean_object* v___x_2381_; 
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 1, v_buckets_x27_2369_);
lean_ctor_set(v___x_2364_, 0, v_size_x27_2367_);
v___x_2381_ = v___x_2364_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_size_x27_2367_);
lean_ctor_set(v_reuseFailAlloc_2382_, 1, v_buckets_x27_2369_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
}
else
{
lean_dec(v_b_2344_);
lean_dec(v_a_2343_);
return v_m_2342_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTraceClass(lean_object* v_traceClassName_2391_, uint8_t v_inherited_2392_, lean_object* v_ref_2393_){
_start:
{
lean_object* v___x_2395_; lean_object* v_optionName_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2395_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v_optionName_2396_ = l_Lean_Name_append(v___x_2395_, v_traceClassName_2391_);
v___x_2397_ = ((lean_object*)(l_Lean_registerTraceClass___closed__0));
v___x_2398_ = ((lean_object*)(l_Lean_registerTraceClass___closed__1));
v___x_2399_ = lean_box(0);
lean_inc_n(v_optionName_2396_, 2);
v___x_2400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2400_, 0, v_optionName_2396_);
lean_ctor_set(v___x_2400_, 1, v_ref_2393_);
lean_ctor_set(v___x_2400_, 2, v___x_2397_);
lean_ctor_set(v___x_2400_, 3, v___x_2398_);
lean_ctor_set(v___x_2400_, 4, v___x_2399_);
v___x_2401_ = lean_register_option(v_optionName_2396_, v___x_2400_);
if (lean_obj_tag(v___x_2401_) == 0)
{
lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2417_; 
v_isSharedCheck_2417_ = !lean_is_exclusive(v___x_2401_);
if (v_isSharedCheck_2417_ == 0)
{
lean_object* v_unused_2418_; 
v_unused_2418_ = lean_ctor_get(v___x_2401_, 0);
lean_dec(v_unused_2418_);
v___x_2403_ = v___x_2401_;
v_isShared_2404_ = v_isSharedCheck_2417_;
goto v_resetjp_2402_;
}
else
{
lean_dec(v___x_2401_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2417_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
if (v_inherited_2392_ == 0)
{
lean_object* v___x_2405_; lean_object* v___x_2407_; 
lean_dec(v_optionName_2396_);
v___x_2405_ = lean_box(0);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 0, v___x_2405_);
v___x_2407_ = v___x_2403_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v___x_2405_);
v___x_2407_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
return v___x_2407_;
}
}
else
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2409_ = l_Lean_inheritedTraceOptions;
v___x_2410_ = lean_st_ref_take(v___x_2409_);
v___x_2411_ = lean_box(0);
v___x_2412_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(v___x_2410_, v_optionName_2396_, v___x_2411_);
v___x_2413_ = lean_st_ref_put(v___x_2409_, v___x_2412_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 0, v___x_2413_);
v___x_2415_ = v___x_2403_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
}
}
else
{
lean_dec(v_optionName_2396_);
return v___x_2401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTraceClass___boxed(lean_object* v_traceClassName_2419_, lean_object* v_inherited_2420_, lean_object* v_ref_2421_, lean_object* v_a_2422_){
_start:
{
uint8_t v_inherited_boxed_2423_; lean_object* v_res_2424_; 
v_inherited_boxed_2423_ = lean_unbox(v_inherited_2420_);
v_res_2424_ = l_Lean_registerTraceClass(v_traceClassName_2419_, v_inherited_boxed_2423_, v_ref_2421_);
return v_res_2424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0(lean_object* v_00_u03b2_2425_, lean_object* v_m_2426_, lean_object* v_a_2427_, lean_object* v_b_2428_){
_start:
{
lean_object* v___x_2429_; 
v___x_2429_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0___redArg(v_m_2426_, v_a_2427_, v_b_2428_);
return v___x_2429_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0(lean_object* v_00_u03b2_2430_, lean_object* v_data_2431_){
_start:
{
lean_object* v___x_2432_; 
v___x_2432_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0___redArg(v_data_2431_);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2433_, lean_object* v_i_2434_, lean_object* v_source_2435_, lean_object* v_target_2436_){
_start:
{
lean_object* v___x_2437_; 
v___x_2437_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1___redArg(v_i_2434_, v_source_2435_, v_target_2436_);
return v___x_2437_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2438_, lean_object* v_x_2439_, lean_object* v_x_2440_){
_start:
{
lean_object* v___x_2441_; 
v___x_2441_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_registerTraceClass_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2439_, v_x_2440_);
return v___x_2441_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8(void){
_start:
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
v___x_2451_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__1));
v___x_2452_ = l_String_toRawSubstring_x27(v___x_2451_);
return v___x_2452_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14(void){
_start:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2458_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__13));
v___x_2459_ = l_String_toRawSubstring_x27(v___x_2458_);
return v___x_2459_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19(void){
_start:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2464_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__18));
v___x_2465_ = l_String_toRawSubstring_x27(v___x_2464_);
return v___x_2465_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31(void){
_start:
{
lean_object* v___x_2493_; 
v___x_2493_ = l_Array_mkArray0___redArg();
return v___x_2493_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41(void){
_start:
{
lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2519_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__40));
v___x_2520_ = l_String_toRawSubstring_x27(v___x_2519_);
return v___x_2520_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58(void){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2555_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__57));
v___x_2556_ = l_String_toRawSubstring_x27(v___x_2555_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(lean_object* v_id_2578_, lean_object* v_s_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_){
_start:
{
lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; lean_object* v___y_2606_; lean_object* v_msg_2679_; lean_object* v_quotContext_2680_; lean_object* v_currMacroScope_2681_; lean_object* v_ref_2682_; lean_object* v___y_2683_; lean_object* v___x_2729_; lean_object* v___x_2730_; uint8_t v___x_2731_; 
lean_inc(v_s_2579_);
v___x_2729_ = l_Lean_Syntax_getKind(v_s_2579_);
v___x_2730_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__49));
v___x_2731_ = lean_name_eq(v___x_2729_, v___x_2730_);
lean_dec(v___x_2729_);
if (v___x_2731_ == 0)
{
lean_object* v_quotContext_2732_; lean_object* v_currMacroScope_2733_; lean_object* v_ref_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; 
v_quotContext_2732_ = lean_ctor_get(v_a_2580_, 1);
v_currMacroScope_2733_ = lean_ctor_get(v_a_2580_, 2);
v_ref_2734_ = lean_ctor_get(v_a_2580_, 5);
v___x_2735_ = l_Lean_SourceInfo_fromRef(v_ref_2734_, v___x_2731_);
v___x_2736_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__51));
v___x_2737_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__52));
v___x_2738_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5));
lean_inc_n(v___x_2735_, 8);
v___x_2739_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2735_);
lean_ctor_set(v___x_2739_, 1, v___x_2738_);
v___x_2740_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7));
v___x_2741_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8);
v___x_2742_ = lean_box(0);
lean_inc_n(v_currMacroScope_2733_, 3);
lean_inc_n(v_quotContext_2732_, 3);
v___x_2743_ = l_Lean_addMacroScope(v_quotContext_2732_, v___x_2742_, v_currMacroScope_2733_);
v___x_2744_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__55));
v___x_2745_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2735_);
lean_ctor_set(v___x_2745_, 1, v___x_2741_);
lean_ctor_set(v___x_2745_, 2, v___x_2743_);
lean_ctor_set(v___x_2745_, 3, v___x_2744_);
v___x_2746_ = l_Lean_Syntax_node1(v___x_2735_, v___x_2740_, v___x_2745_);
v___x_2747_ = l_Lean_Syntax_node2(v___x_2735_, v___x_2737_, v___x_2739_, v___x_2746_);
v___x_2748_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__56));
v___x_2749_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2749_, 0, v___x_2735_);
lean_ctor_set(v___x_2749_, 1, v___x_2748_);
v___x_2750_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2751_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__58);
v___x_2752_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__59));
v___x_2753_ = l_Lean_addMacroScope(v_quotContext_2732_, v___x_2752_, v_currMacroScope_2733_);
v___x_2754_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__64));
v___x_2755_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2735_);
lean_ctor_set(v___x_2755_, 1, v___x_2751_);
lean_ctor_set(v___x_2755_, 2, v___x_2753_);
lean_ctor_set(v___x_2755_, 3, v___x_2754_);
v___x_2756_ = l_Lean_Syntax_node1(v___x_2735_, v___x_2750_, v___x_2755_);
v___x_2757_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16));
v___x_2758_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___x_2735_);
lean_ctor_set(v___x_2758_, 1, v___x_2757_);
v___x_2759_ = l_Lean_Syntax_node5(v___x_2735_, v___x_2736_, v___x_2747_, v_s_2579_, v___x_2749_, v___x_2756_, v___x_2758_);
v_msg_2679_ = v___x_2759_;
v_quotContext_2680_ = v_quotContext_2732_;
v_currMacroScope_2681_ = v_currMacroScope_2733_;
v_ref_2682_ = v_ref_2734_;
v___y_2683_ = v_a_2581_;
goto v___jp_2678_;
}
else
{
lean_object* v_quotContext_2760_; lean_object* v_currMacroScope_2761_; lean_object* v_ref_2762_; uint8_t v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; 
v_quotContext_2760_ = lean_ctor_get(v_a_2580_, 1);
v_currMacroScope_2761_ = lean_ctor_get(v_a_2580_, 2);
v_ref_2762_ = lean_ctor_get(v_a_2580_, 5);
v___x_2763_ = 0;
v___x_2764_ = l_Lean_SourceInfo_fromRef(v_ref_2762_, v___x_2763_);
v___x_2765_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__66));
v___x_2766_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__67));
lean_inc(v___x_2764_);
v___x_2767_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2764_);
lean_ctor_set(v___x_2767_, 1, v___x_2766_);
v___x_2768_ = l_Lean_Syntax_node2(v___x_2764_, v___x_2765_, v___x_2767_, v_s_2579_);
lean_inc(v_currMacroScope_2761_);
lean_inc(v_quotContext_2760_);
v_msg_2679_ = v___x_2768_;
v_quotContext_2680_ = v_quotContext_2760_;
v_currMacroScope_2681_ = v_currMacroScope_2761_;
v_ref_2682_ = v_ref_2762_;
v___y_2683_ = v_a_2581_;
goto v___jp_2678_;
}
v___jp_2582_:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; 
lean_inc_n(v___y_2593_, 8);
lean_inc(v___y_2601_);
lean_inc_n(v___y_2603_, 30);
v___x_2607_ = l_Lean_Syntax_node5(v___y_2603_, v___y_2601_, v___y_2587_, v___y_2593_, v___y_2593_, v___y_2594_, v___y_2606_);
lean_inc(v___y_2584_);
v___x_2608_ = l_Lean_Syntax_node1(v___y_2603_, v___y_2584_, v___x_2607_);
lean_inc(v___y_2605_);
v___x_2609_ = l_Lean_Syntax_node4(v___y_2603_, v___y_2605_, v___y_2586_, v___y_2593_, v___y_2598_, v___x_2608_);
lean_inc_n(v___y_2585_, 3);
v___x_2610_ = l_Lean_Syntax_node2(v___y_2603_, v___y_2585_, v___x_2609_, v___y_2593_);
v___x_2611_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__0));
lean_inc_ref_n(v___y_2588_, 7);
lean_inc_ref_n(v___y_2595_, 7);
lean_inc_ref_n(v___y_2604_, 10);
v___x_2612_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2611_);
v___x_2613_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__1));
v___x_2614_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___y_2603_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
v___x_2615_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__2));
v___x_2616_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2615_);
v___x_2617_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__3));
v___x_2618_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2617_);
v___x_2619_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__4));
v___x_2620_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2619_);
v___x_2621_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__5));
v___x_2622_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___y_2603_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
v___x_2623_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__7));
v___x_2624_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__8);
v___x_2625_ = lean_box(0);
lean_inc_n(v___y_2600_, 2);
lean_inc_n(v___y_2583_, 2);
v___x_2626_ = l_Lean_addMacroScope(v___y_2583_, v___x_2625_, v___y_2600_);
v___x_2627_ = l_Lean_Name_mkStr1(v___y_2604_);
v___x_2628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2627_);
lean_inc_n(v___y_2590_, 2);
v___x_2629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2628_);
lean_ctor_set(v___x_2629_, 1, v___y_2590_);
v___x_2630_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2630_, 0, v___y_2603_);
lean_ctor_set(v___x_2630_, 1, v___x_2624_);
lean_ctor_set(v___x_2630_, 2, v___x_2626_);
lean_ctor_set(v___x_2630_, 3, v___x_2629_);
v___x_2631_ = l_Lean_Syntax_node1(v___y_2603_, v___x_2623_, v___x_2630_);
v___x_2632_ = l_Lean_Syntax_node2(v___y_2603_, v___x_2620_, v___x_2622_, v___x_2631_);
v___x_2633_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__9));
v___x_2634_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2633_);
v___x_2635_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__10));
v___x_2636_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2636_, 0, v___y_2603_);
lean_ctor_set(v___x_2636_, 1, v___x_2635_);
v___x_2637_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__11));
v___x_2638_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2637_);
v___x_2639_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__12));
v___x_2640_ = l_Lean_Name_mkStr4(v___y_2604_, v___y_2595_, v___y_2588_, v___x_2639_);
v___x_2641_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__14);
v___x_2642_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__15));
v___x_2643_ = l_Lean_Name_mkStr2(v___y_2604_, v___x_2642_);
lean_inc(v___x_2643_);
v___x_2644_ = l_Lean_addMacroScope(v___y_2583_, v___x_2643_, v___y_2600_);
v___x_2645_ = lean_box(0);
v___x_2646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2643_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
v___x_2647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2647_, 0, v___x_2646_);
lean_ctor_set(v___x_2647_, 1, v___y_2590_);
v___x_2648_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2648_, 0, v___y_2603_);
lean_ctor_set(v___x_2648_, 1, v___x_2641_);
lean_ctor_set(v___x_2648_, 2, v___x_2644_);
lean_ctor_set(v___x_2648_, 3, v___x_2647_);
lean_inc(v___y_2592_);
lean_inc_n(v___y_2596_, 4);
v___x_2649_ = l_Lean_Syntax_node1(v___y_2603_, v___y_2596_, v___y_2592_);
lean_inc(v___x_2640_);
v___x_2650_ = l_Lean_Syntax_node2(v___y_2603_, v___x_2640_, v___x_2648_, v___x_2649_);
lean_inc(v___x_2638_);
v___x_2651_ = l_Lean_Syntax_node1(v___y_2603_, v___x_2638_, v___x_2650_);
v___x_2652_ = l_Lean_Syntax_node2(v___y_2603_, v___x_2634_, v___x_2636_, v___x_2651_);
v___x_2653_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__16));
v___x_2654_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2654_, 0, v___y_2603_);
lean_ctor_set(v___x_2654_, 1, v___x_2653_);
v___x_2655_ = l_Lean_Syntax_node3(v___y_2603_, v___x_2618_, v___x_2632_, v___x_2652_, v___x_2654_);
v___x_2656_ = l_Lean_Syntax_node2(v___y_2603_, v___x_2616_, v___y_2593_, v___x_2655_);
v___x_2657_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__17));
v___x_2658_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2658_, 0, v___y_2603_);
lean_ctor_set(v___x_2658_, 1, v___x_2657_);
v___x_2659_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__19);
v___x_2660_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__20));
v___x_2661_ = l_Lean_Name_mkStr2(v___y_2604_, v___x_2660_);
lean_inc(v___x_2661_);
v___x_2662_ = l_Lean_addMacroScope(v___y_2583_, v___x_2661_, v___y_2600_);
v___x_2663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2661_);
lean_ctor_set(v___x_2663_, 1, v___x_2645_);
v___x_2664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
lean_ctor_set(v___x_2664_, 1, v___y_2590_);
v___x_2665_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2665_, 0, v___y_2603_);
lean_ctor_set(v___x_2665_, 1, v___x_2659_);
lean_ctor_set(v___x_2665_, 2, v___x_2662_);
lean_ctor_set(v___x_2665_, 3, v___x_2664_);
v___x_2666_ = l_Lean_Syntax_node2(v___y_2603_, v___y_2596_, v___y_2592_, v___y_2591_);
v___x_2667_ = l_Lean_Syntax_node2(v___y_2603_, v___x_2640_, v___x_2665_, v___x_2666_);
v___x_2668_ = l_Lean_Syntax_node1(v___y_2603_, v___x_2638_, v___x_2667_);
v___x_2669_ = l_Lean_Syntax_node2(v___y_2603_, v___y_2585_, v___x_2668_, v___y_2593_);
v___x_2670_ = l_Lean_Syntax_node1(v___y_2603_, v___y_2596_, v___x_2669_);
lean_inc_n(v___y_2599_, 2);
v___x_2671_ = l_Lean_Syntax_node1(v___y_2603_, v___y_2599_, v___x_2670_);
v___x_2672_ = l_Lean_Syntax_node6(v___y_2603_, v___x_2612_, v___x_2614_, v___x_2656_, v___x_2658_, v___x_2671_, v___y_2593_, v___y_2593_);
v___x_2673_ = l_Lean_Syntax_node2(v___y_2603_, v___y_2585_, v___x_2672_, v___y_2593_);
v___x_2674_ = l_Lean_Syntax_node2(v___y_2603_, v___y_2596_, v___x_2610_, v___x_2673_);
v___x_2675_ = l_Lean_Syntax_node1(v___y_2603_, v___y_2599_, v___x_2674_);
lean_inc(v___y_2597_);
v___x_2676_ = l_Lean_Syntax_node2(v___y_2603_, v___y_2597_, v___y_2602_, v___x_2675_);
v___x_2677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2677_, 0, v___x_2676_);
lean_ctor_set(v___x_2677_, 1, v___y_2589_);
return v___x_2677_;
}
v___jp_2678_:
{
uint8_t v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2684_ = 0;
v___x_2685_ = l_Lean_SourceInfo_fromRef(v_ref_2682_, v___x_2684_);
v___x_2686_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__0));
v___x_2687_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__1));
v___x_2688_ = ((lean_object*)(l_Lean_registerTraceClass___auto__1___closed__0));
v___x_2689_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__22));
v___x_2690_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__23));
lean_inc_n(v___x_2685_, 7);
v___x_2691_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2685_);
lean_ctor_set(v___x_2691_, 1, v___x_2690_);
v___x_2692_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__25));
v___x_2693_ = ((lean_object*)(l_Lean_MonadTrace_getInheritedTraceOptions___autoParam___closed__9));
v___x_2694_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__27));
v___x_2695_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__29));
v___x_2696_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__30));
v___x_2697_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2685_);
lean_ctor_set(v___x_2697_, 1, v___x_2696_);
v___x_2698_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__31);
v___x_2699_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2685_);
lean_ctor_set(v___x_2699_, 1, v___x_2693_);
lean_ctor_set(v___x_2699_, 2, v___x_2698_);
v___x_2700_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__33));
lean_inc_ref(v___x_2699_);
v___x_2701_ = l_Lean_Syntax_node1(v___x_2685_, v___x_2700_, v___x_2699_);
v___x_2702_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__35));
v___x_2703_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__37));
v___x_2704_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__39));
v___x_2705_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41, &l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41_once, _init_l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__41);
v___x_2706_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__42));
lean_inc(v_currMacroScope_2681_);
lean_inc(v_quotContext_2680_);
v___x_2707_ = l_Lean_addMacroScope(v_quotContext_2680_, v___x_2706_, v_currMacroScope_2681_);
v___x_2708_ = lean_box(0);
v___x_2709_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2685_);
lean_ctor_set(v___x_2709_, 1, v___x_2705_);
lean_ctor_set(v___x_2709_, 2, v___x_2707_);
lean_ctor_set(v___x_2709_, 3, v___x_2708_);
lean_inc_ref(v___x_2709_);
v___x_2710_ = l_Lean_Syntax_node1(v___x_2685_, v___x_2704_, v___x_2709_);
v___x_2711_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__43));
v___x_2712_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2685_);
lean_ctor_set(v___x_2712_, 1, v___x_2711_);
v___x_2713_ = l_Lean_Syntax_getId(v_id_2578_);
v___x_2714_ = l_Lean_Name_eraseMacroScopes(v___x_2713_);
lean_dec(v___x_2713_);
lean_inc(v___x_2714_);
v___x_2715_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_2708_, v___x_2714_);
if (lean_obj_tag(v___x_2715_) == 0)
{
lean_object* v___x_2716_; 
v___x_2716_ = l_Lean_quoteNameMk(v___x_2714_);
v___y_2583_ = v_quotContext_2680_;
v___y_2584_ = v___x_2702_;
v___y_2585_ = v___x_2694_;
v___y_2586_ = v___x_2697_;
v___y_2587_ = v___x_2710_;
v___y_2588_ = v___x_2688_;
v___y_2589_ = v___y_2683_;
v___y_2590_ = v___x_2708_;
v___y_2591_ = v_msg_2679_;
v___y_2592_ = v___x_2709_;
v___y_2593_ = v___x_2699_;
v___y_2594_ = v___x_2712_;
v___y_2595_ = v___x_2687_;
v___y_2596_ = v___x_2693_;
v___y_2597_ = v___x_2689_;
v___y_2598_ = v___x_2701_;
v___y_2599_ = v___x_2692_;
v___y_2600_ = v_currMacroScope_2681_;
v___y_2601_ = v___x_2703_;
v___y_2602_ = v___x_2691_;
v___y_2603_ = v___x_2685_;
v___y_2604_ = v___x_2686_;
v___y_2605_ = v___x_2695_;
v___y_2606_ = v___x_2716_;
goto v___jp_2582_;
}
else
{
lean_object* v_val_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
lean_dec(v___x_2714_);
v_val_2717_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_val_2717_);
lean_dec_ref_known(v___x_2715_, 1);
v___x_2718_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__45));
v___x_2719_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__46));
v___x_2720_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___closed__47));
v___x_2721_ = lean_string_intercalate(v___x_2720_, v_val_2717_);
v___x_2722_ = lean_string_append(v___x_2719_, v___x_2721_);
lean_dec_ref(v___x_2721_);
v___x_2723_ = lean_box(2);
v___x_2724_ = l_Lean_Syntax_mkNameLit(v___x_2722_, v___x_2723_);
v___x_2725_ = lean_unsigned_to_nat(1u);
v___x_2726_ = lean_mk_empty_array_with_capacity(v___x_2725_);
v___x_2727_ = lean_array_push(v___x_2726_, v___x_2724_);
v___x_2728_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2728_, 0, v___x_2723_);
lean_ctor_set(v___x_2728_, 1, v___x_2718_);
lean_ctor_set(v___x_2728_, 2, v___x_2727_);
v___y_2583_ = v_quotContext_2680_;
v___y_2584_ = v___x_2702_;
v___y_2585_ = v___x_2694_;
v___y_2586_ = v___x_2697_;
v___y_2587_ = v___x_2710_;
v___y_2588_ = v___x_2688_;
v___y_2589_ = v___y_2683_;
v___y_2590_ = v___x_2708_;
v___y_2591_ = v_msg_2679_;
v___y_2592_ = v___x_2709_;
v___y_2593_ = v___x_2699_;
v___y_2594_ = v___x_2712_;
v___y_2595_ = v___x_2687_;
v___y_2596_ = v___x_2693_;
v___y_2597_ = v___x_2689_;
v___y_2598_ = v___x_2701_;
v___y_2599_ = v___x_2692_;
v___y_2600_ = v_currMacroScope_2681_;
v___y_2601_ = v___x_2703_;
v___y_2602_ = v___x_2691_;
v___y_2603_ = v___x_2685_;
v___y_2604_ = v___x_2686_;
v___y_2605_ = v___x_2695_;
v___y_2606_ = v___x_2728_;
goto v___jp_2582_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_expandTraceMacro___boxed(lean_object* v_id_2769_, lean_object* v_s_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(v_id_2769_, v_s_2770_, v_a_2771_, v_a_2772_);
lean_dec_ref(v_a_2771_);
lean_dec(v_id_2769_);
return v_res_2773_;
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(lean_object* v_x_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_){
_start:
{
lean_object* v___x_2831_; uint8_t v___x_2832_; 
v___x_2831_ = ((lean_object*)(l_Lean_doElemTrace_x5b___x5d_____00__closed__1));
lean_inc(v_x_2828_);
v___x_2832_ = l_Lean_Syntax_isOfKind(v_x_2828_, v___x_2831_);
if (v___x_2832_ == 0)
{
lean_object* v___x_2833_; lean_object* v___x_2834_; 
lean_dec(v_x_2828_);
v___x_2833_ = lean_box(1);
v___x_2834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2833_);
lean_ctor_set(v___x_2834_, 1, v_a_2830_);
return v___x_2834_;
}
else
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v_a_2840_; lean_object* v_a_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2848_; 
v___x_2835_ = lean_unsigned_to_nat(1u);
v___x_2836_ = l_Lean_Syntax_getArg(v_x_2828_, v___x_2835_);
v___x_2837_ = lean_unsigned_to_nat(3u);
v___x_2838_ = l_Lean_Syntax_getArg(v_x_2828_, v___x_2837_);
lean_dec(v_x_2828_);
v___x_2839_ = l___private_Lean_Util_Trace_0__Lean_expandTraceMacro(v___x_2836_, v___x_2838_, v_a_2829_, v_a_2830_);
lean_dec(v___x_2836_);
v_a_2840_ = lean_ctor_get(v___x_2839_, 0);
v_a_2841_ = lean_ctor_get(v___x_2839_, 1);
v_isSharedCheck_2848_ = !lean_is_exclusive(v___x_2839_);
if (v_isSharedCheck_2848_ == 0)
{
v___x_2843_ = v___x_2839_;
v_isShared_2844_ = v_isSharedCheck_2848_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_a_2841_);
lean_inc(v_a_2840_);
lean_dec(v___x_2839_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2848_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
lean_object* v___x_2846_; 
if (v_isShared_2844_ == 0)
{
v___x_2846_ = v___x_2843_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_a_2840_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v_a_2841_);
v___x_2846_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
return v___x_2846_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1___boxed(lean_object* v_x_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_){
_start:
{
lean_object* v_res_2852_; 
v_res_2852_ = l_Lean___aux__Lean__Util__Trace______macroRules__Lean__doElemTrace_x5b___x5d______1(v_x_2849_, v_a_2850_, v_a_2851_);
lean_dec_ref(v_a_2850_);
return v_res_2852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(lean_object* v_inst_2853_, lean_object* v_inst_2854_, lean_object* v_inst_2855_, lean_object* v_inst_2856_, lean_object* v_always_2857_, lean_object* v_inst_2858_, lean_object* v_cls_2859_, uint8_t v_collapsed_2860_, lean_object* v_tag_2861_, lean_object* v_opts_2862_, uint8_t v_clsEnabled_2863_, lean_object* v_oldTraces_2864_, lean_object* v_ref_2865_, lean_object* v_msg_2866_, lean_object* v_resStartStop_2867_){
_start:
{
lean_object* v___x_2868_; lean_object* v_toBind_2869_; lean_object* v___x_2870_; lean_object* v_snd_2871_; lean_object* v_fst_2872_; lean_object* v_fst_2873_; lean_object* v_snd_2874_; lean_object* v___f_2875_; lean_object* v___f_2876_; lean_object* v_data_2878_; lean_object* v___x_2881_; lean_object* v___x_2882_; uint8_t v___y_2893_; double v___y_2898_; uint8_t v___x_2903_; 
v___x_2868_ = l_Lean_KVMap_instValueBool;
v_toBind_2869_ = lean_ctor_get(v_inst_2853_, 1);
lean_inc(v_toBind_2869_);
v___x_2870_ = l_instMonadExceptOfMonadExceptOf___redArg(v_always_2857_);
v_snd_2871_ = lean_ctor_get(v_resStartStop_2867_, 1);
lean_inc(v_snd_2871_);
v_fst_2872_ = lean_ctor_get(v_resStartStop_2867_, 0);
lean_inc_n(v_fst_2872_, 2);
lean_dec_ref(v_resStartStop_2867_);
v_fst_2873_ = lean_ctor_get(v_snd_2871_, 0);
lean_inc(v_fst_2873_);
v_snd_2874_ = lean_ctor_get(v_snd_2871_, 1);
lean_inc(v_snd_2874_);
lean_dec(v_snd_2871_);
lean_inc_ref(v_oldTraces_2864_);
v___f_2875_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2875_, 0, v_oldTraces_2864_);
lean_inc_ref(v_inst_2853_);
v___f_2876_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2876_, 0, v_inst_2853_);
lean_closure_set(v___f_2876_, 1, v___x_2870_);
lean_closure_set(v___f_2876_, 2, v_fst_2872_);
v___x_2881_ = l_Lean_trace_profiler;
v___x_2882_ = l_Lean_Option_get___redArg(v___x_2868_, v_opts_2862_, v___x_2881_);
v___x_2903_ = lean_unbox(v___x_2882_);
if (v___x_2903_ == 0)
{
uint8_t v___x_2904_; 
v___x_2904_ = lean_unbox(v___x_2882_);
v___y_2893_ = v___x_2904_;
goto v___jp_2892_;
}
else
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; uint8_t v___x_2908_; 
v___x_2905_ = l_Lean_KVMap_instValueNat;
v___x_2906_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2907_ = l_Lean_Option_get___redArg(v___x_2868_, v_opts_2862_, v___x_2906_);
v___x_2908_ = lean_unbox(v___x_2907_);
lean_dec(v___x_2907_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2909_; lean_object* v___x_2910_; double v___x_2911_; double v___x_2912_; double v___x_2913_; 
v___x_2909_ = l_Lean_trace_profiler_threshold;
v___x_2910_ = l_Lean_Option_get___redArg(v___x_2905_, v_opts_2862_, v___x_2909_);
v___x_2911_ = lean_float_of_nat(v___x_2910_);
lean_dec(v___x_2910_);
v___x_2912_ = lean_float_once(&l_Lean_trace_profiler_threshold_unitAdjusted___closed__0, &l_Lean_trace_profiler_threshold_unitAdjusted___closed__0_once, _init_l_Lean_trace_profiler_threshold_unitAdjusted___closed__0);
v___x_2913_ = lean_float_div(v___x_2911_, v___x_2912_);
v___y_2898_ = v___x_2913_;
goto v___jp_2897_;
}
else
{
lean_object* v___x_2914_; lean_object* v___x_2915_; double v___x_2916_; 
v___x_2914_ = l_Lean_trace_profiler_threshold;
v___x_2915_ = l_Lean_Option_get___redArg(v___x_2905_, v_opts_2862_, v___x_2914_);
v___x_2916_ = lean_float_of_nat(v___x_2915_);
lean_dec(v___x_2915_);
v___y_2898_ = v___x_2916_;
goto v___jp_2897_;
}
}
v___jp_2877_:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2879_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg(v_inst_2853_, v_inst_2854_, v_inst_2855_, v_inst_2856_, v_oldTraces_2864_, v_data_2878_, v_ref_2865_, v_msg_2866_);
v___x_2880_ = lean_apply_4(v_toBind_2869_, lean_box(0), lean_box(0), v___x_2879_, v___f_2876_);
return v___x_2880_;
}
v___jp_2883_:
{
lean_object* v_result_2884_; lean_object* v___x_2885_; double v___x_2886_; lean_object* v_data_2887_; uint8_t v___x_2888_; 
v_result_2884_ = lean_apply_1(v_inst_2858_, v_fst_2872_);
v___x_2885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2885_, 0, v_result_2884_);
v___x_2886_ = lean_float_once(&l_Lean_addTrace___redArg___lam__0___closed__0, &l_Lean_addTrace___redArg___lam__0___closed__0_once, _init_l_Lean_addTrace___redArg___lam__0___closed__0);
lean_inc_ref(v_tag_2861_);
lean_inc_ref(v___x_2885_);
lean_inc(v_cls_2859_);
v_data_2887_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2887_, 0, v_cls_2859_);
lean_ctor_set(v_data_2887_, 1, v___x_2885_);
lean_ctor_set(v_data_2887_, 2, v_tag_2861_);
lean_ctor_set_float(v_data_2887_, sizeof(void*)*3, v___x_2886_);
lean_ctor_set_float(v_data_2887_, sizeof(void*)*3 + 8, v___x_2886_);
lean_ctor_set_uint8(v_data_2887_, sizeof(void*)*3 + 16, v_collapsed_2860_);
v___x_2888_ = lean_unbox(v___x_2882_);
lean_dec(v___x_2882_);
if (v___x_2888_ == 0)
{
lean_dec_ref_known(v___x_2885_, 1);
lean_dec(v_snd_2874_);
lean_dec(v_fst_2873_);
lean_dec_ref(v_tag_2861_);
lean_dec(v_cls_2859_);
v_data_2878_ = v_data_2887_;
goto v___jp_2877_;
}
else
{
lean_object* v_data_2889_; double v___x_2890_; double v___x_2891_; 
lean_dec_ref_known(v_data_2887_, 3);
v_data_2889_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2889_, 0, v_cls_2859_);
lean_ctor_set(v_data_2889_, 1, v___x_2885_);
lean_ctor_set(v_data_2889_, 2, v_tag_2861_);
v___x_2890_ = lean_unbox_float(v_fst_2873_);
lean_dec(v_fst_2873_);
lean_ctor_set_float(v_data_2889_, sizeof(void*)*3, v___x_2890_);
v___x_2891_ = lean_unbox_float(v_snd_2874_);
lean_dec(v_snd_2874_);
lean_ctor_set_float(v_data_2889_, sizeof(void*)*3 + 8, v___x_2891_);
lean_ctor_set_uint8(v_data_2889_, sizeof(void*)*3 + 16, v_collapsed_2860_);
v_data_2878_ = v_data_2889_;
goto v___jp_2877_;
}
}
v___jp_2892_:
{
if (v_clsEnabled_2863_ == 0)
{
if (v___y_2893_ == 0)
{
lean_object* v_modifyTraceState_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
lean_dec(v___x_2882_);
lean_dec(v_snd_2874_);
lean_dec(v_fst_2873_);
lean_dec(v_fst_2872_);
lean_dec_ref(v_msg_2866_);
lean_dec(v_ref_2865_);
lean_dec_ref(v_oldTraces_2864_);
lean_dec_ref(v_tag_2861_);
lean_dec(v_cls_2859_);
lean_dec_ref(v_inst_2858_);
lean_dec(v_inst_2856_);
lean_dec_ref(v_inst_2855_);
lean_dec_ref(v_inst_2853_);
v_modifyTraceState_2894_ = lean_ctor_get(v_inst_2854_, 0);
lean_inc(v_modifyTraceState_2894_);
lean_dec_ref(v_inst_2854_);
v___x_2895_ = lean_apply_1(v_modifyTraceState_2894_, v___f_2875_);
v___x_2896_ = lean_apply_4(v_toBind_2869_, lean_box(0), lean_box(0), v___x_2895_, v___f_2876_);
return v___x_2896_;
}
else
{
lean_dec_ref(v___f_2875_);
goto v___jp_2883_;
}
}
else
{
lean_dec_ref(v___f_2875_);
goto v___jp_2883_;
}
}
v___jp_2897_:
{
double v___x_2899_; double v___x_2900_; double v___x_2901_; uint8_t v___x_2902_; 
v___x_2899_ = lean_unbox_float(v_snd_2874_);
v___x_2900_ = lean_unbox_float(v_fst_2873_);
v___x_2901_ = lean_float_sub(v___x_2899_, v___x_2900_);
v___x_2902_ = lean_float_decLt(v___y_2898_, v___x_2901_);
v___y_2893_ = v___x_2902_;
goto v___jp_2892_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg___boxed(lean_object* v_inst_2917_, lean_object* v_inst_2918_, lean_object* v_inst_2919_, lean_object* v_inst_2920_, lean_object* v_always_2921_, lean_object* v_inst_2922_, lean_object* v_cls_2923_, lean_object* v_collapsed_2924_, lean_object* v_tag_2925_, lean_object* v_opts_2926_, lean_object* v_clsEnabled_2927_, lean_object* v_oldTraces_2928_, lean_object* v_ref_2929_, lean_object* v_msg_2930_, lean_object* v_resStartStop_2931_){
_start:
{
uint8_t v_collapsed_boxed_2932_; uint8_t v_clsEnabled_boxed_2933_; lean_object* v_res_2934_; 
v_collapsed_boxed_2932_ = lean_unbox(v_collapsed_2924_);
v_clsEnabled_boxed_2933_ = lean_unbox(v_clsEnabled_2927_);
v_res_2934_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2917_, v_inst_2918_, v_inst_2919_, v_inst_2920_, v_always_2921_, v_inst_2922_, v_cls_2923_, v_collapsed_boxed_2932_, v_tag_2925_, v_opts_2926_, v_clsEnabled_boxed_2933_, v_oldTraces_2928_, v_ref_2929_, v_msg_2930_, v_resStartStop_2931_);
lean_dec_ref(v_opts_2926_);
return v_res_2934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(lean_object* v_00_u03b1_2935_, lean_object* v_m_2936_, lean_object* v_inst_2937_, lean_object* v_inst_2938_, lean_object* v_00_u03b5_2939_, lean_object* v_inst_2940_, lean_object* v_inst_2941_, lean_object* v_always_2942_, lean_object* v_inst_2943_, lean_object* v_cls_2944_, uint8_t v_collapsed_2945_, lean_object* v_tag_2946_, lean_object* v_opts_2947_, uint8_t v_clsEnabled_2948_, lean_object* v_oldTraces_2949_, lean_object* v_ref_2950_, lean_object* v_msg_2951_, lean_object* v_resStartStop_2952_){
_start:
{
lean_object* v___x_2953_; 
v___x_2953_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2937_, v_inst_2938_, v_inst_2940_, v_inst_2941_, v_always_2942_, v_inst_2943_, v_cls_2944_, v_collapsed_2945_, v_tag_2946_, v_opts_2947_, v_clsEnabled_2948_, v_oldTraces_2949_, v_ref_2950_, v_msg_2951_, v_resStartStop_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___boxed(lean_object** _args){
lean_object* v_00_u03b1_2954_ = _args[0];
lean_object* v_m_2955_ = _args[1];
lean_object* v_inst_2956_ = _args[2];
lean_object* v_inst_2957_ = _args[3];
lean_object* v_00_u03b5_2958_ = _args[4];
lean_object* v_inst_2959_ = _args[5];
lean_object* v_inst_2960_ = _args[6];
lean_object* v_always_2961_ = _args[7];
lean_object* v_inst_2962_ = _args[8];
lean_object* v_cls_2963_ = _args[9];
lean_object* v_collapsed_2964_ = _args[10];
lean_object* v_tag_2965_ = _args[11];
lean_object* v_opts_2966_ = _args[12];
lean_object* v_clsEnabled_2967_ = _args[13];
lean_object* v_oldTraces_2968_ = _args[14];
lean_object* v_ref_2969_ = _args[15];
lean_object* v_msg_2970_ = _args[16];
lean_object* v_resStartStop_2971_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_2972_; uint8_t v_clsEnabled_boxed_2973_; lean_object* v_res_2974_; 
v_collapsed_boxed_2972_ = lean_unbox(v_collapsed_2964_);
v_clsEnabled_boxed_2973_ = lean_unbox(v_clsEnabled_2967_);
v_res_2974_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback(v_00_u03b1_2954_, v_m_2955_, v_inst_2956_, v_inst_2957_, v_00_u03b5_2958_, v_inst_2959_, v_inst_2960_, v_always_2961_, v_inst_2962_, v_cls_2963_, v_collapsed_boxed_2972_, v_tag_2965_, v_opts_2966_, v_clsEnabled_boxed_2973_, v_oldTraces_2968_, v_ref_2969_, v_msg_2970_, v_resStartStop_2971_);
lean_dec_ref(v_opts_2966_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__0(lean_object* v_inst_2975_, lean_object* v_____do__lift_2976_){
_start:
{
lean_object* v___x_2977_; 
v___x_2977_ = lean_apply_1(v_inst_2975_, v_____do__lift_2976_);
return v___x_2977_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1(lean_object* v_inst_2978_, lean_object* v_inst_2979_, lean_object* v_inst_2980_, lean_object* v_inst_2981_, lean_object* v_always_2982_, lean_object* v_inst_2983_, lean_object* v_cls_2984_, uint8_t v_collapsed_2985_, lean_object* v_tag_2986_, lean_object* v_opts_2987_, uint8_t v_clsEnabled_2988_, lean_object* v_oldTraces_2989_, lean_object* v_ref_2990_, lean_object* v_msg_2991_, lean_object* v_resStartStop_2992_){
_start:
{
lean_object* v___x_2993_; 
v___x_2993_ = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___redArg(v_inst_2978_, v_inst_2979_, v_inst_2980_, v_inst_2981_, v_always_2982_, v_inst_2983_, v_cls_2984_, v_collapsed_2985_, v_tag_2986_, v_opts_2987_, v_clsEnabled_2988_, v_oldTraces_2989_, v_ref_2990_, v_msg_2991_, v_resStartStop_2992_);
return v___x_2993_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__1___boxed(lean_object* v_inst_2994_, lean_object* v_inst_2995_, lean_object* v_inst_2996_, lean_object* v_inst_2997_, lean_object* v_always_2998_, lean_object* v_inst_2999_, lean_object* v_cls_3000_, lean_object* v_collapsed_3001_, lean_object* v_tag_3002_, lean_object* v_opts_3003_, lean_object* v_clsEnabled_3004_, lean_object* v_oldTraces_3005_, lean_object* v_ref_3006_, lean_object* v_msg_3007_, lean_object* v_resStartStop_3008_){
_start:
{
uint8_t v_collapsed_boxed_3009_; uint8_t v_clsEnabled_boxed_3010_; lean_object* v_res_3011_; 
v_collapsed_boxed_3009_ = lean_unbox(v_collapsed_3001_);
v_clsEnabled_boxed_3010_ = lean_unbox(v_clsEnabled_3004_);
v_res_3011_ = l_Lean_withTraceNodeBefore___redArg___lam__1(v_inst_2994_, v_inst_2995_, v_inst_2996_, v_inst_2997_, v_always_2998_, v_inst_2999_, v_cls_3000_, v_collapsed_boxed_3009_, v_tag_3002_, v_opts_3003_, v_clsEnabled_boxed_3010_, v_oldTraces_3005_, v_ref_3006_, v_msg_3007_, v_resStartStop_3008_);
lean_dec_ref(v_opts_3003_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10(lean_object* v_always_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_inst_3015_, lean_object* v_inst_3016_, lean_object* v_inst_3017_, lean_object* v_cls_3018_, uint8_t v_collapsed_3019_, lean_object* v_tag_3020_, lean_object* v_opts_3021_, uint8_t v_clsEnabled_3022_, lean_object* v_oldTraces_3023_, lean_object* v_ref_3024_, lean_object* v_toPure_3025_, lean_object* v_toBind_3026_, lean_object* v_k_3027_, lean_object* v___x_3028_, lean_object* v_inst_3029_, lean_object* v_msg_3030_){
_start:
{
lean_object* v_tryCatch_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___f_3034_; lean_object* v___f_3035_; lean_object* v___f_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; uint8_t v___x_3041_; 
v_tryCatch_3031_ = lean_ctor_get(v_always_3012_, 1);
lean_inc(v_tryCatch_3031_);
v___x_3032_ = lean_box(v_collapsed_3019_);
v___x_3033_ = lean_box(v_clsEnabled_3022_);
lean_inc_ref(v_opts_3021_);
v___f_3034_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__1___boxed), 15, 14);
lean_closure_set(v___f_3034_, 0, v_inst_3013_);
lean_closure_set(v___f_3034_, 1, v_inst_3014_);
lean_closure_set(v___f_3034_, 2, v_inst_3015_);
lean_closure_set(v___f_3034_, 3, v_inst_3016_);
lean_closure_set(v___f_3034_, 4, v_always_3012_);
lean_closure_set(v___f_3034_, 5, v_inst_3017_);
lean_closure_set(v___f_3034_, 6, v_cls_3018_);
lean_closure_set(v___f_3034_, 7, v___x_3032_);
lean_closure_set(v___f_3034_, 8, v_tag_3020_);
lean_closure_set(v___f_3034_, 9, v_opts_3021_);
lean_closure_set(v___f_3034_, 10, v___x_3033_);
lean_closure_set(v___f_3034_, 11, v_oldTraces_3023_);
lean_closure_set(v___f_3034_, 12, v_ref_3024_);
lean_closure_set(v___f_3034_, 13, v_msg_3030_);
lean_inc_n(v_toPure_3025_, 2);
v___f_3035_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3035_, 0, v_toPure_3025_);
v___f_3036_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3036_, 0, v_toPure_3025_);
lean_inc(v_toBind_3026_);
v___x_3037_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v_k_3027_, v___f_3036_);
v___x_3038_ = lean_apply_3(v_tryCatch_3031_, lean_box(0), v___x_3037_, v___f_3035_);
v___x_3039_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3040_ = l_Lean_Option_get___redArg(v___x_3028_, v_opts_3021_, v___x_3039_);
lean_dec_ref(v_opts_3021_);
v___x_3041_ = lean_unbox(v___x_3040_);
lean_dec(v___x_3040_);
if (v___x_3041_ == 0)
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___f_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3042_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__0));
v___x_3043_ = lean_apply_2(v_inst_3029_, lean_box(0), v___x_3042_);
lean_inc(v___x_3043_);
lean_inc_n(v_toBind_3026_, 2);
v___f_3044_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__5), 5, 4);
lean_closure_set(v___f_3044_, 0, v_toPure_3025_);
lean_closure_set(v___f_3044_, 1, v_toBind_3026_);
lean_closure_set(v___f_3044_, 2, v___x_3043_);
lean_closure_set(v___f_3044_, 3, v___x_3038_);
v___x_3045_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v___x_3043_, v___f_3044_);
v___x_3046_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v___x_3045_, v___f_3034_);
return v___x_3046_;
}
else
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___f_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; 
v___x_3047_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withStartStop___redArg___closed__1));
v___x_3048_ = lean_apply_2(v_inst_3029_, lean_box(0), v___x_3047_);
lean_inc(v___x_3048_);
lean_inc_n(v_toBind_3026_, 2);
v___f_3049_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__8), 5, 4);
lean_closure_set(v___f_3049_, 0, v_toPure_3025_);
lean_closure_set(v___f_3049_, 1, v_toBind_3026_);
lean_closure_set(v___f_3049_, 2, v___x_3048_);
lean_closure_set(v___f_3049_, 3, v___x_3038_);
v___x_3050_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v___x_3048_, v___f_3049_);
v___x_3051_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v___x_3050_, v___f_3034_);
return v___x_3051_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_always_3052_ = _args[0];
lean_object* v_inst_3053_ = _args[1];
lean_object* v_inst_3054_ = _args[2];
lean_object* v_inst_3055_ = _args[3];
lean_object* v_inst_3056_ = _args[4];
lean_object* v_inst_3057_ = _args[5];
lean_object* v_cls_3058_ = _args[6];
lean_object* v_collapsed_3059_ = _args[7];
lean_object* v_tag_3060_ = _args[8];
lean_object* v_opts_3061_ = _args[9];
lean_object* v_clsEnabled_3062_ = _args[10];
lean_object* v_oldTraces_3063_ = _args[11];
lean_object* v_ref_3064_ = _args[12];
lean_object* v_toPure_3065_ = _args[13];
lean_object* v_toBind_3066_ = _args[14];
lean_object* v_k_3067_ = _args[15];
lean_object* v___x_3068_ = _args[16];
lean_object* v_inst_3069_ = _args[17];
lean_object* v_msg_3070_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_3071_; uint8_t v_clsEnabled_boxed_3072_; lean_object* v_res_3073_; 
v_collapsed_boxed_3071_ = lean_unbox(v_collapsed_3059_);
v_clsEnabled_boxed_3072_ = lean_unbox(v_clsEnabled_3062_);
v_res_3073_ = l_Lean_withTraceNodeBefore___redArg___lam__10(v_always_3052_, v_inst_3053_, v_inst_3054_, v_inst_3055_, v_inst_3056_, v_inst_3057_, v_cls_3058_, v_collapsed_boxed_3071_, v_tag_3060_, v_opts_3061_, v_clsEnabled_boxed_3072_, v_oldTraces_3063_, v_ref_3064_, v_toPure_3065_, v_toBind_3066_, v_k_3067_, v___x_3068_, v_inst_3069_, v_msg_3070_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3(lean_object* v_always_3074_, lean_object* v_inst_3075_, lean_object* v_inst_3076_, lean_object* v_inst_3077_, lean_object* v_inst_3078_, lean_object* v_inst_3079_, lean_object* v_cls_3080_, uint8_t v_collapsed_3081_, lean_object* v_tag_3082_, lean_object* v_opts_3083_, uint8_t v_clsEnabled_3084_, lean_object* v_oldTraces_3085_, lean_object* v_toPure_3086_, lean_object* v_toBind_3087_, lean_object* v_k_3088_, lean_object* v___x_3089_, lean_object* v_inst_3090_, lean_object* v_msg_3091_, lean_object* v___f_3092_, lean_object* v_withRef_3093_, lean_object* v_getRef_3094_, lean_object* v_ref_3095_){
_start:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___f_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___f_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3096_ = lean_box(v_collapsed_3081_);
v___x_3097_ = lean_box(v_clsEnabled_3084_);
lean_inc_n(v_toBind_3087_, 3);
lean_inc(v_ref_3095_);
v___f_3098_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__10___boxed), 19, 18);
lean_closure_set(v___f_3098_, 0, v_always_3074_);
lean_closure_set(v___f_3098_, 1, v_inst_3075_);
lean_closure_set(v___f_3098_, 2, v_inst_3076_);
lean_closure_set(v___f_3098_, 3, v_inst_3077_);
lean_closure_set(v___f_3098_, 4, v_inst_3078_);
lean_closure_set(v___f_3098_, 5, v_inst_3079_);
lean_closure_set(v___f_3098_, 6, v_cls_3080_);
lean_closure_set(v___f_3098_, 7, v___x_3096_);
lean_closure_set(v___f_3098_, 8, v_tag_3082_);
lean_closure_set(v___f_3098_, 9, v_opts_3083_);
lean_closure_set(v___f_3098_, 10, v___x_3097_);
lean_closure_set(v___f_3098_, 11, v_oldTraces_3085_);
lean_closure_set(v___f_3098_, 12, v_ref_3095_);
lean_closure_set(v___f_3098_, 13, v_toPure_3086_);
lean_closure_set(v___f_3098_, 14, v_toBind_3087_);
lean_closure_set(v___f_3098_, 15, v_k_3088_);
lean_closure_set(v___f_3098_, 16, v___x_3089_);
lean_closure_set(v___f_3098_, 17, v_inst_3090_);
v___x_3099_ = lean_box(0);
v___x_3100_ = lean_apply_1(v_msg_3091_, v___x_3099_);
v___x_3101_ = lean_apply_4(v_toBind_3087_, lean_box(0), lean_box(0), v___x_3100_, v___f_3092_);
v___f_3102_ = lean_alloc_closure((void*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3102_, 0, v_ref_3095_);
lean_closure_set(v___f_3102_, 1, v_withRef_3093_);
lean_closure_set(v___f_3102_, 2, v___x_3101_);
v___x_3103_ = lean_apply_4(v_toBind_3087_, lean_box(0), lean_box(0), v_getRef_3094_, v___f_3102_);
v___x_3104_ = lean_apply_4(v_toBind_3087_, lean_box(0), lean_box(0), v___x_3103_, v___f_3098_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_always_3105_ = _args[0];
lean_object* v_inst_3106_ = _args[1];
lean_object* v_inst_3107_ = _args[2];
lean_object* v_inst_3108_ = _args[3];
lean_object* v_inst_3109_ = _args[4];
lean_object* v_inst_3110_ = _args[5];
lean_object* v_cls_3111_ = _args[6];
lean_object* v_collapsed_3112_ = _args[7];
lean_object* v_tag_3113_ = _args[8];
lean_object* v_opts_3114_ = _args[9];
lean_object* v_clsEnabled_3115_ = _args[10];
lean_object* v_oldTraces_3116_ = _args[11];
lean_object* v_toPure_3117_ = _args[12];
lean_object* v_toBind_3118_ = _args[13];
lean_object* v_k_3119_ = _args[14];
lean_object* v___x_3120_ = _args[15];
lean_object* v_inst_3121_ = _args[16];
lean_object* v_msg_3122_ = _args[17];
lean_object* v___f_3123_ = _args[18];
lean_object* v_withRef_3124_ = _args[19];
lean_object* v_getRef_3125_ = _args[20];
lean_object* v_ref_3126_ = _args[21];
_start:
{
uint8_t v_collapsed_boxed_3127_; uint8_t v_clsEnabled_boxed_3128_; lean_object* v_res_3129_; 
v_collapsed_boxed_3127_ = lean_unbox(v_collapsed_3112_);
v_clsEnabled_boxed_3128_ = lean_unbox(v_clsEnabled_3115_);
v_res_3129_ = l_Lean_withTraceNodeBefore___redArg___lam__3(v_always_3105_, v_inst_3106_, v_inst_3107_, v_inst_3108_, v_inst_3109_, v_inst_3110_, v_cls_3111_, v_collapsed_boxed_3127_, v_tag_3113_, v_opts_3114_, v_clsEnabled_boxed_3128_, v_oldTraces_3116_, v_toPure_3117_, v_toBind_3118_, v_k_3119_, v___x_3120_, v_inst_3121_, v_msg_3122_, v___f_3123_, v_withRef_3124_, v_getRef_3125_, v_ref_3126_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2(lean_object* v_inst_3130_, lean_object* v_always_3131_, lean_object* v_inst_3132_, lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_inst_3135_, lean_object* v_cls_3136_, uint8_t v_collapsed_3137_, lean_object* v_tag_3138_, lean_object* v_opts_3139_, uint8_t v_clsEnabled_3140_, lean_object* v_toPure_3141_, lean_object* v_toBind_3142_, lean_object* v_k_3143_, lean_object* v___x_3144_, lean_object* v_inst_3145_, lean_object* v_msg_3146_, lean_object* v___f_3147_, lean_object* v_oldTraces_3148_){
_start:
{
lean_object* v_getRef_3149_; lean_object* v_withRef_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___f_3153_; lean_object* v___x_3154_; 
v_getRef_3149_ = lean_ctor_get(v_inst_3130_, 0);
lean_inc_n(v_getRef_3149_, 2);
v_withRef_3150_ = lean_ctor_get(v_inst_3130_, 1);
lean_inc(v_withRef_3150_);
v___x_3151_ = lean_box(v_collapsed_3137_);
v___x_3152_ = lean_box(v_clsEnabled_3140_);
lean_inc(v_toBind_3142_);
v___f_3153_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__3___boxed), 22, 21);
lean_closure_set(v___f_3153_, 0, v_always_3131_);
lean_closure_set(v___f_3153_, 1, v_inst_3132_);
lean_closure_set(v___f_3153_, 2, v_inst_3133_);
lean_closure_set(v___f_3153_, 3, v_inst_3130_);
lean_closure_set(v___f_3153_, 4, v_inst_3134_);
lean_closure_set(v___f_3153_, 5, v_inst_3135_);
lean_closure_set(v___f_3153_, 6, v_cls_3136_);
lean_closure_set(v___f_3153_, 7, v___x_3151_);
lean_closure_set(v___f_3153_, 8, v_tag_3138_);
lean_closure_set(v___f_3153_, 9, v_opts_3139_);
lean_closure_set(v___f_3153_, 10, v___x_3152_);
lean_closure_set(v___f_3153_, 11, v_oldTraces_3148_);
lean_closure_set(v___f_3153_, 12, v_toPure_3141_);
lean_closure_set(v___f_3153_, 13, v_toBind_3142_);
lean_closure_set(v___f_3153_, 14, v_k_3143_);
lean_closure_set(v___f_3153_, 15, v___x_3144_);
lean_closure_set(v___f_3153_, 16, v_inst_3145_);
lean_closure_set(v___f_3153_, 17, v_msg_3146_);
lean_closure_set(v___f_3153_, 18, v___f_3147_);
lean_closure_set(v___f_3153_, 19, v_withRef_3150_);
lean_closure_set(v___f_3153_, 20, v_getRef_3149_);
v___x_3154_ = lean_apply_4(v_toBind_3142_, lean_box(0), lean_box(0), v_getRef_3149_, v___f_3153_);
return v___x_3154_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__2___boxed(lean_object** _args){
lean_object* v_inst_3155_ = _args[0];
lean_object* v_always_3156_ = _args[1];
lean_object* v_inst_3157_ = _args[2];
lean_object* v_inst_3158_ = _args[3];
lean_object* v_inst_3159_ = _args[4];
lean_object* v_inst_3160_ = _args[5];
lean_object* v_cls_3161_ = _args[6];
lean_object* v_collapsed_3162_ = _args[7];
lean_object* v_tag_3163_ = _args[8];
lean_object* v_opts_3164_ = _args[9];
lean_object* v_clsEnabled_3165_ = _args[10];
lean_object* v_toPure_3166_ = _args[11];
lean_object* v_toBind_3167_ = _args[12];
lean_object* v_k_3168_ = _args[13];
lean_object* v___x_3169_ = _args[14];
lean_object* v_inst_3170_ = _args[15];
lean_object* v_msg_3171_ = _args[16];
lean_object* v___f_3172_ = _args[17];
lean_object* v_oldTraces_3173_ = _args[18];
_start:
{
uint8_t v_collapsed_boxed_3174_; uint8_t v_clsEnabled_boxed_3175_; lean_object* v_res_3176_; 
v_collapsed_boxed_3174_ = lean_unbox(v_collapsed_3162_);
v_clsEnabled_boxed_3175_ = lean_unbox(v_clsEnabled_3165_);
v_res_3176_ = l_Lean_withTraceNodeBefore___redArg___lam__2(v_inst_3155_, v_always_3156_, v_inst_3157_, v_inst_3158_, v_inst_3159_, v_inst_3160_, v_cls_3161_, v_collapsed_boxed_3174_, v_tag_3163_, v_opts_3164_, v_clsEnabled_boxed_3175_, v_toPure_3166_, v_toBind_3167_, v_k_3168_, v___x_3169_, v_inst_3170_, v_msg_3171_, v___f_3172_, v_oldTraces_3173_);
return v_res_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4(lean_object* v_inst_3177_, lean_object* v_always_3178_, lean_object* v_inst_3179_, lean_object* v_inst_3180_, lean_object* v_inst_3181_, lean_object* v_inst_3182_, lean_object* v_cls_3183_, uint8_t v_collapsed_3184_, lean_object* v_tag_3185_, lean_object* v_opts_3186_, lean_object* v_toPure_3187_, lean_object* v_toBind_3188_, lean_object* v_k_3189_, lean_object* v___x_3190_, lean_object* v_inst_3191_, lean_object* v_msg_3192_, lean_object* v___f_3193_, uint8_t v_clsEnabled_3194_){
_start:
{
lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___f_3197_; 
v___x_3195_ = lean_box(v_collapsed_3184_);
v___x_3196_ = lean_box(v_clsEnabled_3194_);
lean_inc_ref(v___x_3190_);
lean_inc(v_k_3189_);
lean_inc(v_toBind_3188_);
lean_inc_ref(v_opts_3186_);
lean_inc_ref(v_inst_3180_);
lean_inc_ref(v_inst_3179_);
v___f_3197_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__2___boxed), 19, 18);
lean_closure_set(v___f_3197_, 0, v_inst_3177_);
lean_closure_set(v___f_3197_, 1, v_always_3178_);
lean_closure_set(v___f_3197_, 2, v_inst_3179_);
lean_closure_set(v___f_3197_, 3, v_inst_3180_);
lean_closure_set(v___f_3197_, 4, v_inst_3181_);
lean_closure_set(v___f_3197_, 5, v_inst_3182_);
lean_closure_set(v___f_3197_, 6, v_cls_3183_);
lean_closure_set(v___f_3197_, 7, v___x_3195_);
lean_closure_set(v___f_3197_, 8, v_tag_3185_);
lean_closure_set(v___f_3197_, 9, v_opts_3186_);
lean_closure_set(v___f_3197_, 10, v___x_3196_);
lean_closure_set(v___f_3197_, 11, v_toPure_3187_);
lean_closure_set(v___f_3197_, 12, v_toBind_3188_);
lean_closure_set(v___f_3197_, 13, v_k_3189_);
lean_closure_set(v___f_3197_, 14, v___x_3190_);
lean_closure_set(v___f_3197_, 15, v_inst_3191_);
lean_closure_set(v___f_3197_, 16, v_msg_3192_);
lean_closure_set(v___f_3197_, 17, v___f_3193_);
if (v_clsEnabled_3194_ == 0)
{
lean_object* v___x_3201_; lean_object* v___x_3202_; uint8_t v___x_3203_; 
v___x_3201_ = l_Lean_trace_profiler;
v___x_3202_ = l_Lean_Option_get___redArg(v___x_3190_, v_opts_3186_, v___x_3201_);
lean_dec_ref(v_opts_3186_);
v___x_3203_ = lean_unbox(v___x_3202_);
lean_dec(v___x_3202_);
if (v___x_3203_ == 0)
{
lean_dec_ref(v___f_3197_);
lean_dec(v_toBind_3188_);
lean_dec_ref(v_inst_3180_);
lean_dec_ref(v_inst_3179_);
return v_k_3189_;
}
else
{
lean_dec(v_k_3189_);
goto v___jp_3198_;
}
}
else
{
lean_dec_ref(v___x_3190_);
lean_dec(v_k_3189_);
lean_dec_ref(v_opts_3186_);
goto v___jp_3198_;
}
v___jp_3198_:
{
lean_object* v___x_3199_; lean_object* v___x_3200_; 
v___x_3199_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_3179_, v_inst_3180_);
v___x_3200_ = lean_apply_4(v_toBind_3188_, lean_box(0), lean_box(0), v___x_3199_, v___f_3197_);
return v___x_3200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_inst_3204_ = _args[0];
lean_object* v_always_3205_ = _args[1];
lean_object* v_inst_3206_ = _args[2];
lean_object* v_inst_3207_ = _args[3];
lean_object* v_inst_3208_ = _args[4];
lean_object* v_inst_3209_ = _args[5];
lean_object* v_cls_3210_ = _args[6];
lean_object* v_collapsed_3211_ = _args[7];
lean_object* v_tag_3212_ = _args[8];
lean_object* v_opts_3213_ = _args[9];
lean_object* v_toPure_3214_ = _args[10];
lean_object* v_toBind_3215_ = _args[11];
lean_object* v_k_3216_ = _args[12];
lean_object* v___x_3217_ = _args[13];
lean_object* v_inst_3218_ = _args[14];
lean_object* v_msg_3219_ = _args[15];
lean_object* v___f_3220_ = _args[16];
lean_object* v_clsEnabled_3221_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_3222_; uint8_t v_clsEnabled_boxed_3223_; lean_object* v_res_3224_; 
v_collapsed_boxed_3222_ = lean_unbox(v_collapsed_3211_);
v_clsEnabled_boxed_3223_ = lean_unbox(v_clsEnabled_3221_);
v_res_3224_ = l_Lean_withTraceNodeBefore___redArg___lam__4(v_inst_3204_, v_always_3205_, v_inst_3206_, v_inst_3207_, v_inst_3208_, v_inst_3209_, v_cls_3210_, v_collapsed_boxed_3222_, v_tag_3212_, v_opts_3213_, v_toPure_3214_, v_toBind_3215_, v_k_3216_, v___x_3217_, v_inst_3218_, v_msg_3219_, v___f_3220_, v_clsEnabled_boxed_3223_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7(lean_object* v_k_3225_, lean_object* v_inst_3226_, lean_object* v_toApplicative_3227_, lean_object* v_inst_3228_, lean_object* v_always_3229_, lean_object* v_inst_3230_, lean_object* v_inst_3231_, lean_object* v_inst_3232_, lean_object* v_cls_3233_, uint8_t v_collapsed_3234_, lean_object* v_tag_3235_, lean_object* v_toBind_3236_, lean_object* v___x_3237_, lean_object* v_inst_3238_, lean_object* v_msg_3239_, lean_object* v___f_3240_, lean_object* v_getOptionsUnrestricted_3241_, lean_object* v_opts_3242_){
_start:
{
uint8_t v_hasTrace_3243_; 
v_hasTrace_3243_ = lean_ctor_get_uint8(v_opts_3242_, sizeof(void*)*1);
if (v_hasTrace_3243_ == 0)
{
lean_dec_ref(v_opts_3242_);
lean_dec(v_getOptionsUnrestricted_3241_);
lean_dec(v___f_3240_);
lean_dec(v_msg_3239_);
lean_dec(v_inst_3238_);
lean_dec_ref(v___x_3237_);
lean_dec(v_toBind_3236_);
lean_dec_ref(v_tag_3235_);
lean_dec(v_cls_3233_);
lean_dec_ref(v_inst_3232_);
lean_dec(v_inst_3231_);
lean_dec_ref(v_inst_3230_);
lean_dec_ref(v_always_3229_);
lean_dec_ref(v_inst_3228_);
lean_dec_ref(v_toApplicative_3227_);
lean_dec_ref(v_inst_3226_);
return v_k_3225_;
}
else
{
lean_object* v_getInheritedTraceOptions_3244_; lean_object* v_toPure_3245_; lean_object* v___x_3246_; lean_object* v___f_3247_; lean_object* v___f_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; 
v_getInheritedTraceOptions_3244_ = lean_ctor_get(v_inst_3226_, 2);
lean_inc(v_getInheritedTraceOptions_3244_);
v_toPure_3245_ = lean_ctor_get(v_toApplicative_3227_, 1);
lean_inc_n(v_toPure_3245_, 2);
lean_dec_ref(v_toApplicative_3227_);
v___x_3246_ = lean_box(v_collapsed_3234_);
lean_inc_n(v_toBind_3236_, 3);
lean_inc(v_cls_3233_);
v___f_3247_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__4___boxed), 18, 17);
lean_closure_set(v___f_3247_, 0, v_inst_3228_);
lean_closure_set(v___f_3247_, 1, v_always_3229_);
lean_closure_set(v___f_3247_, 2, v_inst_3230_);
lean_closure_set(v___f_3247_, 3, v_inst_3226_);
lean_closure_set(v___f_3247_, 4, v_inst_3231_);
lean_closure_set(v___f_3247_, 5, v_inst_3232_);
lean_closure_set(v___f_3247_, 6, v_cls_3233_);
lean_closure_set(v___f_3247_, 7, v___x_3246_);
lean_closure_set(v___f_3247_, 8, v_tag_3235_);
lean_closure_set(v___f_3247_, 9, v_opts_3242_);
lean_closure_set(v___f_3247_, 10, v_toPure_3245_);
lean_closure_set(v___f_3247_, 11, v_toBind_3236_);
lean_closure_set(v___f_3247_, 12, v_k_3225_);
lean_closure_set(v___f_3247_, 13, v___x_3237_);
lean_closure_set(v___f_3247_, 14, v_inst_3238_);
lean_closure_set(v___f_3247_, 15, v_msg_3239_);
lean_closure_set(v___f_3247_, 16, v___f_3240_);
v___f_3248_ = lean_alloc_closure((void*)(l_Lean_withTraceNode___redArg___lam__12), 5, 4);
lean_closure_set(v___f_3248_, 0, v_toPure_3245_);
lean_closure_set(v___f_3248_, 1, v_cls_3233_);
lean_closure_set(v___f_3248_, 2, v_toBind_3236_);
lean_closure_set(v___f_3248_, 3, v_getOptionsUnrestricted_3241_);
v___x_3249_ = lean_apply_4(v_toBind_3236_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3244_, v___f_3248_);
v___x_3250_ = lean_apply_4(v_toBind_3236_, lean_box(0), lean_box(0), v___x_3249_, v___f_3247_);
return v___x_3250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___lam__7___boxed(lean_object** _args){
lean_object* v_k_3251_ = _args[0];
lean_object* v_inst_3252_ = _args[1];
lean_object* v_toApplicative_3253_ = _args[2];
lean_object* v_inst_3254_ = _args[3];
lean_object* v_always_3255_ = _args[4];
lean_object* v_inst_3256_ = _args[5];
lean_object* v_inst_3257_ = _args[6];
lean_object* v_inst_3258_ = _args[7];
lean_object* v_cls_3259_ = _args[8];
lean_object* v_collapsed_3260_ = _args[9];
lean_object* v_tag_3261_ = _args[10];
lean_object* v_toBind_3262_ = _args[11];
lean_object* v___x_3263_ = _args[12];
lean_object* v_inst_3264_ = _args[13];
lean_object* v_msg_3265_ = _args[14];
lean_object* v___f_3266_ = _args[15];
lean_object* v_getOptionsUnrestricted_3267_ = _args[16];
lean_object* v_opts_3268_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_3269_; lean_object* v_res_3270_; 
v_collapsed_boxed_3269_ = lean_unbox(v_collapsed_3260_);
v_res_3270_ = l_Lean_withTraceNodeBefore___redArg___lam__7(v_k_3251_, v_inst_3252_, v_toApplicative_3253_, v_inst_3254_, v_always_3255_, v_inst_3256_, v_inst_3257_, v_inst_3258_, v_cls_3259_, v_collapsed_boxed_3269_, v_tag_3261_, v_toBind_3262_, v___x_3263_, v_inst_3264_, v_msg_3265_, v___f_3266_, v_getOptionsUnrestricted_3267_, v_opts_3268_);
return v_res_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg(lean_object* v_inst_3271_, lean_object* v_inst_3272_, lean_object* v_inst_3273_, lean_object* v_inst_3274_, lean_object* v_inst_3275_, lean_object* v_always_3276_, lean_object* v_inst_3277_, lean_object* v_inst_3278_, lean_object* v_cls_3279_, lean_object* v_msg_3280_, lean_object* v_k_3281_, uint8_t v_collapsed_3282_, lean_object* v_tag_3283_){
_start:
{
lean_object* v___x_3284_; lean_object* v_toApplicative_3285_; lean_object* v_toBind_3286_; lean_object* v_getOptionsUnrestricted_3287_; lean_object* v___f_3288_; lean_object* v___x_3289_; lean_object* v___f_3290_; lean_object* v___x_3291_; 
v___x_3284_ = l_Lean_KVMap_instValueBool;
v_toApplicative_3285_ = lean_ctor_get(v_inst_3271_, 0);
lean_inc_ref(v_toApplicative_3285_);
v_toBind_3286_ = lean_ctor_get(v_inst_3271_, 1);
lean_inc_n(v_toBind_3286_, 2);
v_getOptionsUnrestricted_3287_ = lean_ctor_get(v_inst_3275_, 1);
lean_inc_n(v_getOptionsUnrestricted_3287_, 2);
lean_dec_ref(v_inst_3275_);
lean_inc(v_inst_3274_);
v___f_3288_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3288_, 0, v_inst_3274_);
v___x_3289_ = lean_box(v_collapsed_3282_);
v___f_3290_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_3290_, 0, v_k_3281_);
lean_closure_set(v___f_3290_, 1, v_inst_3272_);
lean_closure_set(v___f_3290_, 2, v_toApplicative_3285_);
lean_closure_set(v___f_3290_, 3, v_inst_3273_);
lean_closure_set(v___f_3290_, 4, v_always_3276_);
lean_closure_set(v___f_3290_, 5, v_inst_3271_);
lean_closure_set(v___f_3290_, 6, v_inst_3274_);
lean_closure_set(v___f_3290_, 7, v_inst_3278_);
lean_closure_set(v___f_3290_, 8, v_cls_3279_);
lean_closure_set(v___f_3290_, 9, v___x_3289_);
lean_closure_set(v___f_3290_, 10, v_tag_3283_);
lean_closure_set(v___f_3290_, 11, v_toBind_3286_);
lean_closure_set(v___f_3290_, 12, v___x_3284_);
lean_closure_set(v___f_3290_, 13, v_inst_3277_);
lean_closure_set(v___f_3290_, 14, v_msg_3280_);
lean_closure_set(v___f_3290_, 15, v___f_3288_);
lean_closure_set(v___f_3290_, 16, v_getOptionsUnrestricted_3287_);
v___x_3291_ = lean_apply_4(v_toBind_3286_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3287_, v___f_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___redArg___boxed(lean_object* v_inst_3292_, lean_object* v_inst_3293_, lean_object* v_inst_3294_, lean_object* v_inst_3295_, lean_object* v_inst_3296_, lean_object* v_always_3297_, lean_object* v_inst_3298_, lean_object* v_inst_3299_, lean_object* v_cls_3300_, lean_object* v_msg_3301_, lean_object* v_k_3302_, lean_object* v_collapsed_3303_, lean_object* v_tag_3304_){
_start:
{
uint8_t v_collapsed_boxed_3305_; lean_object* v_res_3306_; 
v_collapsed_boxed_3305_ = lean_unbox(v_collapsed_3303_);
v_res_3306_ = l_Lean_withTraceNodeBefore___redArg(v_inst_3292_, v_inst_3293_, v_inst_3294_, v_inst_3295_, v_inst_3296_, v_always_3297_, v_inst_3298_, v_inst_3299_, v_cls_3300_, v_msg_3301_, v_k_3302_, v_collapsed_boxed_3305_, v_tag_3304_);
return v_res_3306_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore(lean_object* v_00_u03b1_3307_, lean_object* v_m_3308_, lean_object* v_inst_3309_, lean_object* v_inst_3310_, lean_object* v_00_u03b5_3311_, lean_object* v_inst_3312_, lean_object* v_inst_3313_, lean_object* v_inst_3314_, lean_object* v_always_3315_, lean_object* v_inst_3316_, lean_object* v_inst_3317_, lean_object* v_cls_3318_, lean_object* v_msg_3319_, lean_object* v_k_3320_, uint8_t v_collapsed_3321_, lean_object* v_tag_3322_){
_start:
{
lean_object* v___x_3323_; lean_object* v_toApplicative_3324_; lean_object* v_toBind_3325_; lean_object* v_getOptionsUnrestricted_3326_; lean_object* v___f_3327_; lean_object* v___x_3328_; lean_object* v___f_3329_; lean_object* v___x_3330_; 
v___x_3323_ = l_Lean_KVMap_instValueBool;
v_toApplicative_3324_ = lean_ctor_get(v_inst_3309_, 0);
lean_inc_ref(v_toApplicative_3324_);
v_toBind_3325_ = lean_ctor_get(v_inst_3309_, 1);
lean_inc_n(v_toBind_3325_, 2);
v_getOptionsUnrestricted_3326_ = lean_ctor_get(v_inst_3314_, 1);
lean_inc_n(v_getOptionsUnrestricted_3326_, 2);
lean_dec_ref(v_inst_3314_);
lean_inc(v_inst_3313_);
v___f_3327_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3327_, 0, v_inst_3313_);
v___x_3328_ = lean_box(v_collapsed_3321_);
v___f_3329_ = lean_alloc_closure((void*)(l_Lean_withTraceNodeBefore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_3329_, 0, v_k_3320_);
lean_closure_set(v___f_3329_, 1, v_inst_3310_);
lean_closure_set(v___f_3329_, 2, v_toApplicative_3324_);
lean_closure_set(v___f_3329_, 3, v_inst_3312_);
lean_closure_set(v___f_3329_, 4, v_always_3315_);
lean_closure_set(v___f_3329_, 5, v_inst_3309_);
lean_closure_set(v___f_3329_, 6, v_inst_3313_);
lean_closure_set(v___f_3329_, 7, v_inst_3317_);
lean_closure_set(v___f_3329_, 8, v_cls_3318_);
lean_closure_set(v___f_3329_, 9, v___x_3328_);
lean_closure_set(v___f_3329_, 10, v_tag_3322_);
lean_closure_set(v___f_3329_, 11, v_toBind_3325_);
lean_closure_set(v___f_3329_, 12, v___x_3323_);
lean_closure_set(v___f_3329_, 13, v_inst_3316_);
lean_closure_set(v___f_3329_, 14, v_msg_3319_);
lean_closure_set(v___f_3329_, 15, v___f_3327_);
lean_closure_set(v___f_3329_, 16, v_getOptionsUnrestricted_3326_);
v___x_3330_ = lean_apply_4(v_toBind_3325_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3326_, v___f_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_withTraceNodeBefore___boxed(lean_object* v_00_u03b1_3331_, lean_object* v_m_3332_, lean_object* v_inst_3333_, lean_object* v_inst_3334_, lean_object* v_00_u03b5_3335_, lean_object* v_inst_3336_, lean_object* v_inst_3337_, lean_object* v_inst_3338_, lean_object* v_always_3339_, lean_object* v_inst_3340_, lean_object* v_inst_3341_, lean_object* v_cls_3342_, lean_object* v_msg_3343_, lean_object* v_k_3344_, lean_object* v_collapsed_3345_, lean_object* v_tag_3346_){
_start:
{
uint8_t v_collapsed_boxed_3347_; lean_object* v_res_3348_; 
v_collapsed_boxed_3347_ = lean_unbox(v_collapsed_3345_);
v_res_3348_ = l_Lean_withTraceNodeBefore(v_00_u03b1_3331_, v_m_3332_, v_inst_3333_, v_inst_3334_, v_00_u03b5_3335_, v_inst_3336_, v_inst_3337_, v_inst_3338_, v_always_3339_, v_inst_3340_, v_inst_3341_, v_cls_3342_, v_msg_3343_, v_k_3344_, v_collapsed_boxed_3347_, v_tag_3346_);
return v_res_3348_;
}
}
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___redArg___lam__0(lean_object* v_x_3349_, lean_object* v_x_3350_){
_start:
{
lean_object* v_fst_3351_; lean_object* v_fst_3352_; lean_object* v_fst_3353_; lean_object* v_fst_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; uint8_t v___x_3357_; 
v_fst_3351_ = lean_ctor_get(v_x_3349_, 0);
v_fst_3352_ = lean_ctor_get(v_x_3350_, 0);
v_fst_3353_ = lean_ctor_get(v_fst_3351_, 0);
v_fst_3354_ = lean_ctor_get(v_fst_3352_, 0);
v___x_3355_ = lean_unsigned_to_nat(1u);
v___x_3356_ = lean_nat_add(v_fst_3353_, v___x_3355_);
v___x_3357_ = lean_nat_dec_le(v___x_3356_, v_fst_3354_);
lean_dec(v___x_3356_);
return v___x_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__0___boxed(lean_object* v_x_3358_, lean_object* v_x_3359_){
_start:
{
uint8_t v_res_3360_; lean_object* v_r_3361_; 
v_res_3360_ = l_Lean_addTraceAsMessages___redArg___lam__0(v_x_3358_, v_x_3359_);
lean_dec_ref(v_x_3359_);
lean_dec_ref(v_x_3358_);
v_r_3361_ = lean_box(v_res_3360_);
return v_r_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__1(lean_object* v_x1_3362_, lean_object* v_x2_3363_, lean_object* v_x3_3364_){
_start:
{
lean_object* v___x_3365_; lean_object* v___x_3366_; 
v___x_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3365_, 0, v_x2_3363_);
lean_ctor_set(v___x_3365_, 1, v_x3_3364_);
v___x_3366_ = lean_array_push(v_x1_3362_, v___x_3365_);
return v___x_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4(lean_object* v_____do__lift_3367_, lean_object* v___x_3368_, lean_object* v_fst_3369_, lean_object* v_snd_3370_, lean_object* v_logMessage_3371_, lean_object* v_toBind_3372_, lean_object* v___f_3373_, lean_object* v_____do__lift_3374_){
_start:
{
uint8_t v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3375_ = 0;
v___x_3376_ = l_Lean_Elab_mkMessageCore(v_____do__lift_3367_, v_____do__lift_3374_, v___x_3368_, v___x_3375_, v_fst_3369_, v_snd_3370_);
v___x_3377_ = lean_apply_1(v_logMessage_3371_, v___x_3376_);
v___x_3378_ = lean_apply_4(v_toBind_3372_, lean_box(0), lean_box(0), v___x_3377_, v___f_3373_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__4___boxed(lean_object* v_____do__lift_3379_, lean_object* v___x_3380_, lean_object* v_fst_3381_, lean_object* v_snd_3382_, lean_object* v_logMessage_3383_, lean_object* v_toBind_3384_, lean_object* v___f_3385_, lean_object* v_____do__lift_3386_){
_start:
{
lean_object* v_res_3387_; 
v_res_3387_ = l_Lean_addTraceAsMessages___redArg___lam__4(v_____do__lift_3379_, v___x_3380_, v_fst_3381_, v_snd_3382_, v_logMessage_3383_, v_toBind_3384_, v___f_3385_, v_____do__lift_3386_);
lean_dec(v_snd_3382_);
lean_dec(v_fst_3381_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__2(lean_object* v___x_3388_, lean_object* v_fst_3389_, lean_object* v_snd_3390_, lean_object* v_logMessage_3391_, lean_object* v_toBind_3392_, lean_object* v___f_3393_, lean_object* v_toMonadFileMap_3394_, lean_object* v_____do__lift_3395_){
_start:
{
lean_object* v___f_3396_; lean_object* v___x_3397_; 
lean_inc(v_toBind_3392_);
v___f_3396_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__4___boxed), 8, 7);
lean_closure_set(v___f_3396_, 0, v_____do__lift_3395_);
lean_closure_set(v___f_3396_, 1, v___x_3388_);
lean_closure_set(v___f_3396_, 2, v_fst_3389_);
lean_closure_set(v___f_3396_, 3, v_snd_3390_);
lean_closure_set(v___f_3396_, 4, v_logMessage_3391_);
lean_closure_set(v___f_3396_, 5, v_toBind_3392_);
lean_closure_set(v___f_3396_, 6, v___f_3393_);
v___x_3397_ = lean_apply_4(v_toBind_3392_, lean_box(0), lean_box(0), v_toMonadFileMap_3394_, v___f_3396_);
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3(lean_object* v___x_3398_, uint8_t v___x_3399_, lean_object* v_logMessage_3400_, lean_object* v_toBind_3401_, lean_object* v___f_3402_, lean_object* v_toMonadFileMap_3403_, lean_object* v_getFileName_3404_, lean_object* v_a_3405_, lean_object* v_x_3406_, lean_object* v___y_3407_){
_start:
{
lean_object* v_fst_3408_; lean_object* v_snd_3409_; lean_object* v_fst_3410_; lean_object* v_snd_3411_; lean_object* v___x_3413_; uint8_t v_isShared_3414_; uint8_t v_isSharedCheck_3428_; 
v_fst_3408_ = lean_ctor_get(v_a_3405_, 0);
lean_inc(v_fst_3408_);
v_snd_3409_ = lean_ctor_get(v_a_3405_, 1);
lean_inc(v_snd_3409_);
lean_dec_ref(v_a_3405_);
v_fst_3410_ = lean_ctor_get(v_fst_3408_, 0);
v_snd_3411_ = lean_ctor_get(v_fst_3408_, 1);
v_isSharedCheck_3428_ = !lean_is_exclusive(v_fst_3408_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3413_ = v_fst_3408_;
v_isShared_3414_ = v_isSharedCheck_3428_;
goto v_resetjp_3412_;
}
else
{
lean_inc(v_snd_3411_);
lean_inc(v_fst_3410_);
lean_dec(v_fst_3408_);
v___x_3413_ = lean_box(0);
v_isShared_3414_ = v_isSharedCheck_3428_;
goto v_resetjp_3412_;
}
v_resetjp_3412_:
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; double v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3424_; 
v___x_3415_ = ((lean_object*)(l_Lean_checkTraceOption___closed__1));
v___x_3416_ = lean_box(0);
v___x_3417_ = lean_box(0);
v___x_3418_ = lean_float_of_nat(v___x_3398_);
v___x_3419_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__1));
v___x_3420_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3420_, 0, v___x_3416_);
lean_ctor_set(v___x_3420_, 1, v___x_3417_);
lean_ctor_set(v___x_3420_, 2, v___x_3419_);
lean_ctor_set_float(v___x_3420_, sizeof(void*)*3, v___x_3418_);
lean_ctor_set_float(v___x_3420_, sizeof(void*)*3 + 8, v___x_3418_);
lean_ctor_set_uint8(v___x_3420_, sizeof(void*)*3 + 16, v___x_3399_);
v___x_3421_ = l_Lean_MessageData_nil;
v___x_3422_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3420_);
lean_ctor_set(v___x_3422_, 1, v___x_3421_);
lean_ctor_set(v___x_3422_, 2, v_snd_3409_);
if (v_isShared_3414_ == 0)
{
lean_ctor_set_tag(v___x_3413_, 8);
lean_ctor_set(v___x_3413_, 1, v___x_3422_);
lean_ctor_set(v___x_3413_, 0, v___x_3415_);
v___x_3424_ = v___x_3413_;
goto v_reusejp_3423_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v___x_3415_);
lean_ctor_set(v_reuseFailAlloc_3427_, 1, v___x_3422_);
v___x_3424_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3423_;
}
v_reusejp_3423_:
{
lean_object* v___f_3425_; lean_object* v___x_3426_; 
lean_inc(v_toBind_3401_);
v___f_3425_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__2), 8, 7);
lean_closure_set(v___f_3425_, 0, v___x_3424_);
lean_closure_set(v___f_3425_, 1, v_fst_3410_);
lean_closure_set(v___f_3425_, 2, v_snd_3411_);
lean_closure_set(v___f_3425_, 3, v_logMessage_3400_);
lean_closure_set(v___f_3425_, 4, v_toBind_3401_);
lean_closure_set(v___f_3425_, 5, v___f_3402_);
lean_closure_set(v___f_3425_, 6, v_toMonadFileMap_3403_);
v___x_3426_ = lean_apply_4(v_toBind_3401_, lean_box(0), lean_box(0), v_getFileName_3404_, v___f_3425_);
return v___x_3426_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__3___boxed(lean_object* v___x_3429_, lean_object* v___x_3430_, lean_object* v_logMessage_3431_, lean_object* v_toBind_3432_, lean_object* v___f_3433_, lean_object* v_toMonadFileMap_3434_, lean_object* v_getFileName_3435_, lean_object* v_a_3436_, lean_object* v_x_3437_, lean_object* v___y_3438_){
_start:
{
uint8_t v___x_904__boxed_3439_; lean_object* v_res_3440_; 
v___x_904__boxed_3439_ = lean_unbox(v___x_3430_);
v_res_3440_ = l_Lean_addTraceAsMessages___redArg___lam__3(v___x_3429_, v___x_904__boxed_3439_, v_logMessage_3431_, v_toBind_3432_, v___f_3433_, v_toMonadFileMap_3434_, v_getFileName_3435_, v_a_3436_, v_x_3437_, v___y_3438_);
lean_dec(v___x_3429_);
return v_res_3440_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__5(lean_object* v___x_3441_, lean_object* v___f_3442_, lean_object* v_acc_3443_, lean_object* v_l_3444_){
_start:
{
lean_object* v___x_3445_; 
v___x_3445_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_3441_, v___f_3442_, v_acc_3443_, v_l_3444_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6(lean_object* v_toPure_3446_, uint8_t v___x_3447_, lean_object* v_logMessage_3448_, lean_object* v_toBind_3449_, lean_object* v_toMonadFileMap_3450_, lean_object* v_getFileName_3451_, lean_object* v_inst_3452_, lean_object* v___f_3453_, lean_object* v___f_3454_, lean_object* v___f_3455_, lean_object* v_____s_3456_){
_start:
{
lean_object* v___y_3458_; lean_object* v___y_3459_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v___y_3471_; lean_object* v___y_3472_; lean_object* v___y_3473_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; lean_object* v___y_3483_; lean_object* v_size_3490_; lean_object* v_buckets_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; uint8_t v___x_3496_; 
v_size_3490_ = lean_ctor_get(v_____s_3456_, 0);
lean_inc(v_size_3490_);
v_buckets_3491_ = lean_ctor_get(v_____s_3456_, 1);
lean_inc_ref(v_buckets_3491_);
lean_dec_ref(v_____s_3456_);
v___x_3492_ = lean_mk_empty_array_with_capacity(v_size_3490_);
lean_dec(v_size_3490_);
v___x_3493_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_addTraceNode___redArg___lam__3___closed__9));
v___x_3494_ = lean_unsigned_to_nat(0u);
v___x_3495_ = lean_array_get_size(v_buckets_3491_);
v___x_3496_ = lean_nat_dec_lt(v___x_3494_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_dec_ref(v_buckets_3491_);
lean_dec_ref(v___f_3455_);
v___y_3483_ = v___x_3492_;
goto v___jp_3482_;
}
else
{
lean_object* v___f_3497_; size_t v___x_3498_; size_t v___x_3499_; lean_object* v___x_3500_; 
v___f_3497_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__5), 4, 2);
lean_closure_set(v___f_3497_, 0, v___x_3493_);
lean_closure_set(v___f_3497_, 1, v___f_3455_);
v___x_3498_ = ((size_t)0ULL);
v___x_3499_ = lean_usize_of_nat(v___x_3495_);
v___x_3500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3493_, v___f_3497_, v_buckets_3491_, v___x_3498_, v___x_3499_, v___x_3492_);
v___y_3483_ = v___x_3500_;
goto v___jp_3482_;
}
v___jp_3457_:
{
lean_object* v___x_3460_; lean_object* v___f_3461_; lean_object* v___x_3462_; lean_object* v___f_3463_; size_t v_sz_3464_; size_t v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; 
v___x_3460_ = lean_box(0);
v___f_3461_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3461_, 0, v___x_3460_);
lean_closure_set(v___f_3461_, 1, v_toPure_3446_);
v___x_3462_ = lean_box(v___x_3447_);
lean_inc(v_toBind_3449_);
v___f_3463_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__3___boxed), 10, 7);
lean_closure_set(v___f_3463_, 0, v___y_3458_);
lean_closure_set(v___f_3463_, 1, v___x_3462_);
lean_closure_set(v___f_3463_, 2, v_logMessage_3448_);
lean_closure_set(v___f_3463_, 3, v_toBind_3449_);
lean_closure_set(v___f_3463_, 4, v___f_3461_);
lean_closure_set(v___f_3463_, 5, v_toMonadFileMap_3450_);
lean_closure_set(v___f_3463_, 6, v_getFileName_3451_);
v_sz_3464_ = lean_array_size(v___y_3459_);
v___x_3465_ = ((size_t)0ULL);
v___x_3466_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3452_, v___y_3459_, v___f_3463_, v_sz_3464_, v___x_3465_, v___x_3460_);
v___x_3467_ = lean_apply_4(v_toBind_3449_, lean_box(0), lean_box(0), v___x_3466_, v___f_3453_);
return v___x_3467_;
}
v___jp_3468_:
{
lean_object* v___x_3474_; 
v___x_3474_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3454_, v___y_3471_, v___y_3470_, v___y_3472_, v___y_3473_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3473_);
lean_dec(v___y_3471_);
v___y_3458_ = v___y_3469_;
v___y_3459_ = v___x_3474_;
goto v___jp_3457_;
}
v___jp_3475_:
{
uint8_t v___x_3481_; 
v___x_3481_ = lean_nat_dec_le(v___y_3480_, v___y_3479_);
if (v___x_3481_ == 0)
{
lean_dec(v___y_3479_);
lean_inc(v___y_3480_);
v___y_3469_ = v___y_3476_;
v___y_3470_ = v___y_3477_;
v___y_3471_ = v___y_3478_;
v___y_3472_ = v___y_3480_;
v___y_3473_ = v___y_3480_;
goto v___jp_3468_;
}
else
{
v___y_3469_ = v___y_3476_;
v___y_3470_ = v___y_3477_;
v___y_3471_ = v___y_3478_;
v___y_3472_ = v___y_3480_;
v___y_3473_ = v___y_3479_;
goto v___jp_3468_;
}
}
v___jp_3482_:
{
lean_object* v___x_3484_; lean_object* v___x_3485_; uint8_t v___x_3486_; 
v___x_3484_ = lean_unsigned_to_nat(0u);
v___x_3485_ = lean_array_get_size(v___y_3483_);
v___x_3486_ = lean_nat_dec_eq(v___x_3485_, v___x_3484_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3487_; lean_object* v___x_3488_; uint8_t v___x_3489_; 
v___x_3487_ = lean_unsigned_to_nat(1u);
v___x_3488_ = lean_nat_sub(v___x_3485_, v___x_3487_);
v___x_3489_ = lean_nat_dec_le(v___x_3484_, v___x_3488_);
if (v___x_3489_ == 0)
{
lean_inc(v___x_3488_);
v___y_3476_ = v___x_3484_;
v___y_3477_ = v___y_3483_;
v___y_3478_ = v___x_3485_;
v___y_3479_ = v___x_3488_;
v___y_3480_ = v___x_3488_;
goto v___jp_3475_;
}
else
{
v___y_3476_ = v___x_3484_;
v___y_3477_ = v___y_3483_;
v___y_3478_ = v___x_3485_;
v___y_3479_ = v___x_3488_;
v___y_3480_ = v___x_3484_;
goto v___jp_3475_;
}
}
else
{
lean_dec_ref(v___f_3454_);
v___y_3458_ = v___x_3484_;
v___y_3459_ = v___y_3483_;
goto v___jp_3457_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__6___boxed(lean_object* v_toPure_3501_, lean_object* v___x_3502_, lean_object* v_logMessage_3503_, lean_object* v_toBind_3504_, lean_object* v_toMonadFileMap_3505_, lean_object* v_getFileName_3506_, lean_object* v_inst_3507_, lean_object* v___f_3508_, lean_object* v___f_3509_, lean_object* v___f_3510_, lean_object* v_____s_3511_){
_start:
{
uint8_t v___x_989__boxed_3512_; lean_object* v_res_3513_; 
v___x_989__boxed_3512_ = lean_unbox(v___x_3502_);
v_res_3513_ = l_Lean_addTraceAsMessages___redArg___lam__6(v_toPure_3501_, v___x_989__boxed_3512_, v_logMessage_3503_, v_toBind_3504_, v_toMonadFileMap_3505_, v_getFileName_3506_, v_inst_3507_, v___f_3508_, v___f_3509_, v___f_3510_, v_____s_3511_);
return v_res_3513_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7(lean_object* v_traceElem_3514_, lean_object* v___f_3515_, lean_object* v___f_3516_, lean_object* v_____s_3517_, lean_object* v_toPure_3518_, uint8_t v___x_3519_, lean_object* v_____do__lift_3520_){
_start:
{
lean_object* v_ref_3521_; lean_object* v_msg_3522_; lean_object* v___x_3524_; uint8_t v_isShared_3525_; uint8_t v_isSharedCheck_3546_; 
v_ref_3521_ = lean_ctor_get(v_traceElem_3514_, 0);
v_msg_3522_ = lean_ctor_get(v_traceElem_3514_, 1);
v_isSharedCheck_3546_ = !lean_is_exclusive(v_traceElem_3514_);
if (v_isSharedCheck_3546_ == 0)
{
v___x_3524_ = v_traceElem_3514_;
v_isShared_3525_ = v_isSharedCheck_3546_;
goto v_resetjp_3523_;
}
else
{
lean_inc(v_msg_3522_);
lean_inc(v_ref_3521_);
lean_dec(v_traceElem_3514_);
v___x_3524_ = lean_box(0);
v_isShared_3525_ = v_isSharedCheck_3546_;
goto v_resetjp_3523_;
}
v_resetjp_3523_:
{
lean_object* v___y_3527_; lean_object* v___y_3528_; lean_object* v_ref_3538_; lean_object* v___y_3540_; lean_object* v___x_3543_; 
v_ref_3538_ = l_Lean_replaceRef(v_ref_3521_, v_____do__lift_3520_);
lean_dec(v_ref_3521_);
v___x_3543_ = l_Lean_Syntax_getPos_x3f(v_ref_3538_, v___x_3519_);
if (lean_obj_tag(v___x_3543_) == 0)
{
lean_object* v___x_3544_; 
v___x_3544_ = lean_unsigned_to_nat(0u);
v___y_3540_ = v___x_3544_;
goto v___jp_3539_;
}
else
{
lean_object* v_val_3545_; 
v_val_3545_ = lean_ctor_get(v___x_3543_, 0);
lean_inc(v_val_3545_);
lean_dec_ref_known(v___x_3543_, 1);
v___y_3540_ = v_val_3545_;
goto v___jp_3539_;
}
v___jp_3526_:
{
lean_object* v___x_3530_; 
if (v_isShared_3525_ == 0)
{
lean_ctor_set(v___x_3524_, 1, v___y_3528_);
lean_ctor_set(v___x_3524_, 0, v___y_3527_);
v___x_3530_ = v___x_3524_;
goto v_reusejp_3529_;
}
else
{
lean_object* v_reuseFailAlloc_3537_; 
v_reuseFailAlloc_3537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3537_, 0, v___y_3527_);
lean_ctor_set(v_reuseFailAlloc_3537_, 1, v___y_3528_);
v___x_3530_ = v_reuseFailAlloc_3537_;
goto v_reusejp_3529_;
}
v_reusejp_3529_:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v_pos2traces_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3531_ = ((lean_object*)(l_Lean_addTrace___redArg___lam__0___closed__2));
lean_inc_ref(v___x_3530_);
lean_inc_ref(v___f_3516_);
lean_inc_ref(v___f_3515_);
v___x_3532_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(v___f_3515_, v___f_3516_, v_____s_3517_, v___x_3530_, v___x_3531_);
v___x_3533_ = lean_array_push(v___x_3532_, v_msg_3522_);
v_pos2traces_3534_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_3515_, v___f_3516_, v_____s_3517_, v___x_3530_, v___x_3533_);
v___x_3535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3535_, 0, v_pos2traces_3534_);
v___x_3536_ = lean_apply_2(v_toPure_3518_, lean_box(0), v___x_3535_);
return v___x_3536_;
}
}
v___jp_3539_:
{
lean_object* v___x_3541_; 
v___x_3541_ = l_Lean_Syntax_getTailPos_x3f(v_ref_3538_, v___x_3519_);
lean_dec(v_ref_3538_);
if (lean_obj_tag(v___x_3541_) == 0)
{
lean_inc(v___y_3540_);
v___y_3527_ = v___y_3540_;
v___y_3528_ = v___y_3540_;
goto v___jp_3526_;
}
else
{
lean_object* v_val_3542_; 
v_val_3542_ = lean_ctor_get(v___x_3541_, 0);
lean_inc(v_val_3542_);
lean_dec_ref_known(v___x_3541_, 1);
v___y_3527_ = v___y_3540_;
v___y_3528_ = v_val_3542_;
goto v___jp_3526_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__7___boxed(lean_object* v_traceElem_3547_, lean_object* v___f_3548_, lean_object* v___f_3549_, lean_object* v_____s_3550_, lean_object* v_toPure_3551_, lean_object* v___x_3552_, lean_object* v_____do__lift_3553_){
_start:
{
uint8_t v___x_1103__boxed_3554_; lean_object* v_res_3555_; 
v___x_1103__boxed_3554_ = lean_unbox(v___x_3552_);
v_res_3555_ = l_Lean_addTraceAsMessages___redArg___lam__7(v_traceElem_3547_, v___f_3548_, v___f_3549_, v_____s_3550_, v_toPure_3551_, v___x_1103__boxed_3554_, v_____do__lift_3553_);
lean_dec(v_____do__lift_3553_);
return v_res_3555_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8(lean_object* v_inst_3556_, lean_object* v___f_3557_, lean_object* v___f_3558_, lean_object* v_toPure_3559_, uint8_t v___x_3560_, lean_object* v_toBind_3561_, lean_object* v_traceElem_3562_, lean_object* v_____s_3563_){
_start:
{
lean_object* v_getRef_3564_; lean_object* v___x_3565_; lean_object* v___f_3566_; lean_object* v___x_3567_; 
v_getRef_3564_ = lean_ctor_get(v_inst_3556_, 0);
lean_inc(v_getRef_3564_);
lean_dec_ref(v_inst_3556_);
v___x_3565_ = lean_box(v___x_3560_);
v___f_3566_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__7___boxed), 7, 6);
lean_closure_set(v___f_3566_, 0, v_traceElem_3562_);
lean_closure_set(v___f_3566_, 1, v___f_3557_);
lean_closure_set(v___f_3566_, 2, v___f_3558_);
lean_closure_set(v___f_3566_, 3, v_____s_3563_);
lean_closure_set(v___f_3566_, 4, v_toPure_3559_);
lean_closure_set(v___f_3566_, 5, v___x_3565_);
v___x_3567_ = lean_apply_4(v_toBind_3561_, lean_box(0), lean_box(0), v_getRef_3564_, v___f_3566_);
return v___x_3567_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__8___boxed(lean_object* v_inst_3568_, lean_object* v___f_3569_, lean_object* v___f_3570_, lean_object* v_toPure_3571_, lean_object* v___x_3572_, lean_object* v_toBind_3573_, lean_object* v_traceElem_3574_, lean_object* v_____s_3575_){
_start:
{
uint8_t v___x_1163__boxed_3576_; lean_object* v_res_3577_; 
v___x_1163__boxed_3576_ = lean_unbox(v___x_3572_);
v_res_3577_ = l_Lean_addTraceAsMessages___redArg___lam__8(v_inst_3568_, v___f_3569_, v___f_3570_, v_toPure_3571_, v___x_1163__boxed_3576_, v_toBind_3573_, v_traceElem_3574_, v_____s_3575_);
return v_res_3577_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__0(void){
_start:
{
lean_object* v___x_3578_; lean_object* v___f_3579_; 
v___x_3578_ = lean_alloc_closure((void*)(l_instDecidableEqRaw___boxed), 2, 0);
v___f_3579_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3579_, 0, v___x_3578_);
return v___f_3579_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__1(void){
_start:
{
lean_object* v___f_3580_; lean_object* v___f_3581_; 
v___f_3580_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__0, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__0_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__0);
v___f_3581_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3581_, 0, v___f_3580_);
lean_closure_set(v___f_3581_, 1, v___f_3580_);
return v___f_3581_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__2(void){
_start:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v___x_3582_ = lean_box(0);
v___x_3583_ = lean_unsigned_to_nat(16u);
v___x_3584_ = lean_mk_array(v___x_3583_, v___x_3582_);
return v___x_3584_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v_pos2traces_3587_; 
v___x_3585_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__2, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__2_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__2);
v___x_3586_ = lean_unsigned_to_nat(0u);
v_pos2traces_3587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_3587_, 0, v___x_3586_);
lean_ctor_set(v_pos2traces_3587_, 1, v___x_3585_);
return v_pos2traces_3587_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9(lean_object* v_inst_3588_, lean_object* v___f_3589_, lean_object* v_toPure_3590_, lean_object* v_toBind_3591_, lean_object* v_inst_3592_, lean_object* v___f_3593_, lean_object* v_traces_3594_){
_start:
{
uint8_t v___x_3595_; 
v___x_3595_ = l_Lean_PersistentArray_isEmpty___redArg(v_traces_3594_);
if (v___x_3595_ == 0)
{
lean_object* v___f_3596_; lean_object* v___x_3597_; lean_object* v___f_3598_; lean_object* v_pos2traces_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___f_3596_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__1, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__1_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__1);
v___x_3597_ = lean_box(v___x_3595_);
lean_inc(v_toBind_3591_);
v___f_3598_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__8___boxed), 8, 6);
lean_closure_set(v___f_3598_, 0, v_inst_3588_);
lean_closure_set(v___f_3598_, 1, v___f_3596_);
lean_closure_set(v___f_3598_, 2, v___f_3589_);
lean_closure_set(v___f_3598_, 3, v_toPure_3590_);
lean_closure_set(v___f_3598_, 4, v___x_3597_);
lean_closure_set(v___f_3598_, 5, v_toBind_3591_);
v_pos2traces_3599_ = lean_obj_once(&l_Lean_addTraceAsMessages___redArg___lam__9___closed__3, &l_Lean_addTraceAsMessages___redArg___lam__9___closed__3_once, _init_l_Lean_addTraceAsMessages___redArg___lam__9___closed__3);
v___x_3600_ = l_Lean_PersistentArray_forIn___redArg(v_inst_3592_, v_traces_3594_, v_pos2traces_3599_, v___f_3598_);
v___x_3601_ = lean_apply_4(v_toBind_3591_, lean_box(0), lean_box(0), v___x_3600_, v___f_3593_);
return v___x_3601_;
}
else
{
lean_object* v___x_3602_; lean_object* v___x_3603_; 
lean_dec(v___f_3593_);
lean_dec_ref(v_inst_3592_);
lean_dec(v_toBind_3591_);
lean_dec_ref(v___f_3589_);
lean_dec_ref(v_inst_3588_);
v___x_3602_ = lean_box(0);
v___x_3603_ = lean_apply_2(v_toPure_3590_, lean_box(0), v___x_3602_);
return v___x_3603_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__9___boxed(lean_object* v_inst_3604_, lean_object* v___f_3605_, lean_object* v_toPure_3606_, lean_object* v_toBind_3607_, lean_object* v_inst_3608_, lean_object* v___f_3609_, lean_object* v_traces_3610_){
_start:
{
lean_object* v_res_3611_; 
v_res_3611_ = l_Lean_addTraceAsMessages___redArg___lam__9(v_inst_3604_, v___f_3605_, v_toPure_3606_, v_toBind_3607_, v_inst_3608_, v___f_3609_, v_traces_3610_);
lean_dec_ref(v_traces_3610_);
return v_res_3611_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10(lean_object* v_toPure_3612_, lean_object* v_logMessage_3613_, lean_object* v_toBind_3614_, lean_object* v_toMonadFileMap_3615_, lean_object* v_getFileName_3616_, lean_object* v_inst_3617_, lean_object* v___f_3618_, lean_object* v___f_3619_, lean_object* v___f_3620_, lean_object* v_inst_3621_, lean_object* v___f_3622_, lean_object* v_inst_3623_, lean_object* v_____do__lift_3624_){
_start:
{
lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3628_ = l_Lean_KVMap_instValueBool;
v___x_3629_ = l_Lean_KVMap_instValueString;
v___x_3630_ = l_Lean_trace_profiler_output;
v___x_3631_ = l_Lean_Option_get_x3f___redArg(v___x_3629_, v_____do__lift_3624_, v___x_3630_);
if (lean_obj_tag(v___x_3631_) == 0)
{
lean_object* v___x_3632_; lean_object* v___x_3633_; uint8_t v___x_3634_; 
v___x_3632_ = l_Lean_trace_profiler_serve;
v___x_3633_ = l_Lean_Option_get___redArg(v___x_3628_, v_____do__lift_3624_, v___x_3632_);
v___x_3634_ = lean_unbox(v___x_3633_);
lean_dec(v___x_3633_);
if (v___x_3634_ == 0)
{
uint8_t v___x_3635_; lean_object* v___x_3636_; lean_object* v___f_3637_; lean_object* v___f_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; 
v___x_3635_ = 1;
v___x_3636_ = lean_box(v___x_3635_);
lean_inc_ref_n(v_inst_3617_, 2);
lean_inc_n(v_toBind_3614_, 2);
lean_inc(v_toPure_3612_);
v___f_3637_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__6___boxed), 11, 10);
lean_closure_set(v___f_3637_, 0, v_toPure_3612_);
lean_closure_set(v___f_3637_, 1, v___x_3636_);
lean_closure_set(v___f_3637_, 2, v_logMessage_3613_);
lean_closure_set(v___f_3637_, 3, v_toBind_3614_);
lean_closure_set(v___f_3637_, 4, v_toMonadFileMap_3615_);
lean_closure_set(v___f_3637_, 5, v_getFileName_3616_);
lean_closure_set(v___f_3637_, 6, v_inst_3617_);
lean_closure_set(v___f_3637_, 7, v___f_3618_);
lean_closure_set(v___f_3637_, 8, v___f_3619_);
lean_closure_set(v___f_3637_, 9, v___f_3620_);
v___f_3638_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__9___boxed), 7, 6);
lean_closure_set(v___f_3638_, 0, v_inst_3621_);
lean_closure_set(v___f_3638_, 1, v___f_3622_);
lean_closure_set(v___f_3638_, 2, v_toPure_3612_);
lean_closure_set(v___f_3638_, 3, v_toBind_3614_);
lean_closure_set(v___f_3638_, 4, v_inst_3617_);
lean_closure_set(v___f_3638_, 5, v___f_3637_);
v___x_3639_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___redArg(v_inst_3617_, v_inst_3623_);
v___x_3640_ = lean_apply_4(v_toBind_3614_, lean_box(0), lean_box(0), v___x_3639_, v___f_3638_);
return v___x_3640_;
}
else
{
lean_dec_ref(v_inst_3623_);
lean_dec_ref(v___f_3622_);
lean_dec_ref(v_inst_3621_);
lean_dec_ref(v___f_3620_);
lean_dec_ref(v___f_3619_);
lean_dec(v___f_3618_);
lean_dec_ref(v_inst_3617_);
lean_dec(v_getFileName_3616_);
lean_dec(v_toMonadFileMap_3615_);
lean_dec(v_toBind_3614_);
lean_dec(v_logMessage_3613_);
goto v___jp_3625_;
}
}
else
{
lean_dec_ref_known(v___x_3631_, 1);
lean_dec_ref(v_inst_3623_);
lean_dec_ref(v___f_3622_);
lean_dec_ref(v_inst_3621_);
lean_dec_ref(v___f_3620_);
lean_dec_ref(v___f_3619_);
lean_dec(v___f_3618_);
lean_dec_ref(v_inst_3617_);
lean_dec(v_getFileName_3616_);
lean_dec(v_toMonadFileMap_3615_);
lean_dec(v_toBind_3614_);
lean_dec(v_logMessage_3613_);
goto v___jp_3625_;
}
v___jp_3625_:
{
lean_object* v___x_3626_; lean_object* v___x_3627_; 
v___x_3626_ = lean_box(0);
v___x_3627_ = lean_apply_2(v_toPure_3612_, lean_box(0), v___x_3626_);
return v___x_3627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg___lam__10___boxed(lean_object* v_toPure_3641_, lean_object* v_logMessage_3642_, lean_object* v_toBind_3643_, lean_object* v_toMonadFileMap_3644_, lean_object* v_getFileName_3645_, lean_object* v_inst_3646_, lean_object* v___f_3647_, lean_object* v___f_3648_, lean_object* v___f_3649_, lean_object* v_inst_3650_, lean_object* v___f_3651_, lean_object* v_inst_3652_, lean_object* v_____do__lift_3653_){
_start:
{
lean_object* v_res_3654_; 
v_res_3654_ = l_Lean_addTraceAsMessages___redArg___lam__10(v_toPure_3641_, v_logMessage_3642_, v_toBind_3643_, v_toMonadFileMap_3644_, v_getFileName_3645_, v_inst_3646_, v___f_3647_, v___f_3648_, v___f_3649_, v_inst_3650_, v___f_3651_, v_inst_3652_, v_____do__lift_3653_);
lean_dec_ref(v_____do__lift_3653_);
return v_res_3654_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___redArg(lean_object* v_inst_3660_, lean_object* v_inst_3661_, lean_object* v_inst_3662_, lean_object* v_inst_3663_, lean_object* v_inst_3664_){
_start:
{
lean_object* v___f_3665_; lean_object* v_toApplicative_3666_; lean_object* v_toBind_3667_; lean_object* v_getOptionsUnrestricted_3668_; lean_object* v_toPure_3669_; lean_object* v_toMonadFileMap_3670_; lean_object* v_getFileName_3671_; lean_object* v_logMessage_3672_; lean_object* v___f_3673_; lean_object* v___f_3674_; lean_object* v___f_3675_; lean_object* v___f_3676_; lean_object* v___x_3677_; 
v___f_3665_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__1));
v_toApplicative_3666_ = lean_ctor_get(v_inst_3661_, 0);
v_toBind_3667_ = lean_ctor_get(v_inst_3661_, 1);
lean_inc_n(v_toBind_3667_, 2);
v_getOptionsUnrestricted_3668_ = lean_ctor_get(v_inst_3660_, 1);
lean_inc(v_getOptionsUnrestricted_3668_);
lean_dec_ref(v_inst_3660_);
v_toPure_3669_ = lean_ctor_get(v_toApplicative_3666_, 1);
lean_inc_n(v_toPure_3669_, 2);
v_toMonadFileMap_3670_ = lean_ctor_get(v_inst_3663_, 0);
lean_inc(v_toMonadFileMap_3670_);
v_getFileName_3671_ = lean_ctor_get(v_inst_3663_, 2);
lean_inc(v_getFileName_3671_);
v_logMessage_3672_ = lean_ctor_get(v_inst_3663_, 4);
lean_inc(v_logMessage_3672_);
lean_dec_ref(v_inst_3663_);
v___f_3673_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__2));
v___f_3674_ = ((lean_object*)(l_Lean_addTraceAsMessages___redArg___closed__3));
v___f_3675_ = lean_alloc_closure((void*)(l_Lean_printTraces___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3675_, 0, v_toPure_3669_);
v___f_3676_ = lean_alloc_closure((void*)(l_Lean_addTraceAsMessages___redArg___lam__10___boxed), 13, 12);
lean_closure_set(v___f_3676_, 0, v_toPure_3669_);
lean_closure_set(v___f_3676_, 1, v_logMessage_3672_);
lean_closure_set(v___f_3676_, 2, v_toBind_3667_);
lean_closure_set(v___f_3676_, 3, v_toMonadFileMap_3670_);
lean_closure_set(v___f_3676_, 4, v_getFileName_3671_);
lean_closure_set(v___f_3676_, 5, v_inst_3661_);
lean_closure_set(v___f_3676_, 6, v___f_3675_);
lean_closure_set(v___f_3676_, 7, v___f_3673_);
lean_closure_set(v___f_3676_, 8, v___f_3674_);
lean_closure_set(v___f_3676_, 9, v_inst_3662_);
lean_closure_set(v___f_3676_, 10, v___f_3665_);
lean_closure_set(v___f_3676_, 11, v_inst_3664_);
v___x_3677_ = lean_apply_4(v_toBind_3667_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3668_, v___f_3676_);
return v___x_3677_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages(lean_object* v_m_3678_, lean_object* v_inst_3679_, lean_object* v_inst_3680_, lean_object* v_inst_3681_, lean_object* v_inst_3682_, lean_object* v_inst_3683_){
_start:
{
lean_object* v___x_3684_; 
v___x_3684_ = l_Lean_addTraceAsMessages___redArg(v_inst_3679_, v_inst_3680_, v_inst_3681_, v_inst_3682_, v_inst_3683_);
return v___x_3684_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; 
v___x_3726_ = lean_unsigned_to_nat(2826257906u);
v___x_3727_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__17_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3728_ = l_Lean_Name_num___override(v___x_3727_, v___x_3726_);
return v___x_3728_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; 
v___x_3730_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__19_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3731_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__18_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3732_ = l_Lean_Name_str___override(v___x_3731_, v___x_3730_);
return v___x_3732_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; 
v___x_3734_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__21_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3735_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__20_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3736_ = l_Lean_Name_str___override(v___x_3735_, v___x_3734_);
return v___x_3736_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; 
v___x_3737_ = lean_unsigned_to_nat(2u);
v___x_3738_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__22_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3739_ = l_Lean_Name_num___override(v___x_3738_, v___x_3737_);
return v___x_3739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3741_; uint8_t v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; 
v___x_3741_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_initFn___closed__1_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_));
v___x_3742_ = 0;
v___x_3743_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_, &l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2__once, _init_l___private_Lean_Util_Trace_0__Lean_initFn___closed__23_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_);
v___x_3744_ = l_Lean_registerTraceClass(v___x_3741_, v___x_3742_, v___x_3743_);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2____boxed(lean_object* v_a_3745_){
_start:
{
lean_object* v_res_3746_; 
v_res_3746_ = l___private_Lean_Util_Trace_0__Lean_initFn_00___x40_Lean_Util_Trace_2826257906____hygCtx___hyg_2_();
return v_res_3746_;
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
