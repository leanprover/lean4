// Lean compiler output
// Module: Lean.Fmt.FmtM.Primitives
// Imports: public import Lean.Fmt.FmtM.Attribute import Init.Data.Range.Polymorphic.Iterators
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
lean_object* l_Lean_Fmt_Doc_join___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_Fmt_instInhabitedTaggedDoc_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_hardNl___redArg();
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_DefaultCost_ofOverflowFallbackPenalty___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_costing___override___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_fillWith___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_List_findSome_x3f___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_unindented___override___redArg(uint8_t, lean_object*);
uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_Fmt_Doc_isAtomic___redArg(lean_object*);
lean_object* l_Lean_Fmt_DefaultCost_ofFailureFallbackPenalty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Fmt_Doc_isCompoundAtomic___redArg(lean_object*);
lean_object* l_Lean_Fmt_DefaultCost_ofHeightFallbackPenalty___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_tagged___override___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_maybeFlattened(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_break___redArg();
lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___boxed(lean_object*);
lean_object* l_Lean_Fmt_Doc_empty___redArg();
uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Doc_oneOf___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Fmt_Doc_guarded___override___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_unflattenable___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_final___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_nl___redArg();
lean_object* l_Lean_Fmt_Doc_newline___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_instInhabitedFillable_default___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_flattened___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_free___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_nested(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_hardNested(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_initial___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_fill___redArg___boxed(lean_object*);
lean_object* l_Lean_Fmt_Doc_either___override___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Fmt_Doc_joinUsing___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_aligned___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_multiLineRawTagId;
LEAN_EXPORT lean_object* l_Lean_Fmt_firstSyntaxTagId;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_untagged(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWithRange(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWithRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isTagged(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isTagged___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_markMultiLineRaw(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_addMetaData___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_addMetaData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_TaggedDoc_propagateMetaData_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateMetaData(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_failure___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_failure___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_failure;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_newline(lean_object*);
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_nl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_nl___closed__0;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_nl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_nl___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_nl;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_break___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_break___closed__0;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_break___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_break___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_break;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_hardNl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_hardNl___closed__0;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_hardNl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_hardNl___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_empty___closed__0;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_empty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_empty___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_empty;
static const lean_string_object l_Lean_Fmt_TaggedDoc_space___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Fmt_TaggedDoc_space___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_space___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_space___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_space___closed__1;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_space___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_space___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_space;
static const lean_closure_object l_Lean_Fmt_TaggedDoc_nested___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_nested, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Fmt_TaggedDoc_nested___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_nested___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_hardNested___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_hardNested, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Fmt_TaggedDoc_hardNested___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_hardNested___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_doublyNested(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_aligned(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_unflattenable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_unflattenable___override___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_unflattenable___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_unflattenable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unflattenable(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_flattened___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_flattened___override___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_flattened___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_flattened___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_flattened(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_maybeFlattened___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_maybeFlattened, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_maybeFlattened___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_final___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_final___override___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_final___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_final___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_final(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_initial___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_initial___override___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_initial___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_initial___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_initial(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_free___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_free___override___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_free___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_free___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_free(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_guarded___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_guarded(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withFailureFallbackPenalty___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withFailureFallbackPenalty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_either(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_oneOf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_oneOf___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_oneOf___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_oneOf___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_oneOf(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnFailure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnOverflow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnHeight(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_softSpace___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_softSpace___closed__0;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_softSpace___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_softSpace___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_softSpace;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_append(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_join___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_join___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_join___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_join___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_join(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_joinUsing___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_joinUsing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_fill___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_fill___redArg___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_fill___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_fill___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fill(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_fillUsingSpace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_fillUsingSpace___redArg___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpace___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_fillUsingSpace___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpace(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__0;
static const lean_array_object l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__1 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpaceWrapping(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isAlwaysEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysNonEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isAlwaysNonEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isCompoundAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isCompoundAtomic___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isAtomic___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instAppend___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_instAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_instAppend___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_instAppend___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instAppend___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instAppend = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instAppend___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind_default;
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind;
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_instBEqStickynessKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_instBEqStickynessKind___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instBEqStickynessKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instBEqStickynessKind = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instBEqStickynessKind___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedSticky;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "TaggedDoc"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__3_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Sticky"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__3_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__3_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value_aux_0),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value_aux_1),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(230, 34, 149, 200, 47, 241, 128, 242)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value_aux_2),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__3_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(205, 5, 96, 39, 91, 152, 112, 68)}};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instTypeNameSticky = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__4_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_sticky___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_sticky___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_sticky___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_sticky___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_sticky___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_sticky(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_sticky___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getSticky_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateStickyness(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateStickyness___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_instCoeSep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_instCoeSep___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instCoeSep___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instCoeSep = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instCoeSep___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___lam__0(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instCoeOptionComponent = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepBefore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__0;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_TaggedDoc_combine_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_TaggedDoc_combine_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_combine___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_mapElems___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_mapElems(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_mapElems___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_pushElem(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited_default;
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "SelfDelimited"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value;
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value_aux_0),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value_aux_1),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(230, 34, 149, 200, 47, 241, 128, 242)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value_aux_2),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value),LEAN_SCALAR_PTR_LITERAL(34, 26, 55, 159, 203, 232, 93, 63)}};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instTypeNameSelfDelimited = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14__value;
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_mkSelfDelimited___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_mkSelfDelimited___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_mkSelfDelimited___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_mkSelfDelimited___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isSelfDelimited(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isSelfDelimited___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isBracketed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isBracketed___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback_default;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "RawFallback"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value;
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value_aux_0),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value_aux_1),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(230, 34, 149, 200, 47, 241, 128, 242)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value_aux_2),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(140, 220, 156, 110, 255, 164, 127, 186)}};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instTypeNameRawFallback = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13__value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_TaggedDoc_mkRawFallback___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_mkRawFallback___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_mkRawFallback___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isRawFallback(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isRawFallback___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned_default;
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PseudoAligned"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value;
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value_aux_0),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value_aux_1),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(230, 34, 149, 200, 47, 241, 128, 242)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value_aux_2),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value),LEAN_SCALAR_PTR_LITERAL(150, 251, 114, 148, 186, 139, 99, 103)}};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instTypeNamePseudoAligned = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14__value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_pseudoAligned(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_pseudoAligned___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_needsAppBrackets(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_needsAppBrackets___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented_default;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented;
static const lean_string_object l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "PseudoDedented"};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value;
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value_aux_0),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value_aux_1),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__2_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(230, 34, 149, 200, 47, 241, 128, 242)}};
static const lean_ctor_object l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value_aux_2),((lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__0_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value),LEAN_SCALAR_PTR_LITERAL(219, 198, 72, 169, 175, 159, 157, 176)}};
static const lean_object* l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14_ = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_TaggedDoc_instTypeNamePseudoDedented = (const lean_object*)&l_Lean_Fmt_TaggedDoc_instImpl___closed__1_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14__value;
static const lean_closure_object l_Lean_Fmt_TaggedDoc_pseudoDedented___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_propagateMetaData, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_TaggedDoc_pseudoDedented___closed__0 = (const lean_object*)&l_Lean_Fmt_TaggedDoc_pseudoDedented___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_pseudoDedented(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getPseudoDedented_x3f(lean_object*);
static lean_object* _init_l_Lean_Fmt_multiLineRawTagId(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_unsigned_to_nat(0u);
return v___x_1_;
}
}
static lean_object* _init_l_Lean_Fmt_firstSyntaxTagId(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_unsigned_to_nat(1u);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_untagged(lean_object* v_doc_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_box(0);
v___x_5_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5_, 0, v_doc_3_);
lean_ctor_set(v___x_5_, 1, v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0(lean_object* v_freshTagId_6_, uint8_t v_kind_7_, lean_object* v_x_8_){
_start:
{
if (!lean_is_scalar(v_x_8_))
{
lean_object* v_val_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_32_; 
v_val_15_ = lean_ctor_get(v_x_8_, 0);
v_isSharedCheck_32_ = !lean_is_exclusive(v_x_8_);
if (v_isSharedCheck_32_ == 0)
{
v___x_17_ = v_x_8_;
v_isShared_18_ = v_isSharedCheck_32_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_val_15_);
lean_dec(v_x_8_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_32_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v_fst_19_; lean_object* v_snd_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_31_; 
v_fst_19_ = lean_ctor_get(v_val_15_, 0);
v_snd_20_ = lean_ctor_get(v_val_15_, 1);
v_isSharedCheck_31_ = !lean_is_exclusive(v_val_15_);
if (v_isSharedCheck_31_ == 0)
{
v___x_22_ = v_val_15_;
v_isShared_23_ = v_isSharedCheck_31_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_snd_20_);
lean_inc(v_fst_19_);
lean_dec(v_val_15_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_31_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_24_; lean_object* v___x_26_; 
v___x_24_ = lean_array_push(v_fst_19_, v_freshTagId_6_);
if (v_isShared_23_ == 0)
{
lean_ctor_set(v___x_22_, 0, v___x_24_);
v___x_26_ = v___x_22_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_30_; 
v_reuseFailAlloc_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_30_, 0, v___x_24_);
lean_ctor_set(v_reuseFailAlloc_30_, 1, v_snd_20_);
v___x_26_ = v_reuseFailAlloc_30_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
lean_object* v___x_28_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v___x_26_);
v___x_28_ = v___x_17_;
goto v_reusejp_27_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v___x_26_);
v___x_28_ = v_reuseFailAlloc_29_;
goto v_reusejp_27_;
}
v_reusejp_27_:
{
return v___x_28_;
}
}
}
}
}
else
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_9_ = lean_unsigned_to_nat(1u);
v___x_10_ = lean_mk_empty_array_with_capacity(v___x_9_);
v___x_11_ = lean_array_push(v___x_10_, v_freshTagId_6_);
v___x_12_ = lean_box(v_kind_7_);
v___x_13_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_13_, 0, v___x_11_);
lean_ctor_set(v___x_13_, 1, v___x_12_);
v___x_14_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
return v___x_14_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0___boxed(lean_object* v_freshTagId_33_, lean_object* v_kind_34_, lean_object* v_x_35_){
_start:
{
uint8_t v_kind_boxed_36_; lean_object* v_res_37_; 
v_kind_boxed_36_ = lean_unbox(v_kind_34_);
v_res_37_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0(v_freshTagId_33_, v_kind_boxed_36_, v_x_35_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2(lean_object* v_freshTagId_38_, uint8_t v_kind_39_, lean_object* v_a_40_, lean_object* v_x_41_){
_start:
{
if (!lean_is_scalar(v_x_41_))
{
lean_object* v_key_46_; lean_object* v_value_47_; lean_object* v_tail_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_63_; 
v_key_46_ = lean_ctor_get(v_x_41_, 0);
v_value_47_ = lean_ctor_get(v_x_41_, 1);
v_tail_48_ = lean_ctor_get(v_x_41_, 2);
v_isSharedCheck_63_ = !lean_is_exclusive(v_x_41_);
if (v_isSharedCheck_63_ == 0)
{
v___x_50_ = v_x_41_;
v_isShared_51_ = v_isSharedCheck_63_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_tail_48_);
lean_inc(v_value_47_);
lean_inc(v_key_46_);
lean_dec(v_x_41_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_63_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
uint8_t v___x_52_; 
v___x_52_ = l_Lean_Syntax_instBEqRange_beq(v_key_46_, v_a_40_);
if (v___x_52_ == 0)
{
lean_object* v_tail_53_; lean_object* v___x_55_; 
v_tail_53_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2(v_freshTagId_38_, v_kind_39_, v_a_40_, v_tail_48_);
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 2, v_tail_53_);
v___x_55_ = v___x_50_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_key_46_);
lean_ctor_set(v_reuseFailAlloc_56_, 1, v_value_47_);
lean_ctor_set(v_reuseFailAlloc_56_, 2, v_tail_53_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
return v___x_55_;
}
}
else
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v_val_59_; lean_object* v___x_61_; 
lean_dec(v_key_46_);
v___x_57_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_57_, 0, v_value_47_);
v___x_58_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0(v_freshTagId_38_, v_kind_39_, v___x_57_);
v_val_59_ = lean_ctor_get(v___x_58_, 0);
lean_inc(v_val_59_);
lean_dec(v___x_58_);
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 1, v_val_59_);
lean_ctor_set(v___x_50_, 0, v_a_40_);
v___x_61_ = v___x_50_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_a_40_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_val_59_);
lean_ctor_set(v_reuseFailAlloc_62_, 2, v_tail_48_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
else
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v_val_44_; lean_object* v___x_45_; 
v___x_42_ = lean_box(0);
v___x_43_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___lam__0(v_freshTagId_38_, v_kind_39_, v___x_42_);
v_val_44_ = lean_ctor_get(v___x_43_, 0);
lean_inc(v_val_44_);
lean_dec(v___x_43_);
v___x_45_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_45_, 0, v_a_40_);
lean_ctor_set(v___x_45_, 1, v_val_44_);
lean_ctor_set(v___x_45_, 2, v_x_41_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2___boxed(lean_object* v_freshTagId_64_, lean_object* v_kind_65_, lean_object* v_a_66_, lean_object* v_x_67_){
_start:
{
uint8_t v_kind_boxed_68_; lean_object* v_res_69_; 
v_kind_boxed_68_ = lean_unbox(v_kind_65_);
v_res_69_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2(v_freshTagId_64_, v_kind_boxed_68_, v_a_66_, v_x_67_);
return v_res_69_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg(lean_object* v_a_70_, lean_object* v_x_71_){
_start:
{
if (!lean_is_scalar(v_x_71_))
{
lean_object* v_key_73_; lean_object* v_tail_74_; uint8_t v___x_75_; 
v_key_73_ = lean_ctor_get(v_x_71_, 0);
v_tail_74_ = lean_ctor_get(v_x_71_, 2);
v___x_75_ = l_Lean_Syntax_instBEqRange_beq(v_key_73_, v_a_70_);
if (v___x_75_ == 0)
{
v_x_71_ = v_tail_74_;
goto _start;
}
else
{
return v___x_75_;
}
}
else
{
uint8_t v___x_72_; 
v___x_72_ = 0;
return v___x_72_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg___boxed(lean_object* v_a_77_, lean_object* v_x_78_){
_start:
{
uint8_t v_res_79_; lean_object* v_r_80_; 
v_res_79_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg(v_a_77_, v_x_78_);
lean_dec(v_x_78_);
lean_dec_ref(v_a_77_);
v_r_80_ = lean_box(v_res_79_);
return v_r_80_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_81_, lean_object* v_x_82_){
_start:
{
if (!lean_is_scalar(v_x_82_))
{
lean_object* v_key_83_; lean_object* v_value_84_; lean_object* v_tail_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_108_; 
v_key_83_ = lean_ctor_get(v_x_82_, 0);
v_value_84_ = lean_ctor_get(v_x_82_, 1);
v_tail_85_ = lean_ctor_get(v_x_82_, 2);
v_isSharedCheck_108_ = !lean_is_exclusive(v_x_82_);
if (v_isSharedCheck_108_ == 0)
{
v___x_87_ = v_x_82_;
v_isShared_88_ = v_isSharedCheck_108_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_tail_85_);
lean_inc(v_value_84_);
lean_inc(v_key_83_);
lean_dec(v_x_82_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_108_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v_fold_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v___x_96_; size_t v___x_97_; size_t v___x_98_; size_t v___x_99_; size_t v___x_100_; size_t v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_89_ = lean_array_get_size(v_x_81_);
v___x_90_ = l_Lean_Syntax_instHashableRange_hash(v_key_83_);
v___x_91_ = 32ULL;
v___x_92_ = lean_uint64_shift_right(v___x_90_, v___x_91_);
v_fold_93_ = lean_uint64_xor(v___x_90_, v___x_92_);
v___x_94_ = 16ULL;
v___x_95_ = lean_uint64_shift_right(v_fold_93_, v___x_94_);
v___x_96_ = lean_uint64_xor(v_fold_93_, v___x_95_);
v___x_97_ = lean_uint64_to_usize(v___x_96_);
v___x_98_ = lean_usize_of_nat(v___x_89_);
v___x_99_ = ((size_t)1ULL);
v___x_100_ = lean_usize_sub(v___x_98_, v___x_99_);
v___x_101_ = lean_usize_land(v___x_97_, v___x_100_);
v___x_102_ = lean_array_uget_borrowed(v_x_81_, v___x_101_);
lean_inc(v___x_102_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 2, v___x_102_);
v___x_104_ = v___x_87_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_key_83_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_value_84_);
lean_ctor_set(v_reuseFailAlloc_107_, 2, v___x_102_);
v___x_104_ = v_reuseFailAlloc_107_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_105_; 
v___x_105_ = lean_array_uset(v_x_81_, v___x_101_, v___x_104_);
v_x_81_ = v___x_105_;
v_x_82_ = v_tail_85_;
goto _start;
}
}
}
else
{
return v_x_81_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2___redArg(lean_object* v_i_109_, lean_object* v_source_110_, lean_object* v_target_111_){
_start:
{
lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_112_ = lean_array_get_size(v_source_110_);
v___x_113_ = lean_nat_dec_lt(v_i_109_, v___x_112_);
if (v___x_113_ == 0)
{
lean_dec_ref(v_source_110_);
lean_dec(v_i_109_);
return v_target_111_;
}
else
{
lean_object* v_xs_114_; lean_object* v_es_115_; lean_object* v___x_116_; lean_object* v_source_117_; lean_object* v_target_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v_xs_114_ = lean_ensure_exclusive_array(v_source_110_);
v_es_115_ = lean_array_fget_borrowed(v_xs_114_, v_i_109_);
v___x_116_ = lean_box(0);
v_source_117_ = lean_array_fset_exclusive_no_dec(v_xs_114_, v_i_109_, v___x_116_);
v_target_118_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2_spec__3___redArg(v_target_111_, v_es_115_);
v___x_119_ = lean_unsigned_to_nat(1u);
v___x_120_ = lean_nat_add(v_i_109_, v___x_119_);
lean_dec(v_i_109_);
v_i_109_ = v___x_120_;
v_source_110_ = v_source_117_;
v_target_111_ = v_target_118_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1___redArg(lean_object* v_data_122_){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v_nbuckets_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_123_ = lean_array_get_size(v_data_122_);
v___x_124_ = lean_unsigned_to_nat(2u);
v_nbuckets_125_ = lean_nat_mul(v___x_123_, v___x_124_);
v___x_126_ = lean_unsigned_to_nat(0u);
v___x_127_ = lean_box(0);
v___x_128_ = lean_mk_array(v_nbuckets_125_, v___x_127_);
v___x_129_ = lean_array_propagate_mark(v_data_122_, v___x_128_);
v___x_130_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2___redArg(v___x_126_, v_data_122_, v___x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0(lean_object* v_freshTagId_131_, uint8_t v_kind_132_, lean_object* v_m_133_, lean_object* v_a_134_){
_start:
{
lean_object* v_size_135_; lean_object* v_buckets_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_188_; 
v_size_135_ = lean_ctor_get(v_m_133_, 0);
v_buckets_136_ = lean_ctor_get(v_m_133_, 1);
v_isSharedCheck_188_ = !lean_is_exclusive(v_m_133_);
if (v_isSharedCheck_188_ == 0)
{
v___x_138_ = v_m_133_;
v_isShared_139_ = v_isSharedCheck_188_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_buckets_136_);
lean_inc(v_size_135_);
lean_dec(v_m_133_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_188_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; uint64_t v___x_143_; uint64_t v_fold_144_; uint64_t v___x_145_; uint64_t v___x_146_; uint64_t v___x_147_; size_t v___x_148_; size_t v___x_149_; size_t v___x_150_; size_t v___x_151_; size_t v___x_152_; lean_object* v_bkt_153_; uint8_t v___x_154_; 
v___x_140_ = lean_array_get_size(v_buckets_136_);
v___x_141_ = l_Lean_Syntax_instHashableRange_hash(v_a_134_);
v___x_142_ = 32ULL;
v___x_143_ = lean_uint64_shift_right(v___x_141_, v___x_142_);
v_fold_144_ = lean_uint64_xor(v___x_141_, v___x_143_);
v___x_145_ = 16ULL;
v___x_146_ = lean_uint64_shift_right(v_fold_144_, v___x_145_);
v___x_147_ = lean_uint64_xor(v_fold_144_, v___x_146_);
v___x_148_ = lean_uint64_to_usize(v___x_147_);
v___x_149_ = lean_usize_of_nat(v___x_140_);
v___x_150_ = ((size_t)1ULL);
v___x_151_ = lean_usize_sub(v___x_149_, v___x_150_);
v___x_152_ = lean_usize_land(v___x_148_, v___x_151_);
v_bkt_153_ = lean_array_uget_borrowed(v_buckets_136_, v___x_152_);
v___x_154_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg(v_a_134_, v_bkt_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v_size_x27_160_; lean_object* v___x_161_; lean_object* v_buckets_x27_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_155_ = lean_unsigned_to_nat(1u);
v___x_156_ = lean_mk_empty_array_with_capacity(v___x_155_);
v___x_157_ = lean_array_push(v___x_156_, v_freshTagId_131_);
v___x_158_ = lean_box(v_kind_132_);
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_157_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
v_size_x27_160_ = lean_nat_add(v_size_135_, v___x_155_);
lean_dec(v_size_135_);
lean_inc(v_bkt_153_);
v___x_161_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_161_, 0, v_a_134_);
lean_ctor_set(v___x_161_, 1, v___x_159_);
lean_ctor_set(v___x_161_, 2, v_bkt_153_);
v_buckets_x27_162_ = lean_array_uset(v_buckets_136_, v___x_152_, v___x_161_);
v___x_163_ = lean_unsigned_to_nat(4u);
v___x_164_ = lean_nat_mul(v_size_x27_160_, v___x_163_);
v___x_165_ = lean_unsigned_to_nat(3u);
v___x_166_ = lean_nat_div(v___x_164_, v___x_165_);
lean_dec(v___x_164_);
v___x_167_ = lean_array_get_size(v_buckets_x27_162_);
v___x_168_ = lean_nat_dec_le(v___x_166_, v___x_167_);
lean_dec(v___x_166_);
if (v___x_168_ == 0)
{
lean_object* v_val_169_; lean_object* v___x_171_; 
v_val_169_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1___redArg(v_buckets_x27_162_);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v_val_169_);
lean_ctor_set(v___x_138_, 0, v_size_x27_160_);
v___x_171_ = v___x_138_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v_size_x27_160_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_val_169_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
else
{
lean_object* v___x_174_; 
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v_buckets_x27_162_);
lean_ctor_set(v___x_138_, 0, v_size_x27_160_);
v___x_174_ = v___x_138_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v_size_x27_160_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_buckets_x27_162_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
else
{
lean_object* v___x_176_; lean_object* v_buckets_x27_177_; lean_object* v_bkt_x27_178_; lean_object* v___y_180_; uint8_t v___x_185_; 
lean_inc(v_bkt_153_);
v___x_176_ = lean_box(0);
v_buckets_x27_177_ = lean_array_uset(v_buckets_136_, v___x_152_, v___x_176_);
lean_inc_ref(v_a_134_);
v_bkt_x27_178_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__2(v_freshTagId_131_, v_kind_132_, v_a_134_, v_bkt_153_);
v___x_185_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg(v_a_134_, v_bkt_x27_178_);
lean_dec_ref(v_a_134_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_unsigned_to_nat(1u);
v___x_187_ = lean_nat_sub(v_size_135_, v___x_186_);
lean_dec(v_size_135_);
v___y_180_ = v___x_187_;
goto v___jp_179_;
}
else
{
v___y_180_ = v_size_135_;
goto v___jp_179_;
}
v___jp_179_:
{
lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_181_ = lean_array_uset(v_buckets_x27_177_, v___x_152_, v_bkt_x27_178_);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v___x_181_);
lean_ctor_set(v___x_138_, 0, v___y_180_);
v___x_183_ = v___x_138_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___y_180_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v___x_181_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0___boxed(lean_object* v_freshTagId_189_, lean_object* v_kind_190_, lean_object* v_m_191_, lean_object* v_a_192_){
_start:
{
uint8_t v_kind_boxed_193_; lean_object* v_res_194_; 
v_kind_boxed_193_ = lean_unbox(v_kind_190_);
v_res_194_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0(v_freshTagId_189_, v_kind_boxed_193_, v_m_191_, v_a_192_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWithRange(lean_object* v_freshTagId_195_, lean_object* v_tags_196_, lean_object* v_doc_197_, lean_object* v_range_198_, uint8_t v_kind_199_){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v_doc_202_; lean_object* v_tags_203_; lean_object* v___x_204_; lean_object* v_freshTagId_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
lean_inc_n(v_freshTagId_195_, 2);
v___x_200_ = l_Lean_Fmt_Doc_tagged___override___redArg(v_freshTagId_195_, v_doc_197_);
v___x_201_ = lean_box(0);
v_doc_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_doc_202_, 0, v___x_200_);
lean_ctor_set(v_doc_202_, 1, v___x_201_);
v_tags_203_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0(v_freshTagId_195_, v_kind_199_, v_tags_196_, v_range_198_);
v___x_204_ = lean_unsigned_to_nat(1u);
v_freshTagId_205_ = lean_nat_add(v_freshTagId_195_, v___x_204_);
lean_dec(v_freshTagId_195_);
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v_tags_203_);
lean_ctor_set(v___x_206_, 1, v_doc_202_);
v___x_207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_207_, 0, v_freshTagId_205_);
lean_ctor_set(v___x_207_, 1, v___x_206_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWithRange___boxed(lean_object* v_freshTagId_208_, lean_object* v_tags_209_, lean_object* v_doc_210_, lean_object* v_range_211_, lean_object* v_kind_212_){
_start:
{
uint8_t v_kind_boxed_213_; lean_object* v_res_214_; 
v_kind_boxed_213_ = lean_unbox(v_kind_212_);
v_res_214_ = l_Lean_Fmt_TaggedDoc_taggedWithRange(v_freshTagId_208_, v_tags_209_, v_doc_210_, v_range_211_, v_kind_boxed_213_);
return v_res_214_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0(lean_object* v_00_u03b2_215_, lean_object* v_a_216_, lean_object* v_x_217_){
_start:
{
uint8_t v___x_218_; 
v___x_218_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___redArg(v_a_216_, v_x_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0___boxed(lean_object* v_00_u03b2_219_, lean_object* v_a_220_, lean_object* v_x_221_){
_start:
{
uint8_t v_res_222_; lean_object* v_r_223_; 
v_res_222_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__0(v_00_u03b2_219_, v_a_220_, v_x_221_);
lean_dec(v_x_221_);
lean_dec_ref(v_a_220_);
v_r_223_ = lean_box(v_res_222_);
return v_r_223_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1(lean_object* v_00_u03b2_224_, lean_object* v_data_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1___redArg(v_data_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_227_, lean_object* v_i_228_, lean_object* v_source_229_, lean_object* v_target_230_){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2___redArg(v_i_228_, v_source_229_, v_target_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_232_, lean_object* v_x_233_, lean_object* v_x_234_){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Fmt_TaggedDoc_taggedWithRange_spec__0_spec__1_spec__2_spec__3___redArg(v_x_233_, v_x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText___redArg(lean_object* v_doc_236_, lean_object* v_ref_237_, lean_object* v_a_238_){
_start:
{
uint8_t v___x_239_; lean_object* v___x_240_; 
v___x_239_ = 0;
v___x_240_ = l_Lean_Syntax_getRange_x3f(v_ref_237_, v___x_239_);
if (lean_obj_tag(v___x_240_) == 1)
{
lean_object* v_val_241_; lean_object* v_toBacktrackableState_242_; lean_object* v_shareCommonState_243_; lean_object* v_freshTagId_244_; lean_object* v_missingFormatters_245_; lean_object* v_partialFormatters_246_; lean_object* v_missingChoiceResolutions_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_267_; 
v_val_241_ = lean_ctor_get(v___x_240_, 0);
lean_inc(v_val_241_);
lean_dec_ref_known(v___x_240_, 1);
v_toBacktrackableState_242_ = lean_ctor_get(v_a_238_, 0);
v_shareCommonState_243_ = lean_ctor_get(v_a_238_, 1);
v_freshTagId_244_ = lean_ctor_get(v_a_238_, 2);
v_missingFormatters_245_ = lean_ctor_get(v_a_238_, 3);
v_partialFormatters_246_ = lean_ctor_get(v_a_238_, 4);
v_missingChoiceResolutions_247_ = lean_ctor_get(v_a_238_, 5);
v_isSharedCheck_267_ = !lean_is_exclusive(v_a_238_);
if (v_isSharedCheck_267_ == 0)
{
v___x_249_ = v_a_238_;
v_isShared_250_ = v_isSharedCheck_267_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_missingChoiceResolutions_247_);
lean_inc(v_partialFormatters_246_);
lean_inc(v_missingFormatters_245_);
lean_inc(v_freshTagId_244_);
lean_inc(v_shareCommonState_243_);
lean_inc(v_toBacktrackableState_242_);
lean_dec(v_a_238_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_267_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
uint8_t v___x_251_; lean_object* v___x_252_; lean_object* v_snd_253_; lean_object* v_fst_254_; lean_object* v_fst_255_; lean_object* v_snd_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_266_; 
v___x_251_ = 2;
v___x_252_ = l_Lean_Fmt_TaggedDoc_taggedWithRange(v_freshTagId_244_, v_toBacktrackableState_242_, v_doc_236_, v_val_241_, v___x_251_);
v_snd_253_ = lean_ctor_get(v___x_252_, 1);
lean_inc(v_snd_253_);
v_fst_254_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_fst_254_);
lean_dec_ref(v___x_252_);
v_fst_255_ = lean_ctor_get(v_snd_253_, 0);
v_snd_256_ = lean_ctor_get(v_snd_253_, 1);
v_isSharedCheck_266_ = !lean_is_exclusive(v_snd_253_);
if (v_isSharedCheck_266_ == 0)
{
v___x_258_ = v_snd_253_;
v_isShared_259_ = v_isSharedCheck_266_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_snd_256_);
lean_inc(v_fst_255_);
lean_dec(v_snd_253_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_266_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
lean_object* v___x_261_; 
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 2, v_fst_254_);
lean_ctor_set(v___x_249_, 0, v_fst_255_);
v___x_261_ = v___x_249_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_fst_255_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_shareCommonState_243_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_fst_254_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_missingFormatters_245_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_partialFormatters_246_);
lean_ctor_set(v_reuseFailAlloc_265_, 5, v_missingChoiceResolutions_247_);
v___x_261_ = v_reuseFailAlloc_265_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_263_; 
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 1, v___x_261_);
lean_ctor_set(v___x_258_, 0, v_snd_256_);
v___x_263_ = v___x_258_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_snd_256_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
}
else
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec(v___x_240_);
v___x_268_ = lean_box(0);
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v_doc_236_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_a_238_);
return v___x_270_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText___redArg___boxed(lean_object* v_doc_271_, lean_object* v_ref_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v_doc_271_, v_ref_272_, v_a_273_);
lean_dec(v_ref_272_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText(lean_object* v_doc_275_, lean_object* v_ref_276_, lean_object* v_a_277_, lean_object* v_a_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v_doc_275_, v_ref_276_, v_a_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedText___boxed(lean_object* v_doc_280_, lean_object* v_ref_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_Fmt_TaggedDoc_taggedText(v_doc_280_, v_ref_281_, v_a_282_, v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_ref_281_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___redArg(lean_object* v_doc_285_, lean_object* v_ref_286_, lean_object* v_a_287_){
_start:
{
uint8_t v___x_288_; lean_object* v___x_289_; 
v___x_288_ = 0;
v___x_289_ = l_Lean_Syntax_getRange_x3f(v_ref_286_, v___x_288_);
if (lean_obj_tag(v___x_289_) == 1)
{
lean_object* v_val_290_; lean_object* v_toBacktrackableState_291_; lean_object* v_shareCommonState_292_; lean_object* v_freshTagId_293_; lean_object* v_missingFormatters_294_; lean_object* v_partialFormatters_295_; lean_object* v_missingChoiceResolutions_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_316_; 
v_val_290_ = lean_ctor_get(v___x_289_, 0);
lean_inc(v_val_290_);
lean_dec_ref_known(v___x_289_, 1);
v_toBacktrackableState_291_ = lean_ctor_get(v_a_287_, 0);
v_shareCommonState_292_ = lean_ctor_get(v_a_287_, 1);
v_freshTagId_293_ = lean_ctor_get(v_a_287_, 2);
v_missingFormatters_294_ = lean_ctor_get(v_a_287_, 3);
v_partialFormatters_295_ = lean_ctor_get(v_a_287_, 4);
v_missingChoiceResolutions_296_ = lean_ctor_get(v_a_287_, 5);
v_isSharedCheck_316_ = !lean_is_exclusive(v_a_287_);
if (v_isSharedCheck_316_ == 0)
{
v___x_298_ = v_a_287_;
v_isShared_299_ = v_isSharedCheck_316_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_missingChoiceResolutions_296_);
lean_inc(v_partialFormatters_295_);
lean_inc(v_missingFormatters_294_);
lean_inc(v_freshTagId_293_);
lean_inc(v_shareCommonState_292_);
lean_inc(v_toBacktrackableState_291_);
lean_dec(v_a_287_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_316_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
uint8_t v___x_300_; lean_object* v___x_301_; lean_object* v_snd_302_; lean_object* v_fst_303_; lean_object* v_fst_304_; lean_object* v_snd_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_315_; 
v___x_300_ = 1;
v___x_301_ = l_Lean_Fmt_TaggedDoc_taggedWithRange(v_freshTagId_293_, v_toBacktrackableState_291_, v_doc_285_, v_val_290_, v___x_300_);
v_snd_302_ = lean_ctor_get(v___x_301_, 1);
lean_inc(v_snd_302_);
v_fst_303_ = lean_ctor_get(v___x_301_, 0);
lean_inc(v_fst_303_);
lean_dec_ref(v___x_301_);
v_fst_304_ = lean_ctor_get(v_snd_302_, 0);
v_snd_305_ = lean_ctor_get(v_snd_302_, 1);
v_isSharedCheck_315_ = !lean_is_exclusive(v_snd_302_);
if (v_isSharedCheck_315_ == 0)
{
v___x_307_ = v_snd_302_;
v_isShared_308_ = v_isSharedCheck_315_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_snd_305_);
lean_inc(v_fst_304_);
lean_dec(v_snd_302_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_315_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_310_; 
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 2, v_fst_303_);
lean_ctor_set(v___x_298_, 0, v_fst_304_);
v___x_310_ = v___x_298_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_fst_304_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_shareCommonState_292_);
lean_ctor_set(v_reuseFailAlloc_314_, 2, v_fst_303_);
lean_ctor_set(v_reuseFailAlloc_314_, 3, v_missingFormatters_294_);
lean_ctor_set(v_reuseFailAlloc_314_, 4, v_partialFormatters_295_);
lean_ctor_set(v_reuseFailAlloc_314_, 5, v_missingChoiceResolutions_296_);
v___x_310_ = v_reuseFailAlloc_314_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_312_; 
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 1, v___x_310_);
lean_ctor_set(v___x_307_, 0, v_snd_305_);
v___x_312_ = v___x_307_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_snd_305_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v___x_310_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
else
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
lean_dec(v___x_289_);
v___x_317_ = lean_box(0);
v___x_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_318_, 0, v_doc_285_);
lean_ctor_set(v___x_318_, 1, v___x_317_);
v___x_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
lean_ctor_set(v___x_319_, 1, v_a_287_);
return v___x_319_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___redArg___boxed(lean_object* v_doc_320_, lean_object* v_ref_321_, lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v_doc_320_, v_ref_321_, v_a_322_);
lean_dec(v_ref_321_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode(lean_object* v_doc_324_, lean_object* v_ref_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v_doc_324_, v_ref_325_, v_a_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___boxed(lean_object* v_doc_329_, lean_object* v_ref_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_Lean_Fmt_TaggedDoc_taggedNode(v_doc_329_, v_ref_330_, v_a_331_, v_a_332_);
lean_dec_ref(v_a_331_);
lean_dec(v_ref_330_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(lean_object* v_doc_334_, lean_object* v_ref_335_, lean_object* v_a_336_){
_start:
{
uint8_t v___x_337_; lean_object* v___x_338_; 
v___x_337_ = 0;
v___x_338_ = l_Lean_Syntax_getRange_x3f(v_ref_335_, v___x_337_);
if (lean_obj_tag(v___x_338_) == 1)
{
lean_object* v_val_339_; lean_object* v_toBacktrackableState_340_; lean_object* v_shareCommonState_341_; lean_object* v_freshTagId_342_; lean_object* v_missingFormatters_343_; lean_object* v_partialFormatters_344_; lean_object* v_missingChoiceResolutions_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_365_; 
v_val_339_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_val_339_);
lean_dec_ref_known(v___x_338_, 1);
v_toBacktrackableState_340_ = lean_ctor_get(v_a_336_, 0);
v_shareCommonState_341_ = lean_ctor_get(v_a_336_, 1);
v_freshTagId_342_ = lean_ctor_get(v_a_336_, 2);
v_missingFormatters_343_ = lean_ctor_get(v_a_336_, 3);
v_partialFormatters_344_ = lean_ctor_get(v_a_336_, 4);
v_missingChoiceResolutions_345_ = lean_ctor_get(v_a_336_, 5);
v_isSharedCheck_365_ = !lean_is_exclusive(v_a_336_);
if (v_isSharedCheck_365_ == 0)
{
v___x_347_ = v_a_336_;
v_isShared_348_ = v_isSharedCheck_365_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_missingChoiceResolutions_345_);
lean_inc(v_partialFormatters_344_);
lean_inc(v_missingFormatters_343_);
lean_inc(v_freshTagId_342_);
lean_inc(v_shareCommonState_341_);
lean_inc(v_toBacktrackableState_340_);
lean_dec(v_a_336_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_365_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
uint8_t v___x_349_; lean_object* v___x_350_; lean_object* v_snd_351_; lean_object* v_fst_352_; lean_object* v_fst_353_; lean_object* v_snd_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_364_; 
v___x_349_ = 3;
v___x_350_ = l_Lean_Fmt_TaggedDoc_taggedWithRange(v_freshTagId_342_, v_toBacktrackableState_340_, v_doc_334_, v_val_339_, v___x_349_);
v_snd_351_ = lean_ctor_get(v___x_350_, 1);
lean_inc(v_snd_351_);
v_fst_352_ = lean_ctor_get(v___x_350_, 0);
lean_inc(v_fst_352_);
lean_dec_ref(v___x_350_);
v_fst_353_ = lean_ctor_get(v_snd_351_, 0);
v_snd_354_ = lean_ctor_get(v_snd_351_, 1);
v_isSharedCheck_364_ = !lean_is_exclusive(v_snd_351_);
if (v_isSharedCheck_364_ == 0)
{
v___x_356_ = v_snd_351_;
v_isShared_357_ = v_isSharedCheck_364_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_snd_354_);
lean_inc(v_fst_353_);
lean_dec(v_snd_351_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_364_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_359_; 
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 2, v_fst_352_);
lean_ctor_set(v___x_347_, 0, v_fst_353_);
v___x_359_ = v___x_347_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_fst_353_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_shareCommonState_341_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_fst_352_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v_missingFormatters_343_);
lean_ctor_set(v_reuseFailAlloc_363_, 4, v_partialFormatters_344_);
lean_ctor_set(v_reuseFailAlloc_363_, 5, v_missingChoiceResolutions_345_);
v___x_359_ = v_reuseFailAlloc_363_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
lean_object* v___x_361_; 
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 1, v___x_359_);
lean_ctor_set(v___x_356_, 0, v_snd_354_);
v___x_361_ = v___x_356_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_snd_354_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v___x_359_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
}
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
lean_dec(v___x_338_);
v___x_366_ = lean_box(0);
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v_doc_334_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
lean_ctor_set(v___x_368_, 1, v_a_336_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___redArg___boxed(lean_object* v_doc_369_, lean_object* v_ref_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_369_, v_ref_370_, v_a_371_);
lean_dec(v_ref_370_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw(lean_object* v_doc_373_, lean_object* v_ref_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_373_, v_ref_374_, v_a_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___boxed(lean_object* v_doc_378_, lean_object* v_ref_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_Fmt_TaggedDoc_taggedRaw(v_doc_378_, v_ref_379_, v_a_380_, v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_ref_379_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(lean_object* v_doc_383_, lean_object* v_range_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_toBacktrackableState_386_; lean_object* v_shareCommonState_387_; lean_object* v_freshTagId_388_; lean_object* v_missingFormatters_389_; lean_object* v_partialFormatters_390_; lean_object* v_missingChoiceResolutions_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_411_; 
v_toBacktrackableState_386_ = lean_ctor_get(v_a_385_, 0);
v_shareCommonState_387_ = lean_ctor_get(v_a_385_, 1);
v_freshTagId_388_ = lean_ctor_get(v_a_385_, 2);
v_missingFormatters_389_ = lean_ctor_get(v_a_385_, 3);
v_partialFormatters_390_ = lean_ctor_get(v_a_385_, 4);
v_missingChoiceResolutions_391_ = lean_ctor_get(v_a_385_, 5);
v_isSharedCheck_411_ = !lean_is_exclusive(v_a_385_);
if (v_isSharedCheck_411_ == 0)
{
v___x_393_ = v_a_385_;
v_isShared_394_ = v_isSharedCheck_411_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_missingChoiceResolutions_391_);
lean_inc(v_partialFormatters_390_);
lean_inc(v_missingFormatters_389_);
lean_inc(v_freshTagId_388_);
lean_inc(v_shareCommonState_387_);
lean_inc(v_toBacktrackableState_386_);
lean_dec(v_a_385_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_411_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
uint8_t v___x_395_; lean_object* v___x_396_; lean_object* v_snd_397_; lean_object* v_fst_398_; lean_object* v_fst_399_; lean_object* v_snd_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_410_; 
v___x_395_ = 0;
v___x_396_ = l_Lean_Fmt_TaggedDoc_taggedWithRange(v_freshTagId_388_, v_toBacktrackableState_386_, v_doc_383_, v_range_384_, v___x_395_);
v_snd_397_ = lean_ctor_get(v___x_396_, 1);
lean_inc(v_snd_397_);
v_fst_398_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_fst_398_);
lean_dec_ref(v___x_396_);
v_fst_399_ = lean_ctor_get(v_snd_397_, 0);
v_snd_400_ = lean_ctor_get(v_snd_397_, 1);
v_isSharedCheck_410_ = !lean_is_exclusive(v_snd_397_);
if (v_isSharedCheck_410_ == 0)
{
v___x_402_ = v_snd_397_;
v_isShared_403_ = v_isSharedCheck_410_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_snd_400_);
lean_inc(v_fst_399_);
lean_dec(v_snd_397_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_410_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v___x_405_; 
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 2, v_fst_398_);
lean_ctor_set(v___x_393_, 0, v_fst_399_);
v___x_405_ = v___x_393_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_fst_399_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_shareCommonState_387_);
lean_ctor_set(v_reuseFailAlloc_409_, 2, v_fst_398_);
lean_ctor_set(v_reuseFailAlloc_409_, 3, v_missingFormatters_389_);
lean_ctor_set(v_reuseFailAlloc_409_, 4, v_partialFormatters_390_);
lean_ctor_set(v_reuseFailAlloc_409_, 5, v_missingChoiceResolutions_391_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_407_; 
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 1, v___x_405_);
lean_ctor_set(v___x_402_, 0, v_snd_400_);
v___x_407_ = v___x_402_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_snd_400_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v___x_405_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace(lean_object* v_doc_412_, lean_object* v_range_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(v_doc_412_, v_range_413_, v_a_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace___boxed(lean_object* v_doc_417_, lean_object* v_range_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Fmt_TaggedDoc_taggedWhitespace(v_doc_417_, v_range_418_, v_a_419_, v_a_420_);
lean_dec_ref(v_a_419_);
return v_res_421_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isTagged(lean_object* v_d_422_){
_start:
{
lean_object* v_doc_423_; 
v_doc_423_ = lean_ctor_get(v_d_422_, 0);
if (lean_obj_tag(v_doc_423_) == 3)
{
uint8_t v___x_424_; 
v___x_424_ = 1;
return v___x_424_;
}
else
{
uint8_t v___x_425_; 
v___x_425_ = 0;
return v___x_425_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isTagged___boxed(lean_object* v_d_426_){
_start:
{
uint8_t v_res_427_; lean_object* v_r_428_; 
v_res_427_ = l_Lean_Fmt_TaggedDoc_isTagged(v_d_426_);
lean_dec_ref(v_d_426_);
v_r_428_ = lean_box(v_res_427_);
return v_r_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_markMultiLineRaw(lean_object* v_d_429_){
_start:
{
lean_object* v_doc_430_; lean_object* v_metaData_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_440_; 
v_doc_430_ = lean_ctor_get(v_d_429_, 0);
v_metaData_431_ = lean_ctor_get(v_d_429_, 1);
v_isSharedCheck_440_ = !lean_is_exclusive(v_d_429_);
if (v_isSharedCheck_440_ == 0)
{
v___x_433_ = v_d_429_;
v_isShared_434_ = v_isSharedCheck_440_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_metaData_431_);
lean_inc(v_doc_430_);
lean_dec(v_d_429_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_440_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_438_; 
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = l_Lean_Fmt_Doc_tagged___override___redArg(v___x_435_, v_doc_430_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v___x_436_);
v___x_438_ = v___x_433_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v___x_436_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v_metaData_431_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag___redArg(lean_object* v_d_441_, lean_object* v_ref_442_, lean_object* v_a_443_){
_start:
{
uint8_t v___x_444_; 
v___x_444_ = l_Lean_Fmt_TaggedDoc_isTagged(v_d_441_);
if (v___x_444_ == 0)
{
lean_object* v_doc_445_; lean_object* v_metaData_446_; lean_object* v___x_447_; lean_object* v_a_448_; lean_object* v_a_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_465_; 
v_doc_445_ = lean_ctor_get(v_d_441_, 0);
lean_inc(v_doc_445_);
v_metaData_446_ = lean_ctor_get(v_d_441_, 1);
lean_inc(v_metaData_446_);
lean_dec_ref(v_d_441_);
v___x_447_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v_doc_445_, v_ref_442_, v_a_443_);
v_a_448_ = lean_ctor_get(v___x_447_, 0);
v_a_449_ = lean_ctor_get(v___x_447_, 1);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_465_ == 0)
{
v___x_451_ = v___x_447_;
v_isShared_452_ = v_isSharedCheck_465_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_a_449_);
lean_inc(v_a_448_);
lean_dec(v___x_447_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_465_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v_doc_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_463_; 
v_doc_453_ = lean_ctor_get(v_a_448_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v_a_448_);
if (v_isSharedCheck_463_ == 0)
{
lean_object* v_unused_464_; 
v_unused_464_ = lean_ctor_get(v_a_448_, 1);
lean_dec(v_unused_464_);
v___x_455_ = v_a_448_;
v_isShared_456_ = v_isSharedCheck_463_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_doc_453_);
lean_dec(v_a_448_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_463_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_458_; 
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 1, v_metaData_446_);
v___x_458_ = v___x_455_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_doc_453_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_metaData_446_);
v___x_458_ = v_reuseFailAlloc_462_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_object* v___x_460_; 
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 0, v___x_458_);
v___x_460_ = v___x_451_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_458_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_a_449_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
}
}
else
{
lean_object* v___x_466_; 
v___x_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_466_, 0, v_d_441_);
lean_ctor_set(v___x_466_, 1, v_a_443_);
return v___x_466_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag___redArg___boxed(lean_object* v_d_467_, lean_object* v_ref_468_, lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Lean_Fmt_TaggedDoc_tag___redArg(v_d_467_, v_ref_468_, v_a_469_);
lean_dec(v_ref_468_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag(lean_object* v_d_471_, lean_object* v_ref_472_, lean_object* v_a_473_, lean_object* v_a_474_){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_Fmt_TaggedDoc_tag___redArg(v_d_471_, v_ref_472_, v_a_474_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_tag___boxed(lean_object* v_d_476_, lean_object* v_ref_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Lean_Fmt_TaggedDoc_tag(v_d_476_, v_ref_477_, v_a_478_, v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_ref_477_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg___lam__0(lean_object* v_inst_481_, lean_object* v_x_482_){
_start:
{
lean_object* v_v_483_; lean_object* v___x_484_; 
v_v_483_ = lean_ctor_get(v_x_482_, 0);
v___x_484_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_v_483_, v_inst_481_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg___lam__0___boxed(lean_object* v_inst_485_, lean_object* v_x_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg___lam__0(v_inst_485_, v_x_486_);
lean_dec_ref(v_x_486_);
lean_dec(v_inst_485_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(lean_object* v_inst_488_, lean_object* v_d_489_){
_start:
{
lean_object* v_metaData_490_; lean_object* v___f_491_; lean_object* v___x_492_; 
v_metaData_490_ = lean_ctor_get(v_d_489_, 1);
lean_inc(v_metaData_490_);
lean_dec_ref(v_d_489_);
v___f_491_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_491_, 0, v_inst_488_);
v___x_492_ = l_List_findSome_x3f___redArg(v___f_491_, v_metaData_490_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f(lean_object* v_00_u03b1_493_, lean_object* v_inst_494_, lean_object* v_d_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v_inst_494_, v_d_495_);
return v___x_496_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__3(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_500_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__2));
v___x_501_ = lean_unsigned_to_nat(14u);
v___x_502_ = lean_unsigned_to_nat(22u);
v___x_503_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__1));
v___x_504_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__0));
v___x_505_ = l_mkPanicMessageWithDecl(v___x_504_, v___x_503_, v___x_502_, v___x_501_, v___x_500_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg(lean_object* v_inst_506_, lean_object* v_inst_507_, lean_object* v_propagate_508_, lean_object* v_v_509_, lean_object* v_f_510_){
_start:
{
lean_object* v___y_512_; lean_object* v___x_515_; 
v___x_515_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_v_509_, v_inst_507_);
if (!lean_is_scalar(v___x_515_))
{
lean_object* v_val_518_; 
v_val_518_ = lean_ctor_get(v___x_515_, 0);
lean_inc(v_val_518_);
lean_dec_ref_known(v___x_515_, 1);
v___y_512_ = v_val_518_;
goto v___jp_511_;
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___closed__3);
v___x_517_ = l_panic___redArg(v_inst_506_, v___x_516_);
v___y_512_ = v___x_517_;
goto v___jp_511_;
}
v___jp_511_:
{
lean_object* v_r_513_; lean_object* v___x_514_; 
v_r_513_ = lean_apply_2(v_propagate_508_, v___y_512_, v_f_510_);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v_inst_507_);
lean_ctor_set(v___x_514_, 1, v_r_513_);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg___boxed(lean_object* v_inst_519_, lean_object* v_inst_520_, lean_object* v_propagate_521_, lean_object* v_v_522_, lean_object* v_f_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg(v_inst_519_, v_inst_520_, v_propagate_521_, v_v_522_, v_f_523_);
lean_dec(v_v_522_);
lean_dec(v_inst_519_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic(lean_object* v_00_u03b1_525_, lean_object* v_inst_526_, lean_object* v_inst_527_, lean_object* v_propagate_528_, lean_object* v_v_529_, lean_object* v_f_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___redArg(v_inst_526_, v_inst_527_, v_propagate_528_, v_v_529_, v_f_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___boxed(lean_object* v_00_u03b1_532_, lean_object* v_inst_533_, lean_object* v_inst_534_, lean_object* v_propagate_535_, lean_object* v_v_536_, lean_object* v_f_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic(v_00_u03b1_532_, v_inst_533_, v_inst_534_, v_propagate_535_, v_v_536_, v_f_537_);
lean_dec(v_v_536_);
lean_dec(v_inst_533_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_addMetaData___redArg(lean_object* v_inst_539_, lean_object* v_inst_540_, lean_object* v_d_541_, lean_object* v_metaData_542_, lean_object* v_propagate_543_){
_start:
{
lean_object* v_doc_544_; lean_object* v_metaData_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_556_; 
v_doc_544_ = lean_ctor_get(v_d_541_, 0);
v_metaData_545_ = lean_ctor_get(v_d_541_, 1);
v_isSharedCheck_556_ = !lean_is_exclusive(v_d_541_);
if (v_isSharedCheck_556_ == 0)
{
v___x_547_ = v_d_541_;
v_isShared_548_ = v_isSharedCheck_556_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_metaData_545_);
lean_inc(v_doc_544_);
lean_dec(v_d_541_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_556_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_554_; 
lean_inc(v_inst_540_);
v___x_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_549_, 0, v_inst_540_);
lean_ctor_set(v___x_549_, 1, v_metaData_542_);
v___x_550_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_addMetaData_propagateDynamic___boxed), 6, 4);
lean_closure_set(v___x_550_, 0, lean_box(0));
lean_closure_set(v___x_550_, 1, v_inst_539_);
lean_closure_set(v___x_550_, 2, v_inst_540_);
lean_closure_set(v___x_550_, 3, v_propagate_543_);
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_549_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
v___x_552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
lean_ctor_set(v___x_552_, 1, v_metaData_545_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 1, v___x_552_);
v___x_554_ = v___x_547_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_doc_544_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v___x_552_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_addMetaData(lean_object* v_00_u03b1_557_, lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_d_560_, lean_object* v_metaData_561_, lean_object* v_propagate_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v_inst_558_, v_inst_559_, v_d_560_, v_metaData_561_, v_propagate_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_TaggedDoc_propagateMetaData_spec__0(lean_object* v_f_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
if (!lean_is_scalar(v_a_565_))
{
lean_object* v_head_568_; lean_object* v_tail_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_587_; 
v_head_568_ = lean_ctor_get(v_a_565_, 0);
v_tail_569_ = lean_ctor_get(v_a_565_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_a_565_);
if (v_isSharedCheck_587_ == 0)
{
v___x_571_ = v_a_565_;
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_tail_569_);
lean_inc(v_head_568_);
lean_dec(v_a_565_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v_v_573_; lean_object* v_propagate_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_586_; 
v_v_573_ = lean_ctor_get(v_head_568_, 0);
v_propagate_574_ = lean_ctor_get(v_head_568_, 1);
v_isSharedCheck_586_ = !lean_is_exclusive(v_head_568_);
if (v_isSharedCheck_586_ == 0)
{
v___x_576_ = v_head_568_;
v_isShared_577_ = v_isSharedCheck_586_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_propagate_574_);
lean_inc(v_v_573_);
lean_dec(v_head_568_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_586_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_578_; lean_object* v___x_580_; 
lean_inc(v_propagate_574_);
lean_inc_ref(v_f_564_);
v___x_578_ = lean_apply_2(v_propagate_574_, v_v_573_, v_f_564_);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_578_);
v___x_580_ = v___x_576_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_propagate_574_);
v___x_580_ = v_reuseFailAlloc_585_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_582_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 1, v_a_566_);
lean_ctor_set(v___x_571_, 0, v___x_580_);
v___x_582_ = v___x_571_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_584_, 1, v_a_566_);
v___x_582_ = v_reuseFailAlloc_584_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
v_a_565_ = v_tail_569_;
v_a_566_ = v___x_582_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_567_; 
lean_dec_ref(v_f_564_);
v___x_567_ = l_List_reverse___redArg(v_a_566_);
return v___x_567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateMetaData(lean_object* v_d_588_, lean_object* v_f_589_){
_start:
{
lean_object* v_doc_590_; lean_object* v_metaData_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_601_; 
v_doc_590_ = lean_ctor_get(v_d_588_, 0);
v_metaData_591_ = lean_ctor_get(v_d_588_, 1);
v_isSharedCheck_601_ = !lean_is_exclusive(v_d_588_);
if (v_isSharedCheck_601_ == 0)
{
v___x_593_ = v_d_588_;
v_isShared_594_ = v_isSharedCheck_601_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_metaData_591_);
lean_inc(v_doc_590_);
lean_dec(v_d_588_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_601_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_599_; 
lean_inc_ref(v_f_589_);
v___x_595_ = lean_apply_1(v_f_589_, v_doc_590_);
v___x_596_ = lean_box(0);
v___x_597_ = l_List_mapTR_loop___at___00Lean_Fmt_TaggedDoc_propagateMetaData_spec__0(v_f_589_, v_metaData_591_, v___x_596_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 1, v___x_597_);
lean_ctor_set(v___x_593_, 0, v___x_595_);
v___x_599_ = v___x_593_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v___x_595_);
lean_ctor_set(v_reuseFailAlloc_600_, 1, v___x_597_);
v___x_599_ = v_reuseFailAlloc_600_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
return v___x_599_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0(size_t v_sz_602_, size_t v_i_603_, lean_object* v_bs_604_){
_start:
{
uint8_t v___x_605_; 
v___x_605_ = lean_usize_dec_lt(v_i_603_, v_sz_602_);
if (v___x_605_ == 0)
{
return v_bs_604_;
}
else
{
lean_object* v_v_606_; lean_object* v_doc_607_; lean_object* v___x_608_; lean_object* v_bs_x27_609_; size_t v___x_610_; size_t v___x_611_; lean_object* v___x_612_; 
v_v_606_ = lean_array_uget_borrowed(v_bs_604_, v_i_603_);
v_doc_607_ = lean_ctor_get(v_v_606_, 0);
lean_inc(v_doc_607_);
v___x_608_ = lean_unsigned_to_nat(0u);
v_bs_x27_609_ = lean_array_uset(v_bs_604_, v_i_603_, v___x_608_);
v___x_610_ = ((size_t)1ULL);
v___x_611_ = lean_usize_add(v_i_603_, v___x_610_);
v___x_612_ = lean_array_uset(v_bs_x27_609_, v_i_603_, v_doc_607_);
v_i_603_ = v___x_611_;
v_bs_604_ = v___x_612_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0___boxed(lean_object* v_sz_614_, lean_object* v_i_615_, lean_object* v_bs_616_){
_start:
{
size_t v_sz_boxed_617_; size_t v_i_boxed_618_; lean_object* v_res_619_; 
v_sz_boxed_617_ = lean_unbox_usize(v_sz_614_);
lean_dec(v_sz_614_);
v_i_boxed_618_ = lean_unbox_usize(v_i_615_);
lean_dec(v_i_615_);
v_res_619_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0(v_sz_boxed_617_, v_i_boxed_618_, v_bs_616_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(lean_object* v_ds_620_, lean_object* v_f_621_){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; uint8_t v___x_624_; 
v___x_622_ = lean_array_get_size(v_ds_620_);
v___x_623_ = lean_unsigned_to_nat(1u);
v___x_624_ = lean_nat_dec_eq(v___x_622_, v___x_623_);
if (v___x_624_ == 0)
{
size_t v_sz_625_; size_t v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v_sz_625_ = lean_array_size(v_ds_620_);
v___x_626_ = ((size_t)0ULL);
v___x_627_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0(v_sz_625_, v___x_626_, v_ds_620_);
v___x_628_ = lean_apply_1(v_f_621_, v___x_627_);
v___x_629_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_628_);
return v___x_629_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
lean_dec_ref(v_f_621_);
v___x_630_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_631_ = lean_unsigned_to_nat(0u);
v___x_632_ = lean_array_get(v___x_630_, v_ds_620_, v___x_631_);
lean_dec_ref(v_ds_620_);
return v___x_632_;
}
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_failure___closed__0(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_box(0);
v___x_634_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_633_);
return v___x_634_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_failure(void){
_start:
{
lean_object* v___x_635_; 
v___x_635_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_failure___closed__0, &l_Lean_Fmt_TaggedDoc_failure___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_failure___closed__0);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_newline(lean_object* v_flattened_636_){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_637_ = l_Lean_Fmt_Doc_newline___override___redArg(v_flattened_636_);
v___x_638_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_637_);
return v___x_638_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_nl___closed__0(void){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_Fmt_Doc_nl___redArg();
return v___x_639_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_nl___closed__1(void){
_start:
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_nl___closed__0, &l_Lean_Fmt_TaggedDoc_nl___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_nl___closed__0);
v___x_641_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_640_);
return v___x_641_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_nl(void){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_nl___closed__1, &l_Lean_Fmt_TaggedDoc_nl___closed__1_once, _init_l_Lean_Fmt_TaggedDoc_nl___closed__1);
return v___x_642_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_break___closed__0(void){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Lean_Fmt_Doc_break___redArg();
return v___x_643_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_break___closed__1(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_break___closed__0, &l_Lean_Fmt_TaggedDoc_break___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_break___closed__0);
v___x_645_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_644_);
return v___x_645_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_break(void){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_break___closed__1, &l_Lean_Fmt_TaggedDoc_break___closed__1_once, _init_l_Lean_Fmt_TaggedDoc_break___closed__1);
return v___x_646_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_hardNl___closed__0(void){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_647_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_hardNl___closed__1(void){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_648_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_hardNl___closed__0, &l_Lean_Fmt_TaggedDoc_hardNl___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_hardNl___closed__0);
v___x_649_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_648_);
return v___x_649_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_hardNl(void){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_hardNl___closed__1, &l_Lean_Fmt_TaggedDoc_hardNl___closed__1_once, _init_l_Lean_Fmt_TaggedDoc_hardNl___closed__1);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text___redArg(lean_object* v_s_651_, lean_object* v_ref_652_, lean_object* v_a_653_){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = l_Lean_Fmt_Doc_text___override___redArg(v_s_651_);
v___x_655_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_654_, v_ref_652_, v_a_653_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text___redArg___boxed(lean_object* v_s_656_, lean_object* v_ref_657_, lean_object* v_a_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Lean_Fmt_TaggedDoc_text___redArg(v_s_656_, v_ref_657_, v_a_658_);
lean_dec(v_ref_657_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text(lean_object* v_s_660_, lean_object* v_ref_661_, lean_object* v_a_662_, lean_object* v_a_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = l_Lean_Fmt_TaggedDoc_text___redArg(v_s_660_, v_ref_661_, v_a_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_text___boxed(lean_object* v_s_665_, lean_object* v_ref_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_Lean_Fmt_TaggedDoc_text(v_s_665_, v_ref_666_, v_a_667_, v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_ref_666_);
return v_res_669_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_empty___closed__0(void){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_Lean_Fmt_Doc_empty___redArg();
return v___x_670_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_empty___closed__1(void){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_671_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_empty___closed__0, &l_Lean_Fmt_TaggedDoc_empty___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_empty___closed__0);
v___x_672_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_671_);
return v___x_672_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_empty(void){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_empty___closed__1, &l_Lean_Fmt_TaggedDoc_empty___closed__1_once, _init_l_Lean_Fmt_TaggedDoc_empty___closed__1);
return v___x_673_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_space___closed__1(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_space___closed__0));
v___x_676_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_675_);
return v___x_676_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_space___closed__2(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_space___closed__1, &l_Lean_Fmt_TaggedDoc_space___closed__1_once, _init_l_Lean_Fmt_TaggedDoc_space___closed__1);
v___x_678_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_677_);
return v___x_678_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_space(void){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_space___closed__2, &l_Lean_Fmt_TaggedDoc_space___closed__2_once, _init_l_Lean_Fmt_TaggedDoc_space___closed__2);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object* v_d_681_){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_682_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_nested___closed__0));
v___x_683_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_681_, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object* v_d_685_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_hardNested___closed__0));
v___x_687_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_685_, v___x_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_doublyNested(lean_object* v_d_688_){
_start:
{
lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_689_ = l_Lean_Fmt_TaggedDoc_nested(v_d_688_);
v___x_690_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_aligned(lean_object* v_d_691_){
_start:
{
lean_object* v_doc_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v_doc_692_ = lean_ctor_get(v_d_691_, 0);
lean_inc(v_doc_692_);
lean_dec_ref(v_d_691_);
v___x_693_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_doc_692_);
v___x_694_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unflattenable(lean_object* v_d_696_){
_start:
{
lean_object* v___f_697_; lean_object* v___x_698_; 
v___f_697_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_unflattenable___closed__0));
v___x_698_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_696_, v___f_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_flattened(lean_object* v_d_700_){
_start:
{
lean_object* v___f_701_; lean_object* v___x_702_; 
v___f_701_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_flattened___closed__0));
v___x_702_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_700_, v___f_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object* v_d_704_){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_maybeFlattened___closed__0));
v___x_706_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_704_, v___x_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented___lam__0(uint8_t v_onlyNonCumulative_707_, lean_object* v_d_708_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_707_, v_d_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented___lam__0___boxed(lean_object* v_onlyNonCumulative_710_, lean_object* v_d_711_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_712_; lean_object* v_res_713_; 
v_onlyNonCumulative_boxed_712_ = lean_unbox(v_onlyNonCumulative_710_);
v_res_713_ = l_Lean_Fmt_TaggedDoc_unindented___lam__0(v_onlyNonCumulative_boxed_712_, v_d_711_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented(lean_object* v_d_714_, uint8_t v_onlyNonCumulative_715_){
_start:
{
lean_object* v___x_716_; lean_object* v___f_717_; lean_object* v___x_718_; 
v___x_716_ = lean_box(v_onlyNonCumulative_715_);
v___f_717_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_unindented___lam__0___boxed), 2, 1);
lean_closure_set(v___f_717_, 0, v___x_716_);
v___x_718_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_714_, v___f_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_unindented___boxed(lean_object* v_d_719_, lean_object* v_onlyNonCumulative_720_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_721_; lean_object* v_res_722_; 
v_onlyNonCumulative_boxed_721_ = lean_unbox(v_onlyNonCumulative_720_);
v_res_722_ = l_Lean_Fmt_TaggedDoc_unindented(v_d_719_, v_onlyNonCumulative_boxed_721_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_final(lean_object* v_d_724_){
_start:
{
lean_object* v___f_725_; lean_object* v___x_726_; 
v___f_725_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_final___closed__0));
v___x_726_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_724_, v___f_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_initial(lean_object* v_d_728_){
_start:
{
lean_object* v___f_729_; lean_object* v___x_730_; 
v___f_729_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_initial___closed__0));
v___x_730_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_728_, v___f_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_free(lean_object* v_d_732_){
_start:
{
lean_object* v___f_733_; lean_object* v___x_734_; 
v___f_733_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_free___closed__0));
v___x_734_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_732_, v___f_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_guarded___lam__0(lean_object* v_p_735_, lean_object* v_d_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Lean_Fmt_Doc_guarded___override___redArg(v_p_735_, v_d_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_guarded(lean_object* v_p_738_, lean_object* v_d_739_){
_start:
{
lean_object* v___f_740_; lean_object* v___x_741_; 
v___f_740_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_guarded___lam__0), 2, 1);
lean_closure_set(v___f_740_, 0, v_p_738_);
v___x_741_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_739_, v___f_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withFailureFallbackPenalty___lam__0(lean_object* v_amount_742_, lean_object* v_d_743_){
_start:
{
lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_744_ = l_Lean_Fmt_DefaultCost_ofFailureFallbackPenalty___redArg(v_amount_742_);
v___x_745_ = l_Lean_Fmt_Doc_costing___override___redArg(v___x_744_, v_d_743_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withFailureFallbackPenalty(lean_object* v_d_746_, lean_object* v_amount_747_){
_start:
{
lean_object* v___f_748_; lean_object* v___x_749_; 
v___f_748_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_withFailureFallbackPenalty___lam__0), 2, 1);
lean_closure_set(v___f_748_, 0, v_amount_747_);
v___x_749_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_746_, v___f_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty___lam__0(lean_object* v_amount_750_, lean_object* v_d_751_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = l_Lean_Fmt_DefaultCost_ofOverflowFallbackPenalty___redArg(v_amount_750_);
v___x_753_ = l_Lean_Fmt_Doc_costing___override___redArg(v___x_752_, v_d_751_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty(lean_object* v_d_754_, lean_object* v_amount_755_){
_start:
{
lean_object* v___f_756_; lean_object* v___x_757_; 
v___f_756_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty___lam__0), 2, 1);
lean_closure_set(v___f_756_, 0, v_amount_755_);
v___x_757_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_754_, v___f_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty___lam__0(lean_object* v_amount_758_, lean_object* v_d_759_){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_760_ = l_Lean_Fmt_DefaultCost_ofHeightFallbackPenalty___redArg(v_amount_758_);
v___x_761_ = l_Lean_Fmt_Doc_costing___override___redArg(v___x_760_, v_d_759_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty(lean_object* v_d_762_, lean_object* v_amount_763_){
_start:
{
lean_object* v___f_764_; lean_object* v___x_765_; 
v___f_764_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty___lam__0), 2, 1);
lean_closure_set(v___f_764_, 0, v_amount_763_);
v___x_765_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_d_762_, v___f_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_either(lean_object* v_a_766_, lean_object* v_b_767_){
_start:
{
lean_object* v_doc_768_; lean_object* v_doc_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v_doc_768_ = lean_ctor_get(v_a_766_, 0);
lean_inc(v_doc_768_);
lean_dec_ref(v_a_766_);
v_doc_769_ = lean_ctor_get(v_b_767_, 0);
lean_inc(v_doc_769_);
lean_dec_ref(v_b_767_);
v___x_770_ = l_Lean_Fmt_Doc_either___override___redArg(v_doc_768_, v_doc_769_);
v___x_771_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_oneOf(lean_object* v_ds_773_){
_start:
{
lean_object* v___f_774_; lean_object* v___x_775_; 
v___f_774_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_oneOf___closed__0));
v___x_775_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_773_, v___f_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnFailure(lean_object* v_d_776_, lean_object* v_fallback_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_778_ = lean_unsigned_to_nat(1u);
v___x_779_ = l_Lean_Fmt_TaggedDoc_withFailureFallbackPenalty(v_fallback_777_, v___x_778_);
v___x_780_ = lean_unsigned_to_nat(2u);
v___x_781_ = lean_mk_empty_array_with_capacity(v___x_780_);
v___x_782_ = lean_array_push(v___x_781_, v_d_776_);
v___x_783_ = lean_array_push(v___x_782_, v___x_779_);
v___x_784_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnOverflow(lean_object* v_d_785_, lean_object* v_fallback_786_){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_787_ = lean_unsigned_to_nat(1u);
v___x_788_ = l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty(v_fallback_786_, v___x_787_);
v___x_789_ = lean_unsigned_to_nat(2u);
v___x_790_ = lean_mk_empty_array_with_capacity(v___x_789_);
v___x_791_ = lean_array_push(v___x_790_, v_d_785_);
v___x_792_ = lean_array_push(v___x_791_, v___x_788_);
v___x_793_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_792_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnHeight(lean_object* v_d_794_, lean_object* v_fallback_795_){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_796_ = lean_unsigned_to_nat(1u);
v___x_797_ = l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty(v_fallback_795_, v___x_796_);
v___x_798_ = lean_unsigned_to_nat(2u);
v___x_799_ = lean_mk_empty_array_with_capacity(v___x_798_);
v___x_800_ = lean_array_push(v___x_799_, v_d_794_);
v___x_801_ = lean_array_push(v___x_800_, v___x_797_);
v___x_802_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_801_);
return v___x_802_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_softSpace___closed__0(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_803_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_804_ = l_Lean_Fmt_TaggedDoc_space;
v___x_805_ = lean_unsigned_to_nat(2u);
v___x_806_ = lean_mk_empty_array_with_capacity(v___x_805_);
v___x_807_ = lean_array_push(v___x_806_, v___x_804_);
v___x_808_ = lean_array_push(v___x_807_, v___x_803_);
return v___x_808_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_softSpace___closed__1(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_softSpace___closed__0, &l_Lean_Fmt_TaggedDoc_softSpace___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_softSpace___closed__0);
v___x_810_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_809_);
return v___x_810_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_softSpace(void){
_start:
{
lean_object* v___x_811_; 
v___x_811_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_softSpace___closed__1, &l_Lean_Fmt_TaggedDoc_softSpace___closed__1_once, _init_l_Lean_Fmt_TaggedDoc_softSpace___closed__1);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_append(lean_object* v_a_812_, lean_object* v_b_813_){
_start:
{
lean_object* v_doc_814_; lean_object* v_doc_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v_doc_814_ = lean_ctor_get(v_a_812_, 0);
lean_inc(v_doc_814_);
lean_dec_ref(v_a_812_);
v_doc_815_ = lean_ctor_get(v_b_813_, 0);
lean_inc(v_doc_815_);
lean_dec_ref(v_b_813_);
v___x_816_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_814_, v_doc_815_);
v___x_817_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_join(lean_object* v_ds_819_){
_start:
{
lean_object* v___f_820_; lean_object* v___x_821_; 
v___f_820_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_join___closed__0));
v___x_821_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_819_, v___f_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_joinUsing___lam__0(lean_object* v_sep_822_, lean_object* v_x_823_){
_start:
{
lean_object* v_doc_824_; lean_object* v___x_825_; 
v_doc_824_ = lean_ctor_get(v_sep_822_, 0);
lean_inc(v_doc_824_);
lean_dec_ref(v_sep_822_);
v___x_825_ = l_Lean_Fmt_Doc_joinUsing___redArg(v_doc_824_, v_x_823_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_joinUsing(lean_object* v_sep_826_, lean_object* v_ds_827_){
_start:
{
lean_object* v___f_828_; lean_object* v___x_829_; 
v___f_828_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_joinUsing___lam__0), 2, 1);
lean_closure_set(v___f_828_, 0, v_sep_826_);
v___x_829_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_827_, v___f_828_);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith___lam__0(lean_object* v_sep_830_, lean_object* v_i_831_){
_start:
{
lean_object* v___x_832_; lean_object* v_flat_833_; lean_object* v_broken_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_843_; 
v___x_832_ = lean_apply_1(v_sep_830_, v_i_831_);
v_flat_833_ = lean_ctor_get(v___x_832_, 0);
v_broken_834_ = lean_ctor_get(v___x_832_, 1);
v_isSharedCheck_843_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_843_ == 0)
{
v___x_836_ = v___x_832_;
v_isShared_837_ = v_isSharedCheck_843_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_broken_834_);
lean_inc(v_flat_833_);
lean_dec(v___x_832_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_843_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_doc_838_; lean_object* v_doc_839_; lean_object* v___x_841_; 
v_doc_838_ = lean_ctor_get(v_flat_833_, 0);
lean_inc(v_doc_838_);
lean_dec(v_flat_833_);
v_doc_839_ = lean_ctor_get(v_broken_834_, 0);
lean_inc(v_doc_839_);
lean_dec(v_broken_834_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v_doc_839_);
lean_ctor_set(v___x_836_, 0, v_doc_838_);
v___x_841_ = v___x_836_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_doc_838_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_doc_839_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith___lam__1(lean_object* v___f_844_, lean_object* v_x_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_Fmt_Doc_fillWith___redArg(v_x_845_, v___f_844_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith___lam__1___boxed(lean_object* v___f_847_, lean_object* v_x_848_){
_start:
{
lean_object* v_res_849_; 
v_res_849_ = l_Lean_Fmt_TaggedDoc_fillWith___lam__1(v___f_847_, v_x_848_);
lean_dec_ref(v_x_848_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWith(lean_object* v_ds_850_, lean_object* v_sep_851_){
_start:
{
lean_object* v___f_852_; lean_object* v___f_853_; lean_object* v___x_854_; 
v___f_852_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillWith___lam__0), 2, 1);
lean_closure_set(v___f_852_, 0, v_sep_851_);
v___f_853_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillWith___lam__1___boxed), 2, 1);
lean_closure_set(v___f_853_, 0, v___f_852_);
v___x_854_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_850_, v___f_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fill(lean_object* v_ds_856_){
_start:
{
lean_object* v___f_857_; lean_object* v___x_858_; 
v___f_857_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_fill___closed__0));
v___x_858_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_856_, v___f_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping___lam__0(lean_object* v_wrap_859_, lean_object* v_d_860_){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v_doc_863_; 
v___x_861_ = l_Lean_Fmt_TaggedDoc_untagged(v_d_860_);
v___x_862_ = lean_apply_1(v_wrap_859_, v___x_861_);
v_doc_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_doc_863_);
lean_dec_ref(v___x_862_);
return v_doc_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping___lam__1(lean_object* v___f_864_, lean_object* v_x_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_Lean_Fmt_Doc_fillWrapping___redArg(v_x_865_, v___f_864_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping(lean_object* v_ds_867_, lean_object* v_wrap_868_){
_start:
{
lean_object* v___f_869_; lean_object* v___f_870_; lean_object* v___x_871_; 
v___f_869_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillWrapping___lam__0), 2, 1);
lean_closure_set(v___f_869_, 0, v_wrap_868_);
v___f_870_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillWrapping___lam__1), 2, 1);
lean_closure_set(v___f_870_, 0, v___f_869_);
v___x_871_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_867_, v___f_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpace(lean_object* v_ds_873_){
_start:
{
lean_object* v___f_874_; lean_object* v___x_875_; 
v___f_874_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_fillUsingSpace___closed__0));
v___x_875_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_873_, v___f_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping___lam__1(lean_object* v___f_876_, lean_object* v_x_877_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(v_x_877_, v___f_876_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping(lean_object* v_ds_879_, lean_object* v_wrap_880_){
_start:
{
lean_object* v___f_881_; lean_object* v___f_882_; lean_object* v___x_883_; 
v___f_881_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillWrapping___lam__0), 2, 1);
lean_closure_set(v___f_881_, 0, v_wrap_880_);
v___f_882_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping___lam__1), 2, 1);
lean_closure_set(v___f_882_, 0, v___f_881_);
v___x_883_ = l_Lean_Fmt_TaggedDoc_propagateArrayMetaData(v_ds_879_, v___f_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__1(lean_object* v_as_884_, size_t v_i_885_, size_t v_stop_886_, lean_object* v_b_887_){
_start:
{
uint8_t v___x_888_; 
v___x_888_ = lean_usize_dec_eq(v_i_885_, v_stop_886_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; lean_object* v___x_890_; size_t v___x_891_; size_t v___x_892_; 
v___x_889_ = lean_array_uget_borrowed(v_as_884_, v_i_885_);
v___x_890_ = l_Array_append___redArg(v_b_887_, v___x_889_);
v___x_891_ = ((size_t)1ULL);
v___x_892_ = lean_usize_add(v_i_885_, v___x_891_);
v_i_885_ = v___x_892_;
v_b_887_ = v___x_890_;
goto _start;
}
else
{
return v_b_887_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__1___boxed(lean_object* v_as_894_, lean_object* v_i_895_, lean_object* v_stop_896_, lean_object* v_b_897_){
_start:
{
size_t v_i_boxed_898_; size_t v_stop_boxed_899_; lean_object* v_res_900_; 
v_i_boxed_898_ = lean_unbox_usize(v_i_895_);
lean_dec(v_i_895_);
v_stop_boxed_899_ = lean_unbox_usize(v_stop_896_);
lean_dec(v_stop_896_);
v_res_900_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__1(v_as_894_, v_i_boxed_898_, v_stop_boxed_899_, v_b_897_);
lean_dec_ref(v_as_894_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__0(size_t v_sz_901_, size_t v_i_902_, lean_object* v_bs_903_){
_start:
{
uint8_t v___x_904_; 
v___x_904_ = lean_usize_dec_lt(v_i_902_, v_sz_901_);
if (v___x_904_ == 0)
{
return v_bs_903_;
}
else
{
lean_object* v_v_905_; lean_object* v___x_906_; lean_object* v_bs_x27_907_; size_t v_sz_908_; size_t v___x_909_; lean_object* v___x_910_; size_t v___x_911_; size_t v___x_912_; lean_object* v___x_913_; 
v_v_905_ = lean_array_uget(v_bs_903_, v_i_902_);
v___x_906_ = lean_unsigned_to_nat(0u);
v_bs_x27_907_ = lean_array_uset(v_bs_903_, v_i_902_, v___x_906_);
v_sz_908_ = lean_array_size(v_v_905_);
v___x_909_ = ((size_t)0ULL);
v___x_910_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_propagateArrayMetaData_spec__0(v_sz_908_, v___x_909_, v_v_905_);
v___x_911_ = ((size_t)1ULL);
v___x_912_ = lean_usize_add(v_i_902_, v___x_911_);
v___x_913_ = lean_array_uset(v_bs_x27_907_, v_i_902_, v___x_910_);
v_i_902_ = v___x_912_;
v_bs_903_ = v___x_913_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__0___boxed(lean_object* v_sz_915_, lean_object* v_i_916_, lean_object* v_bs_917_){
_start:
{
size_t v_sz_boxed_918_; size_t v_i_boxed_919_; lean_object* v_res_920_; 
v_sz_boxed_918_ = lean_unbox_usize(v_sz_915_);
lean_dec(v_sz_915_);
v_i_boxed_919_ = lean_unbox_usize(v_i_916_);
lean_dec(v_i_916_);
v_res_920_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__0(v_sz_boxed_918_, v_i_boxed_919_, v_bs_917_);
return v_res_920_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__0(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_921_ = lean_unsigned_to_nat(1u);
v___x_922_ = l_Lean_Fmt_DefaultCost_ofHeightFallbackPenalty___redArg(v___x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries(lean_object* v_dss_925_){
_start:
{
lean_object* v___x_926_; lean_object* v___y_928_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_926_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_940_ = lean_unsigned_to_nat(0u);
v___x_941_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__1));
v___x_942_ = lean_array_get_size(v_dss_925_);
v___x_943_ = lean_nat_dec_lt(v___x_940_, v___x_942_);
if (v___x_943_ == 0)
{
v___y_928_ = v___x_941_;
goto v___jp_927_;
}
else
{
size_t v___x_944_; size_t v___x_945_; lean_object* v___x_946_; 
v___x_944_ = ((size_t)0ULL);
v___x_945_ = lean_usize_of_nat(v___x_942_);
v___x_946_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__1(v_dss_925_, v___x_944_, v___x_945_, v___x_941_);
v___y_928_ = v___x_946_;
goto v___jp_927_;
}
v___jp_927_:
{
lean_object* v___x_929_; lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_929_ = lean_array_get_size(v___y_928_);
v___x_930_ = lean_unsigned_to_nat(1u);
v___x_931_ = lean_nat_dec_eq(v___x_929_, v___x_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; size_t v_sz_933_; size_t v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
lean_dec_ref(v___y_928_);
v___x_932_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__0, &l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries___closed__0);
v_sz_933_ = lean_array_size(v_dss_925_);
v___x_934_ = ((size_t)0ULL);
v___x_935_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries_spec__0(v_sz_933_, v___x_934_, v_dss_925_);
v___x_936_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v___x_932_, v___x_935_);
lean_dec_ref(v___x_935_);
v___x_937_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_936_);
return v___x_937_;
}
else
{
lean_object* v___x_938_; lean_object* v___x_939_; 
lean_dec_ref(v_dss_925_);
v___x_938_ = lean_unsigned_to_nat(0u);
v___x_939_ = lean_array_get(v___x_926_, v___y_928_, v___x_938_);
lean_dec_ref(v___y_928_);
return v___x_939_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0(size_t v_sz_947_, size_t v_i_948_, lean_object* v_bs_949_){
_start:
{
uint8_t v___x_950_; 
v___x_950_ = lean_usize_dec_lt(v_i_948_, v_sz_947_);
if (v___x_950_ == 0)
{
return v_bs_949_;
}
else
{
lean_object* v_v_951_; lean_object* v_v_952_; uint8_t v_allowFill_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_967_; 
v_v_951_ = lean_array_uget(v_bs_949_, v_i_948_);
v_v_952_ = lean_ctor_get(v_v_951_, 0);
v_allowFill_953_ = lean_ctor_get_uint8(v_v_951_, sizeof(void*)*1);
v_isSharedCheck_967_ = !lean_is_exclusive(v_v_951_);
if (v_isSharedCheck_967_ == 0)
{
v___x_955_ = v_v_951_;
v_isShared_956_ = v_isSharedCheck_967_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_v_952_);
lean_dec(v_v_951_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_967_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v_doc_957_; lean_object* v___x_958_; lean_object* v_bs_x27_959_; lean_object* v___x_961_; 
v_doc_957_ = lean_ctor_get(v_v_952_, 0);
lean_inc(v_doc_957_);
lean_dec(v_v_952_);
v___x_958_ = lean_unsigned_to_nat(0u);
v_bs_x27_959_ = lean_array_uset(v_bs_949_, v_i_948_, v___x_958_);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 0, v_doc_957_);
v___x_961_ = v___x_955_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_doc_957_);
lean_ctor_set_uint8(v_reuseFailAlloc_966_, sizeof(void*)*1, v_allowFill_953_);
v___x_961_ = v_reuseFailAlloc_966_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
size_t v___x_962_; size_t v___x_963_; lean_object* v___x_964_; 
v___x_962_ = ((size_t)1ULL);
v___x_963_ = lean_usize_add(v_i_948_, v___x_962_);
v___x_964_ = lean_array_uset(v_bs_x27_959_, v_i_948_, v___x_961_);
v_i_948_ = v___x_963_;
v_bs_949_ = v___x_964_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0___boxed(lean_object* v_sz_968_, lean_object* v_i_969_, lean_object* v_bs_970_){
_start:
{
size_t v_sz_boxed_971_; size_t v_i_boxed_972_; lean_object* v_res_973_; 
v_sz_boxed_971_ = lean_unbox_usize(v_sz_968_);
lean_dec(v_sz_968_);
v_i_boxed_972_ = lean_unbox_usize(v_i_969_);
lean_dec(v_i_969_);
v_res_973_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0(v_sz_boxed_971_, v_i_boxed_972_, v_bs_970_);
return v_res_973_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0(void){
_start:
{
lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_974_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_975_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v___x_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace(lean_object* v_ds_976_){
_start:
{
lean_object* v___x_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_977_ = lean_array_get_size(v_ds_976_);
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_nat_dec_eq(v___x_977_, v___x_978_);
if (v___x_979_ == 0)
{
size_t v_sz_980_; size_t v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v_sz_980_ = lean_array_size(v_ds_976_);
v___x_981_ = ((size_t)0ULL);
v___x_982_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0(v_sz_980_, v___x_981_, v_ds_976_);
v___x_983_ = l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(v___x_982_);
v___x_984_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_983_);
return v___x_984_;
}
else
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v_v_988_; 
v___x_985_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0, &l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0);
v___x_986_ = lean_unsigned_to_nat(0u);
v___x_987_ = lean_array_get(v___x_985_, v_ds_976_, v___x_986_);
lean_dec_ref(v_ds_976_);
v_v_988_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_v_988_);
lean_dec(v___x_987_);
return v_v_988_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpaceWrapping(lean_object* v_ds_989_, lean_object* v_wrap_990_){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_991_ = lean_array_get_size(v_ds_989_);
v___x_992_ = lean_unsigned_to_nat(1u);
v___x_993_ = lean_nat_dec_eq(v___x_991_, v___x_992_);
if (v___x_993_ == 0)
{
lean_object* v___f_994_; size_t v_sz_995_; size_t v___x_996_; lean_object* v_ds_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___f_994_ = lean_alloc_closure((void*)(l_Lean_Fmt_TaggedDoc_fillWrapping___lam__0), 2, 1);
lean_closure_set(v___f_994_, 0, v_wrap_990_);
v_sz_995_ = lean_array_size(v_ds_989_);
v___x_996_ = ((size_t)0ULL);
v_ds_997_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_TaggedDoc_fillSomeUsingSpace_spec__0(v_sz_995_, v___x_996_, v_ds_989_);
v___x_998_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(v_ds_997_, v___f_994_);
v___x_999_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_998_);
return v___x_999_;
}
else
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v_v_1003_; 
lean_dec_ref(v_wrap_990_);
v___x_1000_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0, &l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace___closed__0);
v___x_1001_ = lean_unsigned_to_nat(0u);
v___x_1002_ = lean_array_get(v___x_1000_, v_ds_989_, v___x_1001_);
lean_dec_ref(v_ds_989_);
v_v_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_v_1003_);
lean_dec(v___x_1002_);
return v_v_1003_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object* v_d_1004_){
_start:
{
lean_object* v_doc_1005_; uint8_t v___x_1006_; 
v_doc_1005_ = lean_ctor_get(v_d_1004_, 0);
v___x_1006_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isAlwaysEmpty___boxed(lean_object* v_d_1007_){
_start:
{
uint8_t v_res_1008_; lean_object* v_r_1009_; 
v_res_1008_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_d_1007_);
lean_dec_ref(v_d_1007_);
v_r_1009_ = lean_box(v_res_1008_);
return v_r_1009_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysNonEmpty(lean_object* v_d_1010_){
_start:
{
lean_object* v_doc_1011_; uint8_t v___x_1012_; 
v_doc_1011_ = lean_ctor_get(v_d_1010_, 0);
v___x_1012_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_doc_1011_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isAlwaysNonEmpty___boxed(lean_object* v_d_1013_){
_start:
{
uint8_t v_res_1014_; lean_object* v_r_1015_; 
v_res_1014_ = l_Lean_Fmt_TaggedDoc_isAlwaysNonEmpty(v_d_1013_);
lean_dec_ref(v_d_1013_);
v_r_1015_ = lean_box(v_res_1014_);
return v_r_1015_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isCompoundAtomic(lean_object* v_d_1016_){
_start:
{
lean_object* v_doc_1017_; uint8_t v___x_1018_; 
v_doc_1017_ = lean_ctor_get(v_d_1016_, 0);
v___x_1018_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_doc_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isCompoundAtomic___boxed(lean_object* v_d_1019_){
_start:
{
uint8_t v_res_1020_; lean_object* v_r_1021_; 
v_res_1020_ = l_Lean_Fmt_TaggedDoc_isCompoundAtomic(v_d_1019_);
lean_dec_ref(v_d_1019_);
v_r_1021_ = lean_box(v_res_1020_);
return v_r_1021_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isAtomic(lean_object* v_d_1022_){
_start:
{
lean_object* v_doc_1023_; uint8_t v___x_1024_; 
v_doc_1023_ = lean_ctor_get(v_d_1022_, 0);
v___x_1024_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_doc_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isAtomic___boxed(lean_object* v_d_1025_){
_start:
{
uint8_t v_res_1026_; lean_object* v_r_1027_; 
v_res_1026_ = l_Lean_Fmt_TaggedDoc_isAtomic(v_d_1025_);
lean_dec_ref(v_d_1025_);
v_r_1027_ = lean_box(v_res_1026_);
return v_r_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instAppend___lam__0(lean_object* v_a_1028_, lean_object* v_b_1029_){
_start:
{
uint8_t v___x_1030_; 
v___x_1030_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1028_);
if (v___x_1030_ == 0)
{
uint8_t v___x_1031_; 
v___x_1031_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_b_1029_);
if (v___x_1031_ == 0)
{
lean_object* v_doc_1032_; lean_object* v_doc_1033_; uint8_t v___x_1034_; 
v_doc_1032_ = lean_ctor_get(v_a_1028_, 0);
lean_inc(v_doc_1032_);
lean_dec_ref(v_a_1028_);
v_doc_1033_ = lean_ctor_get(v_b_1029_, 0);
lean_inc(v_doc_1033_);
lean_dec_ref(v_b_1029_);
v___x_1034_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1032_);
if (v___x_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1036_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1032_, v_doc_1033_);
v___x_1037_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1036_);
return v___x_1037_;
}
else
{
lean_object* v___x_1038_; 
lean_dec(v_doc_1033_);
v___x_1038_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1032_);
return v___x_1038_;
}
}
else
{
lean_object* v___x_1039_; 
lean_dec(v_doc_1032_);
v___x_1039_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1033_);
return v___x_1039_;
}
}
else
{
lean_dec_ref(v_b_1029_);
return v_a_1028_;
}
}
else
{
lean_dec_ref(v_a_1028_);
return v_b_1029_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorIdx___impl(uint8_t v_x_1042_){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_box(v_x_1042_);
v___x_1044_ = lean_obj_tag_nat(v___x_1043_);
lean_dec(v___x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorIdx___impl___boxed(lean_object* v_x_1045_){
_start:
{
uint8_t v_x_4__boxed_1046_; lean_object* v_res_1047_; 
v_x_4__boxed_1046_ = lean_unbox(v_x_1045_);
v_res_1047_ = l_Lean_Fmt_TaggedDoc_StickynessKind_ctorIdx___impl(v_x_4__boxed_1046_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___redArg(lean_object* v_k_1048_){
_start:
{
lean_inc(v_k_1048_);
return v_k_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___redArg___boxed(lean_object* v_k_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___redArg(v_k_1049_);
lean_dec(v_k_1049_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim(lean_object* v_motive_1051_, lean_object* v_ctorIdx_1052_, uint8_t v_t_1053_, lean_object* v_h_1054_, lean_object* v_k_1055_){
_start:
{
lean_inc(v_k_1055_);
return v_k_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim___boxed(lean_object* v_motive_1056_, lean_object* v_ctorIdx_1057_, lean_object* v_t_1058_, lean_object* v_h_1059_, lean_object* v_k_1060_){
_start:
{
uint8_t v_t_boxed_1061_; lean_object* v_res_1062_; 
v_t_boxed_1061_ = lean_unbox(v_t_1058_);
v_res_1062_ = l_Lean_Fmt_TaggedDoc_StickynessKind_ctorElim(v_motive_1056_, v_ctorIdx_1057_, v_t_boxed_1061_, v_h_1059_, v_k_1060_);
lean_dec(v_k_1060_);
lean_dec(v_ctorIdx_1057_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___redArg(lean_object* v_coequal_1063_){
_start:
{
lean_inc(v_coequal_1063_);
return v_coequal_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___redArg___boxed(lean_object* v_coequal_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___redArg(v_coequal_1064_);
lean_dec(v_coequal_1064_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim(lean_object* v_motive_1066_, uint8_t v_t_1067_, lean_object* v_h_1068_, lean_object* v_coequal_1069_){
_start:
{
lean_inc(v_coequal_1069_);
return v_coequal_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim___boxed(lean_object* v_motive_1070_, lean_object* v_t_1071_, lean_object* v_h_1072_, lean_object* v_coequal_1073_){
_start:
{
uint8_t v_t_boxed_1074_; lean_object* v_res_1075_; 
v_t_boxed_1074_ = lean_unbox(v_t_1071_);
v_res_1075_ = l_Lean_Fmt_TaggedDoc_StickynessKind_coequal_elim(v_motive_1070_, v_t_boxed_1074_, v_h_1072_, v_coequal_1073_);
lean_dec(v_coequal_1073_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___redArg(lean_object* v_preferSticky_1076_){
_start:
{
lean_inc(v_preferSticky_1076_);
return v_preferSticky_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___redArg___boxed(lean_object* v_preferSticky_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___redArg(v_preferSticky_1077_);
lean_dec(v_preferSticky_1077_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim(lean_object* v_motive_1079_, uint8_t v_t_1080_, lean_object* v_h_1081_, lean_object* v_preferSticky_1082_){
_start:
{
lean_inc(v_preferSticky_1082_);
return v_preferSticky_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim___boxed(lean_object* v_motive_1083_, lean_object* v_t_1084_, lean_object* v_h_1085_, lean_object* v_preferSticky_1086_){
_start:
{
uint8_t v_t_boxed_1087_; lean_object* v_res_1088_; 
v_t_boxed_1087_ = lean_unbox(v_t_1084_);
v_res_1088_ = l_Lean_Fmt_TaggedDoc_StickynessKind_preferSticky_elim(v_motive_1083_, v_t_boxed_1087_, v_h_1085_, v_preferSticky_1086_);
lean_dec(v_preferSticky_1086_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___redArg(lean_object* v_preferUnsticky_1089_){
_start:
{
lean_inc(v_preferUnsticky_1089_);
return v_preferUnsticky_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___redArg___boxed(lean_object* v_preferUnsticky_1090_){
_start:
{
lean_object* v_res_1091_; 
v_res_1091_ = l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___redArg(v_preferUnsticky_1090_);
lean_dec(v_preferUnsticky_1090_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim(lean_object* v_motive_1092_, uint8_t v_t_1093_, lean_object* v_h_1094_, lean_object* v_preferUnsticky_1095_){
_start:
{
lean_inc(v_preferUnsticky_1095_);
return v_preferUnsticky_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim___boxed(lean_object* v_motive_1096_, lean_object* v_t_1097_, lean_object* v_h_1098_, lean_object* v_preferUnsticky_1099_){
_start:
{
uint8_t v_t_boxed_1100_; lean_object* v_res_1101_; 
v_t_boxed_1100_ = lean_unbox(v_t_1097_);
v_res_1101_ = l_Lean_Fmt_TaggedDoc_StickynessKind_preferUnsticky_elim(v_motive_1096_, v_t_boxed_1100_, v_h_1098_, v_preferUnsticky_1099_);
lean_dec(v_preferUnsticky_1099_);
return v_res_1101_;
}
}
static uint8_t _init_l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind_default(void){
_start:
{
uint8_t v___x_1102_; 
v___x_1102_ = 0;
return v___x_1102_;
}
}
static uint8_t _init_l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind(void){
_start:
{
uint8_t v___x_1103_; 
v___x_1103_ = 0;
return v___x_1103_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq(uint8_t v_x_1104_, uint8_t v_y_1105_){
_start:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1106_ = lean_box(v_x_1104_);
v___x_1107_ = lean_obj_tag_nat(v___x_1106_);
lean_dec(v___x_1106_);
v___x_1108_ = lean_box(v_y_1105_);
v___x_1109_ = lean_obj_tag_nat(v___x_1108_);
lean_dec(v___x_1108_);
v___x_1110_ = lean_nat_dec_eq(v___x_1107_, v___x_1109_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq___boxed(lean_object* v_x_1111_, lean_object* v_y_1112_){
_start:
{
uint8_t v_x_24__boxed_1113_; uint8_t v_y_25__boxed_1114_; uint8_t v_res_1115_; lean_object* v_r_1116_; 
v_x_24__boxed_1113_ = lean_unbox(v_x_1111_);
v_y_25__boxed_1114_ = lean_unbox(v_y_1112_);
v_res_1115_ = l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq(v_x_24__boxed_1113_, v_y_25__boxed_1114_);
v_r_1116_ = lean_box(v_res_1115_);
return v_r_1116_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default___closed__0(void){
_start:
{
uint8_t v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1119_ = 0;
v___x_1120_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1121_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1121_, 0, v___x_1120_);
lean_ctor_set_uint8(v___x_1121_, sizeof(void*)*1, v___x_1119_);
return v___x_1121_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default(void){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_obj_once(&l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default___closed__0, &l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default___closed__0_once, _init_l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default___closed__0);
return v___x_1122_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedSticky(void){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default;
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_sticky___lam__0(lean_object* v_v_1135_, lean_object* v_f_1136_){
_start:
{
lean_object* v_stickyVariant_1137_; uint8_t v_kind_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1146_; 
v_stickyVariant_1137_ = lean_ctor_get(v_v_1135_, 0);
v_kind_1138_ = lean_ctor_get_uint8(v_v_1135_, sizeof(void*)*1);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_v_1135_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1140_ = v_v_1135_;
v_isShared_1141_ = v_isSharedCheck_1146_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_stickyVariant_1137_);
lean_dec(v_v_1135_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1146_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1142_; lean_object* v___x_1144_; 
v___x_1142_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v_stickyVariant_1137_, v_f_1136_);
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 0, v___x_1142_);
v___x_1144_ = v___x_1140_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1142_);
lean_ctor_set_uint8(v_reuseFailAlloc_1145_, sizeof(void*)*1, v_kind_1138_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
return v___x_1144_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_sticky(lean_object* v_nonStickyVariant_1148_, lean_object* v_stickyVariant_1149_, uint8_t v_kind_1150_){
_start:
{
lean_object* v___f_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___f_1151_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_sticky___closed__0));
v___x_1152_ = l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default;
v___x_1153_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_));
v___x_1154_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1154_, 0, v_stickyVariant_1149_);
lean_ctor_set_uint8(v___x_1154_, sizeof(void*)*1, v_kind_1150_);
v___x_1155_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v___x_1152_, v___x_1153_, v_nonStickyVariant_1148_, v___x_1154_, v___f_1151_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_sticky___boxed(lean_object* v_nonStickyVariant_1156_, lean_object* v_stickyVariant_1157_, lean_object* v_kind_1158_){
_start:
{
uint8_t v_kind_boxed_1159_; lean_object* v_res_1160_; 
v_kind_boxed_1159_ = lean_unbox(v_kind_1158_);
v_res_1160_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyVariant_1156_, v_stickyVariant_1157_, v_kind_boxed_1159_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getSticky_x3f(lean_object* v_doc_1161_){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1162_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_1739244372____hygCtx___hyg_15_));
v___x_1163_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_1162_, v_doc_1161_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(lean_object* v_doc_1164_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_doc_1164_);
if (!lean_is_scalar(v___x_1165_))
{
lean_object* v_val_1167_; lean_object* v___x_1169_; uint8_t v_isShared_1170_; uint8_t v_isSharedCheck_1176_; 
v_val_1167_ = lean_ctor_get(v___x_1165_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1169_ = v___x_1165_;
v_isShared_1170_ = v_isSharedCheck_1176_;
goto v_resetjp_1168_;
}
else
{
lean_inc(v_val_1167_);
lean_dec(v___x_1165_);
v___x_1169_ = lean_box(0);
v_isShared_1170_ = v_isSharedCheck_1176_;
goto v_resetjp_1168_;
}
v_resetjp_1168_:
{
uint8_t v_kind_1171_; lean_object* v___x_1172_; lean_object* v___x_1174_; 
v_kind_1171_ = lean_ctor_get_uint8(v_val_1167_, sizeof(void*)*1);
lean_dec(v_val_1167_);
v___x_1172_ = lean_box(v_kind_1171_);
if (v_isShared_1170_ == 0)
{
lean_ctor_set(v___x_1169_, 0, v___x_1172_);
v___x_1174_ = v___x_1169_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v___x_1172_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
else
{
lean_object* v___x_1166_; 
v___x_1166_ = lean_box(0);
return v___x_1166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateStickyness(lean_object* v_inner_1177_, lean_object* v_f_1178_, lean_object* v_kind_x3f_1179_){
_start:
{
lean_object* v_nonStickyOuter_1180_; lean_object* v___x_1181_; 
lean_inc_ref(v_f_1178_);
lean_inc_ref(v_inner_1177_);
v_nonStickyOuter_1180_ = lean_apply_1(v_f_1178_, v_inner_1177_);
v___x_1181_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_inner_1177_);
if (lean_obj_tag(v___x_1181_) == 1)
{
lean_object* v_val_1182_; lean_object* v_stickyVariant_1183_; uint8_t v_kind_1184_; lean_object* v_stickyOuter_1185_; 
v_val_1182_ = lean_ctor_get(v___x_1181_, 0);
lean_inc(v_val_1182_);
lean_dec_ref_known(v___x_1181_, 1);
v_stickyVariant_1183_ = lean_ctor_get(v_val_1182_, 0);
lean_inc_ref(v_stickyVariant_1183_);
v_kind_1184_ = lean_ctor_get_uint8(v_val_1182_, sizeof(void*)*1);
lean_dec(v_val_1182_);
v_stickyOuter_1185_ = lean_apply_1(v_f_1178_, v_stickyVariant_1183_);
if (!lean_is_scalar(v_kind_x3f_1179_))
{
lean_object* v_val_1187_; uint8_t v___x_1188_; lean_object* v___x_1189_; 
v_val_1187_ = lean_ctor_get(v_kind_x3f_1179_, 0);
v___x_1188_ = lean_unbox(v_val_1187_);
v___x_1189_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyOuter_1180_, v_stickyOuter_1185_, v___x_1188_);
return v___x_1189_;
}
else
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyOuter_1180_, v_stickyOuter_1185_, v_kind_1184_);
return v___x_1186_;
}
}
else
{
lean_dec(v___x_1181_);
lean_dec_ref(v_f_1178_);
return v_nonStickyOuter_1180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_propagateStickyness___boxed(lean_object* v_inner_1190_, lean_object* v_f_1191_, lean_object* v_kind_x3f_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Lean_Fmt_TaggedDoc_propagateStickyness(v_inner_1190_, v_f_1191_, v_kind_x3f_1192_);
lean_dec(v_kind_x3f_1192_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorIdx___impl(lean_object* v_x_1194_){
_start:
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_obj_tag_nat(v_x_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorIdx___impl___boxed(lean_object* v_x_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorIdx___impl(v_x_1196_);
lean_dec(v_x_1196_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(lean_object* v_t_1198_, lean_object* v_k_1199_){
_start:
{
if (lean_obj_tag(v_t_1198_) == 2)
{
uint8_t v_allowFlattening_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v_allowFlattening_1200_ = lean_ctor_get_uint8(v_t_1198_, 0);
v___x_1201_ = lean_box(v_allowFlattening_1200_);
v___x_1202_ = lean_apply_1(v_k_1199_, v___x_1201_);
return v___x_1202_;
}
else
{
return v_k_1199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg___boxed(lean_object* v_t_1203_, lean_object* v_k_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1203_, v_k_1204_);
lean_dec(v_t_1203_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim(lean_object* v_motive_1206_, lean_object* v_ctorIdx_1207_, lean_object* v_t_1208_, lean_object* v_h_1209_, lean_object* v_k_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1208_, v_k_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___boxed(lean_object* v_motive_1212_, lean_object* v_ctorIdx_1213_, lean_object* v_t_1214_, lean_object* v_h_1215_, lean_object* v_k_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim(v_motive_1212_, v_ctorIdx_1213_, v_t_1214_, v_h_1215_, v_k_1216_);
lean_dec(v_t_1214_);
lean_dec(v_ctorIdx_1213_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___redArg(lean_object* v_t_1218_, lean_object* v_coequal_1219_){
_start:
{
lean_object* v___x_1220_; 
v___x_1220_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1218_, v_coequal_1219_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___redArg___boxed(lean_object* v_t_1221_, lean_object* v_coequal_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___redArg(v_t_1221_, v_coequal_1222_);
lean_dec(v_t_1221_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim(lean_object* v_motive_1224_, lean_object* v_t_1225_, lean_object* v_h_1226_, lean_object* v_coequal_1227_){
_start:
{
lean_object* v___x_1228_; 
v___x_1228_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1225_, v_coequal_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim___boxed(lean_object* v_motive_1229_, lean_object* v_t_1230_, lean_object* v_h_1231_, lean_object* v_coequal_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_coequal_elim(v_motive_1229_, v_t_1230_, v_h_1231_, v_coequal_1232_);
lean_dec(v_t_1230_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___redArg(lean_object* v_t_1234_, lean_object* v_preferUnsticky_1235_){
_start:
{
lean_object* v___x_1236_; 
v___x_1236_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1234_, v_preferUnsticky_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___redArg___boxed(lean_object* v_t_1237_, lean_object* v_preferUnsticky_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___redArg(v_t_1237_, v_preferUnsticky_1238_);
lean_dec(v_t_1237_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim(lean_object* v_motive_1240_, lean_object* v_t_1241_, lean_object* v_h_1242_, lean_object* v_preferUnsticky_1243_){
_start:
{
lean_object* v___x_1244_; 
v___x_1244_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1241_, v_preferUnsticky_1243_);
return v___x_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim___boxed(lean_object* v_motive_1245_, lean_object* v_t_1246_, lean_object* v_h_1247_, lean_object* v_preferUnsticky_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferUnsticky_elim(v_motive_1245_, v_t_1246_, v_h_1247_, v_preferUnsticky_1248_);
lean_dec(v_t_1246_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___redArg(lean_object* v_t_1250_, lean_object* v_preferSticky_1251_){
_start:
{
lean_object* v___x_1252_; 
v___x_1252_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1250_, v_preferSticky_1251_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___redArg___boxed(lean_object* v_t_1253_, lean_object* v_preferSticky_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___redArg(v_t_1253_, v_preferSticky_1254_);
lean_dec(v_t_1253_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim(lean_object* v_motive_1256_, lean_object* v_t_1257_, lean_object* v_h_1258_, lean_object* v_preferSticky_1259_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ctorElim___redArg(v_t_1257_, v_preferSticky_1259_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim___boxed(lean_object* v_motive_1261_, lean_object* v_t_1262_, lean_object* v_h_1263_, lean_object* v_preferSticky_1264_){
_start:
{
lean_object* v_res_1265_; 
v_res_1265_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_preferSticky_elim(v_motive_1261_, v_t_1262_, v_h_1263_, v_preferSticky_1264_);
lean_dec(v_t_1262_);
return v_res_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(lean_object* v_s_1266_, uint8_t v_allowFlattening_1267_){
_start:
{
uint8_t v_kind_1268_; 
v_kind_1268_ = lean_ctor_get_uint8(v_s_1266_, sizeof(void*)*1);
switch(v_kind_1268_)
{
case 0:
{
lean_object* v___x_1269_; 
v___x_1269_ = lean_box(0);
return v___x_1269_;
}
case 1:
{
lean_object* v___x_1270_; 
v___x_1270_ = lean_alloc_ctor(2, 0, 1);
lean_ctor_set_uint8(v___x_1270_, 0, v_allowFlattening_1267_);
return v___x_1270_;
}
case 2:
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_box(1);
return v___x_1271_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky___boxed(lean_object* v_s_1272_, lean_object* v_allowFlattening_1273_){
_start:
{
uint8_t v_allowFlattening_boxed_1274_; lean_object* v_res_1275_; 
v_allowFlattening_boxed_1274_ = lean_unbox(v_allowFlattening_1273_);
v_res_1275_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v_s_1272_, v_allowFlattening_boxed_1274_);
lean_dec_ref(v_s_1272_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt(lean_object* v_doc_1276_, lean_object* v_stickyDoc_1277_, lean_object* v_cfg_1278_){
_start:
{
if (!lean_is_scalar(v_cfg_1278_))
{
uint8_t v_allowFlattening_1293_; 
v_allowFlattening_1293_ = lean_ctor_get_uint8(v_cfg_1278_, 0);
if (v_allowFlattening_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1294_ = l_Lean_Fmt_TaggedDoc_unflattenable(v_stickyDoc_1277_);
v___x_1295_ = lean_unsigned_to_nat(1u);
v___x_1296_ = l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty(v_doc_1276_, v___x_1295_);
v___x_1297_ = lean_unsigned_to_nat(2u);
v___x_1298_ = lean_mk_empty_array_with_capacity(v___x_1297_);
v___x_1299_ = lean_array_push(v___x_1298_, v___x_1294_);
v___x_1300_ = lean_array_push(v___x_1299_, v___x_1296_);
v___x_1301_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_1300_);
return v___x_1301_;
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1302_ = l_Lean_Fmt_TaggedDoc_unflattenable(v_stickyDoc_1277_);
lean_inc_ref(v_doc_1276_);
v___x_1303_ = l_Lean_Fmt_TaggedDoc_flattened(v_doc_1276_);
v___x_1304_ = lean_unsigned_to_nat(1u);
v___x_1305_ = l_Lean_Fmt_TaggedDoc_withOverflowFallbackPenalty(v_doc_1276_, v___x_1304_);
v___x_1306_ = lean_unsigned_to_nat(3u);
v___x_1307_ = lean_mk_empty_array_with_capacity(v___x_1306_);
v___x_1308_ = lean_array_push(v___x_1307_, v___x_1302_);
v___x_1309_ = lean_array_push(v___x_1308_, v___x_1303_);
v___x_1310_ = lean_array_push(v___x_1309_, v___x_1305_);
v___x_1311_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_1310_);
return v___x_1311_;
}
}
else
switch(lean_unbox(v_cfg_1278_))
{
case 0:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1279_ = l_Lean_Fmt_TaggedDoc_unflattenable(v_stickyDoc_1277_);
v___x_1280_ = lean_unsigned_to_nat(2u);
v___x_1281_ = lean_mk_empty_array_with_capacity(v___x_1280_);
v___x_1282_ = lean_array_push(v___x_1281_, v___x_1279_);
v___x_1283_ = lean_array_push(v___x_1282_, v_doc_1276_);
v___x_1284_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_1283_);
return v___x_1284_;
}
case 1:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1285_ = l_Lean_Fmt_TaggedDoc_unflattenable(v_stickyDoc_1277_);
v___x_1286_ = lean_unsigned_to_nat(1u);
v___x_1287_ = l_Lean_Fmt_TaggedDoc_withHeightFallbackPenalty(v___x_1285_, v___x_1286_);
v___x_1288_ = lean_unsigned_to_nat(2u);
v___x_1289_ = lean_mk_empty_array_with_capacity(v___x_1288_);
v___x_1290_ = lean_array_push(v___x_1289_, v_doc_1276_);
v___x_1291_ = lean_array_push(v___x_1290_, v___x_1287_);
v___x_1292_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_1291_);
return v___x_1292_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt___boxed(lean_object* v_doc_1312_, lean_object* v_stickyDoc_1313_, lean_object* v_cfg_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_doc_1312_, v_stickyDoc_1313_, v_cfg_1314_);
lean_dec(v_cfg_1314_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0(lean_object* v_s_1317_){
_start:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; 
v___x_1318_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0___closed__0));
v___x_1319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1319_, 0, v_s_1317_);
lean_ctor_set(v___x_1319_, 1, v___x_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___lam__0(lean_object* v_doc_x3f_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_box(0);
v___x_1324_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1323_);
lean_ctor_set(v___x_1324_, 1, v_doc_x3f_1322_);
lean_ctor_set(v___x_1324_, 2, v___x_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepBefore(lean_object* v_doc_x3f_1327_, lean_object* v_sepBefore_1328_){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1329_, 0, v_sepBefore_1328_);
v___x_1330_ = lean_box(0);
v___x_1331_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1329_);
lean_ctor_set(v___x_1331_, 1, v_doc_x3f_1327_);
lean_ctor_set(v___x_1331_, 2, v___x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object* v_doc_x3f_1332_, lean_object* v_sepAfter_1333_){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1334_ = lean_box(0);
v___x_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1335_, 0, v_sepAfter_1333_);
v___x_1336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1334_);
lean_ctor_set(v___x_1336_, 1, v_doc_x3f_1332_);
lean_ctor_set(v___x_1336_, 2, v___x_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0(lean_object* v_as_1337_, size_t v_i_1338_, size_t v_stop_1339_, lean_object* v_b_1340_){
_start:
{
lean_object* v___y_1342_; uint8_t v___x_1346_; 
v___x_1346_ = lean_usize_dec_eq(v_i_1338_, v_stop_1339_);
if (v___x_1346_ == 0)
{
lean_object* v___x_1347_; lean_object* v_doc_x3f_1348_; 
v___x_1347_ = lean_array_uget_borrowed(v_as_1337_, v_i_1338_);
v_doc_x3f_1348_ = lean_ctor_get(v___x_1347_, 1);
if (!lean_is_scalar(v_doc_x3f_1348_))
{
lean_object* v_sepBefore_x3f_1349_; lean_object* v_sepAfter_x3f_1350_; lean_object* v_val_1351_; uint8_t v___x_1352_; 
v_sepBefore_x3f_1349_ = lean_ctor_get(v___x_1347_, 0);
v_sepAfter_x3f_1350_ = lean_ctor_get(v___x_1347_, 2);
v_val_1351_ = lean_ctor_get(v_doc_x3f_1348_, 0);
v___x_1352_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_val_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
lean_inc(v_sepAfter_x3f_1350_);
lean_inc(v_val_1351_);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v_val_1351_);
lean_ctor_set(v___x_1353_, 1, v_sepAfter_x3f_1350_);
lean_inc(v_sepBefore_x3f_1349_);
v___x_1354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1354_, 0, v_sepBefore_x3f_1349_);
lean_ctor_set(v___x_1354_, 1, v___x_1353_);
v___x_1355_ = lean_array_push(v_b_1340_, v___x_1354_);
v___y_1342_ = v___x_1355_;
goto v___jp_1341_;
}
else
{
v___y_1342_ = v_b_1340_;
goto v___jp_1341_;
}
}
else
{
v___y_1342_ = v_b_1340_;
goto v___jp_1341_;
}
}
else
{
return v_b_1340_;
}
v___jp_1341_:
{
size_t v___x_1343_; size_t v___x_1344_; 
v___x_1343_ = ((size_t)1ULL);
v___x_1344_ = lean_usize_add(v_i_1338_, v___x_1343_);
v_i_1338_ = v___x_1344_;
v_b_1340_ = v___y_1342_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0___boxed(lean_object* v_as_1356_, lean_object* v_i_1357_, lean_object* v_stop_1358_, lean_object* v_b_1359_){
_start:
{
size_t v_i_boxed_1360_; size_t v_stop_boxed_1361_; lean_object* v_res_1362_; 
v_i_boxed_1360_ = lean_unbox_usize(v_i_1357_);
lean_dec(v_i_1357_);
v_stop_boxed_1361_ = lean_unbox_usize(v_stop_1358_);
lean_dec(v_stop_1358_);
v_res_1362_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0(v_as_1356_, v_i_boxed_1360_, v_stop_boxed_1361_, v_b_1359_);
lean_dec_ref(v_as_1356_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0(lean_object* v_as_1365_, lean_object* v_start_1366_, lean_object* v_stop_1367_){
_start:
{
lean_object* v___x_1368_; uint8_t v___x_1369_; 
v___x_1368_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0___closed__0));
v___x_1369_ = lean_nat_dec_lt(v_start_1366_, v_stop_1367_);
if (v___x_1369_ == 0)
{
return v___x_1368_;
}
else
{
lean_object* v___x_1370_; uint8_t v___x_1371_; 
v___x_1370_ = lean_array_get_size(v_as_1365_);
v___x_1371_ = lean_nat_dec_le(v_stop_1367_, v___x_1370_);
if (v___x_1371_ == 0)
{
uint8_t v___x_1372_; 
v___x_1372_ = lean_nat_dec_lt(v_start_1366_, v___x_1370_);
if (v___x_1372_ == 0)
{
return v___x_1368_;
}
else
{
size_t v___x_1373_; size_t v___x_1374_; lean_object* v___x_1375_; 
v___x_1373_ = lean_usize_of_nat(v_start_1366_);
v___x_1374_ = lean_usize_of_nat(v___x_1370_);
v___x_1375_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0(v_as_1365_, v___x_1373_, v___x_1374_, v___x_1368_);
return v___x_1375_;
}
}
else
{
size_t v___x_1376_; size_t v___x_1377_; lean_object* v___x_1378_; 
v___x_1376_ = lean_usize_of_nat(v_start_1366_);
v___x_1377_ = lean_usize_of_nat(v_stop_1367_);
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0_spec__0(v_as_1365_, v___x_1376_, v___x_1377_, v___x_1368_);
return v___x_1378_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0___boxed(lean_object* v_as_1379_, lean_object* v_start_1380_, lean_object* v_stop_1381_){
_start:
{
lean_object* v_res_1382_; 
v_res_1382_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0(v_as_1379_, v_start_1380_, v_stop_1381_);
lean_dec(v_stop_1381_);
lean_dec(v_start_1380_);
lean_dec_ref(v_as_1379_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs(lean_object* v_cs_1383_){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1384_ = lean_unsigned_to_nat(0u);
v___x_1385_ = lean_array_get_size(v_cs_1383_);
v___x_1386_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs_spec__0(v_cs_1383_, v___x_1384_, v___x_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs___boxed(lean_object* v_cs_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs(v_cs_1387_);
lean_dec_ref(v_cs_1387_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__0(size_t v_sz_1389_, size_t v_i_1390_, lean_object* v_bs_1391_){
_start:
{
uint8_t v___x_1392_; 
v___x_1392_ = lean_usize_dec_lt(v_i_1390_, v_sz_1389_);
if (v___x_1392_ == 0)
{
return v_bs_1391_;
}
else
{
lean_object* v_v_1393_; lean_object* v_snd_1394_; lean_object* v_fst_1395_; lean_object* v_fst_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1409_; 
v_v_1393_ = lean_array_uget_borrowed(v_bs_1391_, v_i_1390_);
v_snd_1394_ = lean_ctor_get(v_v_1393_, 1);
lean_inc(v_snd_1394_);
v_fst_1395_ = lean_ctor_get(v_v_1393_, 0);
lean_inc(v_fst_1395_);
v_fst_1396_ = lean_ctor_get(v_snd_1394_, 0);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_snd_1394_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; 
v_unused_1410_ = lean_ctor_get(v_snd_1394_, 1);
lean_dec(v_unused_1410_);
v___x_1398_ = v_snd_1394_;
v_isShared_1399_ = v_isSharedCheck_1409_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_fst_1396_);
lean_dec(v_snd_1394_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1409_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1400_; lean_object* v_bs_x27_1401_; lean_object* v___x_1403_; 
v___x_1400_ = lean_unsigned_to_nat(0u);
v_bs_x27_1401_ = lean_array_uset(v_bs_1391_, v_i_1390_, v___x_1400_);
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 1, v_fst_1396_);
lean_ctor_set(v___x_1398_, 0, v_fst_1395_);
v___x_1403_ = v___x_1398_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v_fst_1395_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v_fst_1396_);
v___x_1403_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
size_t v___x_1404_; size_t v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = ((size_t)1ULL);
v___x_1405_ = lean_usize_add(v_i_1390_, v___x_1404_);
v___x_1406_ = lean_array_uset(v_bs_x27_1401_, v_i_1390_, v___x_1403_);
v_i_1390_ = v___x_1405_;
v_bs_1391_ = v___x_1406_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__0___boxed(lean_object* v_sz_1411_, lean_object* v_i_1412_, lean_object* v_bs_1413_){
_start:
{
size_t v_sz_boxed_1414_; size_t v_i_boxed_1415_; lean_object* v_res_1416_; 
v_sz_boxed_1414_ = lean_unbox_usize(v_sz_1411_);
lean_dec(v_sz_1411_);
v_i_boxed_1415_ = lean_unbox_usize(v_i_1412_);
lean_dec(v_i_1412_);
v_res_1416_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__0(v_sz_boxed_1414_, v_i_boxed_1415_, v_bs_1413_);
return v_res_1416_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1417_ = lean_box(0);
v___x_1418_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
lean_ctor_set(v___x_1419_, 1, v___x_1417_);
return v___x_1419_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1420_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__0);
v___x_1421_ = lean_box(0);
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1421_);
lean_ctor_set(v___x_1422_, 1, v___x_1420_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg(lean_object* v_upperBound_1423_, lean_object* v_a_1424_, lean_object* v_b_1425_){
_start:
{
uint8_t v___x_1426_; 
v___x_1426_ = lean_nat_dec_lt(v_a_1424_, v_upperBound_1423_);
if (v___x_1426_ == 0)
{
lean_dec(v_a_1424_);
return v_b_1425_;
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v_snd_1429_; lean_object* v_snd_1430_; lean_object* v___x_1431_; lean_object* v_a_1433_; 
v___x_1427_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1);
v___x_1428_ = lean_array_get_borrowed(v___x_1427_, v_b_1425_, v_a_1424_);
v_snd_1429_ = lean_ctor_get(v___x_1428_, 1);
v_snd_1430_ = lean_ctor_get(v_snd_1429_, 1);
v___x_1431_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_snd_1430_) == 1)
{
lean_object* v___x_1436_; lean_object* v___x_1437_; uint8_t v___x_1438_; 
v___x_1436_ = lean_nat_add(v_a_1424_, v___x_1431_);
v___x_1437_ = lean_array_get_size(v_b_1425_);
v___x_1438_ = lean_nat_dec_lt(v___x_1436_, v___x_1437_);
if (v___x_1438_ == 0)
{
lean_dec(v___x_1436_);
v_a_1433_ = v_b_1425_;
goto v___jp_1432_;
}
else
{
lean_object* v_v_1439_; lean_object* v_snd_1440_; lean_object* v___x_1442_; uint8_t v_isShared_1443_; uint8_t v_isSharedCheck_1450_; 
lean_inc_ref(v_snd_1430_);
v_v_1439_ = lean_array_fget(v_b_1425_, v___x_1436_);
v_snd_1440_ = lean_ctor_get(v_v_1439_, 1);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_v_1439_);
if (v_isSharedCheck_1450_ == 0)
{
lean_object* v_unused_1451_; 
v_unused_1451_ = lean_ctor_get(v_v_1439_, 0);
lean_dec(v_unused_1451_);
v___x_1442_ = v_v_1439_;
v_isShared_1443_ = v_isSharedCheck_1450_;
goto v_resetjp_1441_;
}
else
{
lean_inc(v_snd_1440_);
lean_dec(v_v_1439_);
v___x_1442_ = lean_box(0);
v_isShared_1443_ = v_isSharedCheck_1450_;
goto v_resetjp_1441_;
}
v_resetjp_1441_:
{
lean_object* v___x_1444_; lean_object* v_xs_x27_1445_; lean_object* v___x_1447_; 
v___x_1444_ = lean_box(0);
v_xs_x27_1445_ = lean_array_fset(v_b_1425_, v___x_1436_, v___x_1444_);
if (v_isShared_1443_ == 0)
{
lean_ctor_set(v___x_1442_, 0, v_snd_1430_);
v___x_1447_ = v___x_1442_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_snd_1430_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v_snd_1440_);
v___x_1447_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_array_fset(v_xs_x27_1445_, v___x_1436_, v___x_1447_);
lean_dec(v___x_1436_);
v_a_1433_ = v___x_1448_;
goto v___jp_1432_;
}
}
}
}
else
{
v_a_1433_ = v_b_1425_;
goto v___jp_1432_;
}
v___jp_1432_:
{
lean_object* v___x_1434_; 
v___x_1434_ = lean_nat_add(v_a_1424_, v___x_1431_);
lean_dec(v_a_1424_);
v_a_1424_ = v___x_1434_;
v_b_1425_ = v_a_1433_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___boxed(lean_object* v_upperBound_1452_, lean_object* v_a_1453_, lean_object* v_b_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg(v_upperBound_1452_, v_a_1453_, v_b_1454_);
lean_dec(v_upperBound_1452_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg(lean_object* v_upperBound_1456_, lean_object* v_a_1457_, lean_object* v_b_1458_){
_start:
{
uint8_t v___x_1459_; 
v___x_1459_ = lean_nat_dec_lt(v_a_1457_, v_upperBound_1456_);
if (v___x_1459_ == 0)
{
lean_dec(v_a_1457_);
return v_b_1458_;
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v_snd_1463_; lean_object* v_snd_1464_; lean_object* v___x_1465_; lean_object* v_a_1467_; 
v___x_1460_ = lean_box(0);
v___x_1461_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1);
v___x_1462_ = lean_array_get_borrowed(v___x_1461_, v_b_1458_, v_a_1457_);
v_snd_1463_ = lean_ctor_get(v___x_1462_, 1);
v_snd_1464_ = lean_ctor_get(v_snd_1463_, 1);
v___x_1465_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_snd_1464_) == 1)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v_fst_1472_; 
v___x_1470_ = lean_nat_add(v_a_1457_, v___x_1465_);
v___x_1471_ = lean_array_get_borrowed(v___x_1461_, v_b_1458_, v___x_1470_);
lean_dec(v___x_1470_);
v_fst_1472_ = lean_ctor_get(v___x_1471_, 0);
if (lean_obj_tag(v_fst_1472_) == 1)
{
lean_object* v___x_1473_; uint8_t v___x_1474_; 
v___x_1473_ = lean_array_get_size(v_b_1458_);
v___x_1474_ = lean_nat_dec_lt(v_a_1457_, v___x_1473_);
if (v___x_1474_ == 0)
{
v_a_1467_ = v_b_1458_;
goto v___jp_1466_;
}
else
{
lean_object* v_v_1475_; lean_object* v_snd_1476_; lean_object* v_fst_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1496_; 
v_v_1475_ = lean_array_fget(v_b_1458_, v_a_1457_);
v_snd_1476_ = lean_ctor_get(v_v_1475_, 1);
v_fst_1477_ = lean_ctor_get(v_v_1475_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v_v_1475_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1479_ = v_v_1475_;
v_isShared_1480_ = v_isSharedCheck_1496_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_snd_1476_);
lean_inc(v_fst_1477_);
lean_dec(v_v_1475_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1496_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v_fst_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1494_; 
v_fst_1481_ = lean_ctor_get(v_snd_1476_, 0);
v_isSharedCheck_1494_ = !lean_is_exclusive(v_snd_1476_);
if (v_isSharedCheck_1494_ == 0)
{
lean_object* v_unused_1495_; 
v_unused_1495_ = lean_ctor_get(v_snd_1476_, 1);
lean_dec(v_unused_1495_);
v___x_1483_ = v_snd_1476_;
v_isShared_1484_ = v_isSharedCheck_1494_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_fst_1481_);
lean_dec(v_snd_1476_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1494_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v___x_1485_; lean_object* v_xs_x27_1486_; lean_object* v___x_1488_; 
v___x_1485_ = lean_box(0);
v_xs_x27_1486_ = lean_array_fset(v_b_1458_, v_a_1457_, v___x_1485_);
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 1, v___x_1460_);
v___x_1488_ = v___x_1483_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_fst_1481_);
lean_ctor_set(v_reuseFailAlloc_1493_, 1, v___x_1460_);
v___x_1488_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1490_; 
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 1, v___x_1488_);
v___x_1490_ = v___x_1479_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_fst_1477_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v___x_1488_);
v___x_1490_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_array_fset(v_xs_x27_1486_, v_a_1457_, v___x_1490_);
v_a_1467_ = v___x_1491_;
goto v___jp_1466_;
}
}
}
}
}
}
else
{
v_a_1467_ = v_b_1458_;
goto v___jp_1466_;
}
}
else
{
v_a_1467_ = v_b_1458_;
goto v___jp_1466_;
}
v___jp_1466_:
{
lean_object* v___x_1468_; 
v___x_1468_ = lean_nat_add(v_a_1457_, v___x_1465_);
lean_dec(v_a_1457_);
v_a_1457_ = v___x_1468_;
v_b_1458_ = v_a_1467_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg___boxed(lean_object* v_upperBound_1497_, lean_object* v_a_1498_, lean_object* v_b_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg(v_upperBound_1497_, v_a_1498_, v_b_1499_);
lean_dec(v_upperBound_1497_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg(lean_object* v_upperBound_1501_, lean_object* v_a_1502_, lean_object* v_b_1503_){
_start:
{
uint8_t v___x_1504_; 
v___x_1504_ = lean_nat_dec_lt(v_a_1502_, v_upperBound_1501_);
if (v___x_1504_ == 0)
{
return v_b_1503_;
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v_snd_1508_; lean_object* v_snd_1509_; lean_object* v___x_1510_; lean_object* v_a_1512_; 
v___x_1505_ = lean_box(0);
v___x_1506_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg___closed__1);
v___x_1507_ = lean_array_get_borrowed(v___x_1506_, v_b_1503_, v_a_1502_);
v_snd_1508_ = lean_ctor_get(v___x_1507_, 1);
v_snd_1509_ = lean_ctor_get(v_snd_1508_, 1);
v___x_1510_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_snd_1509_) == 1)
{
lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v_fst_1517_; 
v___x_1515_ = lean_nat_add(v_a_1502_, v___x_1510_);
v___x_1516_ = lean_array_get_borrowed(v___x_1506_, v_b_1503_, v___x_1515_);
lean_dec(v___x_1515_);
v_fst_1517_ = lean_ctor_get(v___x_1516_, 0);
if (lean_obj_tag(v_fst_1517_) == 1)
{
lean_object* v___x_1518_; uint8_t v___x_1519_; 
v___x_1518_ = lean_array_get_size(v_b_1503_);
v___x_1519_ = lean_nat_dec_lt(v_a_1502_, v___x_1518_);
if (v___x_1519_ == 0)
{
v_a_1512_ = v_b_1503_;
goto v___jp_1511_;
}
else
{
lean_object* v_v_1520_; lean_object* v_snd_1521_; lean_object* v_fst_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1541_; 
v_v_1520_ = lean_array_fget(v_b_1503_, v_a_1502_);
v_snd_1521_ = lean_ctor_get(v_v_1520_, 1);
v_fst_1522_ = lean_ctor_get(v_v_1520_, 0);
v_isSharedCheck_1541_ = !lean_is_exclusive(v_v_1520_);
if (v_isSharedCheck_1541_ == 0)
{
v___x_1524_ = v_v_1520_;
v_isShared_1525_ = v_isSharedCheck_1541_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_snd_1521_);
lean_inc(v_fst_1522_);
lean_dec(v_v_1520_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1541_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v_fst_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1539_; 
v_fst_1526_ = lean_ctor_get(v_snd_1521_, 0);
v_isSharedCheck_1539_ = !lean_is_exclusive(v_snd_1521_);
if (v_isSharedCheck_1539_ == 0)
{
lean_object* v_unused_1540_; 
v_unused_1540_ = lean_ctor_get(v_snd_1521_, 1);
lean_dec(v_unused_1540_);
v___x_1528_ = v_snd_1521_;
v_isShared_1529_ = v_isSharedCheck_1539_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_fst_1526_);
lean_dec(v_snd_1521_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1539_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___x_1530_; lean_object* v_xs_x27_1531_; lean_object* v___x_1533_; 
v___x_1530_ = lean_box(0);
v_xs_x27_1531_ = lean_array_fset(v_b_1503_, v_a_1502_, v___x_1530_);
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1505_);
v___x_1533_ = v___x_1528_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_fst_1526_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v___x_1505_);
v___x_1533_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
lean_object* v___x_1535_; 
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 1, v___x_1533_);
v___x_1535_ = v___x_1524_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_fst_1522_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v___x_1533_);
v___x_1535_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_array_fset(v_xs_x27_1531_, v_a_1502_, v___x_1535_);
v_a_1512_ = v___x_1536_;
goto v___jp_1511_;
}
}
}
}
}
}
else
{
v_a_1512_ = v_b_1503_;
goto v___jp_1511_;
}
}
else
{
v_a_1512_ = v_b_1503_;
goto v___jp_1511_;
}
v___jp_1511_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = lean_nat_add(v_a_1502_, v___x_1510_);
v___x_1514_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg(v_upperBound_1501_, v___x_1513_, v_a_1512_);
return v___x_1514_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg___boxed(lean_object* v_upperBound_1542_, lean_object* v_a_1543_, lean_object* v_b_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg(v_upperBound_1542_, v_a_1543_, v_b_1544_);
lean_dec(v_a_1543_);
lean_dec(v_upperBound_1542_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps(lean_object* v_entries_1546_){
_start:
{
lean_object* v___x_1547_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1561_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1547_ = lean_unsigned_to_nat(0u);
v___x_1589_ = lean_array_get_size(v_entries_1546_);
v___x_1590_ = lean_nat_dec_lt(v___x_1547_, v___x_1589_);
if (v___x_1590_ == 0)
{
v___y_1561_ = v_entries_1546_;
goto v___jp_1560_;
}
else
{
lean_object* v_v_1591_; lean_object* v_snd_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1603_; 
v_v_1591_ = lean_array_fget(v_entries_1546_, v___x_1547_);
v_snd_1592_ = lean_ctor_get(v_v_1591_, 1);
v_isSharedCheck_1603_ = !lean_is_exclusive(v_v_1591_);
if (v_isSharedCheck_1603_ == 0)
{
lean_object* v_unused_1604_; 
v_unused_1604_ = lean_ctor_get(v_v_1591_, 0);
lean_dec(v_unused_1604_);
v___x_1594_ = v_v_1591_;
v_isShared_1595_ = v_isSharedCheck_1603_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_snd_1592_);
lean_dec(v_v_1591_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1603_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v___x_1596_; lean_object* v_xs_x27_1597_; lean_object* v___x_1598_; lean_object* v___x_1600_; 
v___x_1596_ = lean_box(0);
v_xs_x27_1597_ = lean_array_fset(v_entries_1546_, v___x_1547_, v___x_1596_);
v___x_1598_ = lean_box(0);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v___x_1598_);
v___x_1600_ = v___x_1594_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v___x_1598_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v_snd_1592_);
v___x_1600_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_array_fset(v_xs_x27_1597_, v___x_1547_, v___x_1600_);
v___y_1561_ = v___x_1601_;
goto v___jp_1560_;
}
}
}
v___jp_1548_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; size_t v_sz_1557_; size_t v___x_1558_; lean_object* v___x_1559_; 
v___x_1551_ = lean_array_get_size(v___y_1550_);
v___x_1552_ = lean_nat_sub(v___x_1551_, v___y_1549_);
v___x_1553_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg(v___x_1552_, v___x_1547_, v___y_1550_);
lean_dec(v___x_1552_);
v___x_1554_ = lean_array_get_size(v___x_1553_);
v___x_1555_ = lean_nat_sub(v___x_1554_, v___y_1549_);
v___x_1556_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg(v___x_1555_, v___x_1547_, v___x_1553_);
lean_dec(v___x_1555_);
v_sz_1557_ = lean_array_size(v___x_1556_);
v___x_1558_ = ((size_t)0ULL);
v___x_1559_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__0(v_sz_1557_, v___x_1558_, v___x_1556_);
return v___x_1559_;
}
v___jp_1560_:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1562_ = lean_array_get_size(v___y_1561_);
v___x_1563_ = lean_unsigned_to_nat(1u);
v___x_1564_ = lean_nat_sub(v___x_1562_, v___x_1563_);
v___x_1565_ = lean_nat_dec_lt(v___x_1564_, v___x_1562_);
if (v___x_1565_ == 0)
{
lean_dec(v___x_1564_);
v___y_1549_ = v___x_1563_;
v___y_1550_ = v___y_1561_;
goto v___jp_1548_;
}
else
{
lean_object* v_v_1566_; lean_object* v_snd_1567_; lean_object* v_fst_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1588_; 
v_v_1566_ = lean_array_fget(v___y_1561_, v___x_1564_);
v_snd_1567_ = lean_ctor_get(v_v_1566_, 1);
v_fst_1568_ = lean_ctor_get(v_v_1566_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v_v_1566_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1570_ = v_v_1566_;
v_isShared_1571_ = v_isSharedCheck_1588_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_snd_1567_);
lean_inc(v_fst_1568_);
lean_dec(v_v_1566_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1588_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v_fst_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1586_; 
v_fst_1572_ = lean_ctor_get(v_snd_1567_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_snd_1567_);
if (v_isSharedCheck_1586_ == 0)
{
lean_object* v_unused_1587_; 
v_unused_1587_ = lean_ctor_get(v_snd_1567_, 1);
lean_dec(v_unused_1587_);
v___x_1574_ = v_snd_1567_;
v_isShared_1575_ = v_isSharedCheck_1586_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_fst_1572_);
lean_dec(v_snd_1567_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1586_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1576_; lean_object* v_xs_x27_1577_; lean_object* v___x_1578_; lean_object* v___x_1580_; 
v___x_1576_ = lean_box(0);
v_xs_x27_1577_ = lean_array_fset(v___y_1561_, v___x_1564_, v___x_1576_);
v___x_1578_ = lean_box(0);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 1, v___x_1578_);
v___x_1580_ = v___x_1574_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_fst_1572_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v___x_1578_);
v___x_1580_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
lean_object* v___x_1582_; 
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v___x_1580_);
v___x_1582_ = v___x_1570_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_fst_1568_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v___x_1580_);
v___x_1582_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_array_fset(v_xs_x27_1577_, v___x_1564_, v___x_1582_);
lean_dec(v___x_1564_);
v___y_1549_ = v___x_1563_;
v___y_1550_ = v___x_1583_;
goto v___jp_1548_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1(lean_object* v_upperBound_1605_, lean_object* v_inst_1606_, lean_object* v_R_1607_, lean_object* v_a_1608_, lean_object* v_b_1609_, lean_object* v_c_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___redArg(v_upperBound_1605_, v_a_1608_, v_b_1609_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1___boxed(lean_object* v_upperBound_1612_, lean_object* v_inst_1613_, lean_object* v_R_1614_, lean_object* v_a_1615_, lean_object* v_b_1616_, lean_object* v_c_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__1(v_upperBound_1612_, v_inst_1613_, v_R_1614_, v_a_1615_, v_b_1616_, v_c_1617_);
lean_dec(v_upperBound_1612_);
return v_res_1618_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2(lean_object* v_upperBound_1619_, lean_object* v_inst_1620_, lean_object* v_R_1621_, lean_object* v_a_1622_, lean_object* v_b_1623_, lean_object* v_c_1624_){
_start:
{
lean_object* v___x_1625_; 
v___x_1625_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___redArg(v_upperBound_1619_, v_a_1622_, v_b_1623_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2___boxed(lean_object* v_upperBound_1626_, lean_object* v_inst_1627_, lean_object* v_R_1628_, lean_object* v_a_1629_, lean_object* v_b_1630_, lean_object* v_c_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2(v_upperBound_1626_, v_inst_1627_, v_R_1628_, v_a_1629_, v_b_1630_, v_c_1631_);
lean_dec(v_a_1629_);
lean_dec(v_upperBound_1626_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2(lean_object* v_upperBound_1633_, lean_object* v_inst_1634_, lean_object* v_R_1635_, lean_object* v_a_1636_, lean_object* v_b_1637_, lean_object* v_c_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___redArg(v_upperBound_1633_, v_a_1636_, v_b_1637_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2___boxed(lean_object* v_upperBound_1640_, lean_object* v_inst_1641_, lean_object* v_R_1642_, lean_object* v_a_1643_, lean_object* v_b_1644_, lean_object* v_c_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps_spec__2_spec__2(v_upperBound_1640_, v_inst_1641_, v_R_1642_, v_a_1643_, v_b_1644_, v_c_1645_);
lean_dec(v_upperBound_1640_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_TaggedDoc_combine_spec__0(lean_object* v_as_1647_, size_t v_sz_1648_, size_t v_i_1649_, lean_object* v_b_1650_){
_start:
{
lean_object* v_a_1652_; uint8_t v___x_1656_; 
v___x_1656_ = lean_usize_dec_lt(v_i_1649_, v_sz_1648_);
if (v___x_1656_ == 0)
{
return v_b_1650_;
}
else
{
lean_object* v_a_1657_; lean_object* v_fst_1658_; 
v_a_1657_ = lean_array_uget_borrowed(v_as_1647_, v_i_1649_);
v_fst_1658_ = lean_ctor_get(v_a_1657_, 0);
if (lean_obj_tag(v_fst_1658_) == 1)
{
lean_object* v_val_1659_; lean_object* v_snd_1660_; lean_object* v_s_1661_; lean_object* v_wrap_1662_; lean_object* v___y_1664_; lean_object* v___y_1667_; uint8_t v___x_1678_; 
v_val_1659_ = lean_ctor_get(v_fst_1658_, 0);
v_snd_1660_ = lean_ctor_get(v_a_1657_, 1);
v_s_1661_ = lean_ctor_get(v_val_1659_, 0);
v_wrap_1662_ = lean_ctor_get(v_val_1659_, 1);
v___x_1678_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_s_1661_);
if (v___x_1678_ == 0)
{
uint8_t v___x_1679_; 
v___x_1679_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_snd_1660_);
if (v___x_1679_ == 0)
{
lean_object* v_doc_1680_; lean_object* v_doc_1681_; uint8_t v___x_1682_; 
v_doc_1680_ = lean_ctor_get(v_s_1661_, 0);
v_doc_1681_ = lean_ctor_get(v_snd_1660_, 0);
v___x_1682_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1680_);
if (v___x_1682_ == 0)
{
uint8_t v___x_1683_; 
v___x_1683_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1681_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
lean_inc(v_doc_1681_);
lean_inc(v_doc_1680_);
v___x_1684_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1680_, v_doc_1681_);
v___x_1685_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1684_);
v___y_1667_ = v___x_1685_;
goto v___jp_1666_;
}
else
{
lean_object* v___x_1686_; 
lean_inc(v_doc_1680_);
v___x_1686_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1680_);
v___y_1667_ = v___x_1686_;
goto v___jp_1666_;
}
}
else
{
lean_object* v___x_1687_; 
lean_inc(v_doc_1681_);
v___x_1687_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1681_);
v___y_1667_ = v___x_1687_;
goto v___jp_1666_;
}
}
else
{
lean_inc_ref(v_s_1661_);
v___y_1667_ = v_s_1661_;
goto v___jp_1666_;
}
}
else
{
lean_inc(v_snd_1660_);
v___y_1667_ = v_snd_1660_;
goto v___jp_1666_;
}
v___jp_1663_:
{
lean_object* v___x_1665_; 
lean_inc_ref(v_wrap_1662_);
v___x_1665_ = lean_apply_1(v_wrap_1662_, v___y_1664_);
v_a_1652_ = v___x_1665_;
goto v___jp_1651_;
}
v___jp_1666_:
{
uint8_t v___x_1668_; 
v___x_1668_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_1667_);
if (v___x_1668_ == 0)
{
uint8_t v___x_1669_; 
v___x_1669_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_b_1650_);
if (v___x_1669_ == 0)
{
lean_object* v_doc_1670_; lean_object* v_doc_1671_; uint8_t v___x_1672_; 
v_doc_1670_ = lean_ctor_get(v___y_1667_, 0);
lean_inc(v_doc_1670_);
lean_dec_ref(v___y_1667_);
v_doc_1671_ = lean_ctor_get(v_b_1650_, 0);
lean_inc(v_doc_1671_);
lean_dec_ref(v_b_1650_);
v___x_1672_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1670_);
if (v___x_1672_ == 0)
{
uint8_t v___x_1673_; 
v___x_1673_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1671_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1674_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1670_, v_doc_1671_);
v___x_1675_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1674_);
v___y_1664_ = v___x_1675_;
goto v___jp_1663_;
}
else
{
lean_object* v___x_1676_; 
lean_dec(v_doc_1671_);
v___x_1676_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1670_);
v___y_1664_ = v___x_1676_;
goto v___jp_1663_;
}
}
else
{
lean_object* v___x_1677_; 
lean_dec(v_doc_1670_);
v___x_1677_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1671_);
v___y_1664_ = v___x_1677_;
goto v___jp_1663_;
}
}
else
{
lean_dec_ref(v_b_1650_);
v___y_1664_ = v___y_1667_;
goto v___jp_1663_;
}
}
else
{
lean_dec_ref(v___y_1667_);
v___y_1664_ = v_b_1650_;
goto v___jp_1663_;
}
}
}
else
{
lean_object* v_snd_1688_; uint8_t v___x_1689_; 
v_snd_1688_ = lean_ctor_get(v_a_1657_, 1);
v___x_1689_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_snd_1688_);
if (v___x_1689_ == 0)
{
uint8_t v___x_1690_; 
v___x_1690_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_b_1650_);
if (v___x_1690_ == 0)
{
lean_object* v_doc_1691_; lean_object* v_doc_1692_; uint8_t v___x_1693_; 
v_doc_1691_ = lean_ctor_get(v_snd_1688_, 0);
v_doc_1692_ = lean_ctor_get(v_b_1650_, 0);
lean_inc(v_doc_1692_);
lean_dec_ref(v_b_1650_);
v___x_1693_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1691_);
if (v___x_1693_ == 0)
{
uint8_t v___x_1694_; 
v___x_1694_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1692_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
lean_inc(v_doc_1691_);
v___x_1695_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1691_, v_doc_1692_);
v___x_1696_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1695_);
v_a_1652_ = v___x_1696_;
goto v___jp_1651_;
}
else
{
lean_object* v___x_1697_; 
lean_dec(v_doc_1692_);
lean_inc(v_doc_1691_);
v___x_1697_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1691_);
v_a_1652_ = v___x_1697_;
goto v___jp_1651_;
}
}
else
{
lean_object* v___x_1698_; 
v___x_1698_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1692_);
v_a_1652_ = v___x_1698_;
goto v___jp_1651_;
}
}
else
{
lean_dec_ref(v_b_1650_);
lean_inc(v_snd_1688_);
v_a_1652_ = v_snd_1688_;
goto v___jp_1651_;
}
}
else
{
v_a_1652_ = v_b_1650_;
goto v___jp_1651_;
}
}
}
v___jp_1651_:
{
size_t v___x_1653_; size_t v___x_1654_; 
v___x_1653_ = ((size_t)1ULL);
v___x_1654_ = lean_usize_add(v_i_1649_, v___x_1653_);
v_i_1649_ = v___x_1654_;
v_b_1650_ = v_a_1652_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_TaggedDoc_combine_spec__0___boxed(lean_object* v_as_1699_, lean_object* v_sz_1700_, lean_object* v_i_1701_, lean_object* v_b_1702_){
_start:
{
size_t v_sz_boxed_1703_; size_t v_i_boxed_1704_; lean_object* v_res_1705_; 
v_sz_boxed_1703_ = lean_unbox_usize(v_sz_1700_);
lean_dec(v_sz_1700_);
v_i_boxed_1704_ = lean_unbox_usize(v_i_1701_);
lean_dec(v_i_1701_);
v_res_1705_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_TaggedDoc_combine_spec__0(v_as_1699_, v_sz_boxed_1703_, v_i_boxed_1704_, v_b_1702_);
lean_dec_ref(v_as_1699_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object* v_cs_1706_){
_start:
{
lean_object* v_entries_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; 
v_entries_1707_ = l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_filterEmptyDocs(v_cs_1706_);
v___x_1708_ = lean_array_get_size(v_entries_1707_);
v___x_1709_ = lean_unsigned_to_nat(0u);
v___x_1710_ = lean_nat_dec_eq(v___x_1708_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; uint8_t v___x_1712_; 
v___x_1711_ = lean_unsigned_to_nat(1u);
v___x_1712_ = lean_nat_dec_eq(v___x_1708_, v___x_1711_);
if (v___x_1712_ == 0)
{
lean_object* v_entries_1713_; lean_object* v_combined_1714_; lean_object* v___x_1715_; size_t v_sz_1716_; size_t v___x_1717_; lean_object* v___x_1718_; 
v_entries_1713_ = l___private_Lean_Fmt_FmtM_Primitives_0__Lean_Fmt_TaggedDoc_combine_normalizeSeps(v_entries_1707_);
v_combined_1714_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_1715_ = l_Array_reverse___redArg(v_entries_1713_);
v_sz_1716_ = lean_array_size(v___x_1715_);
v___x_1717_ = ((size_t)0ULL);
v___x_1718_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_TaggedDoc_combine_spec__0(v___x_1715_, v_sz_1716_, v___x_1717_, v_combined_1714_);
lean_dec_ref(v___x_1715_);
return v___x_1718_;
}
else
{
lean_object* v___x_1719_; lean_object* v_snd_1720_; lean_object* v_fst_1721_; 
v___x_1719_ = lean_array_fget(v_entries_1707_, v___x_1709_);
lean_dec_ref(v_entries_1707_);
v_snd_1720_ = lean_ctor_get(v___x_1719_, 1);
lean_inc(v_snd_1720_);
lean_dec(v___x_1719_);
v_fst_1721_ = lean_ctor_get(v_snd_1720_, 0);
lean_inc(v_fst_1721_);
lean_dec(v_snd_1720_);
return v_fst_1721_;
}
}
else
{
lean_object* v___x_1722_; 
lean_dec_ref(v_entries_1707_);
v___x_1722_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_1722_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_combine___boxed(lean_object* v_cs_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_Lean_Fmt_TaggedDoc_combine(v_cs_1723_);
lean_dec_ref(v_cs_1723_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine(lean_object* v_lhs_1725_, lean_object* v_sep_1726_, lean_object* v_rhs_1727_, uint8_t v_allowFlattening_1728_){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v_nonStickyDoc_1738_; lean_object* v___x_1739_; 
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v_lhs_1725_);
lean_inc_ref(v_sep_1726_);
lean_inc_ref(v___x_1729_);
v___x_1730_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1729_, v_sep_1726_);
v___x_1731_ = lean_box(0);
lean_inc_ref(v_rhs_1727_);
v___x_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1732_, 0, v_rhs_1727_);
v___x_1733_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1731_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
lean_ctor_set(v___x_1733_, 2, v___x_1731_);
v___x_1734_ = lean_unsigned_to_nat(2u);
v___x_1735_ = lean_mk_empty_array_with_capacity(v___x_1734_);
lean_inc_ref(v___x_1735_);
v___x_1736_ = lean_array_push(v___x_1735_, v___x_1730_);
v___x_1737_ = lean_array_push(v___x_1736_, v___x_1733_);
v_nonStickyDoc_1738_ = l_Lean_Fmt_TaggedDoc_combine(v___x_1737_);
lean_dec_ref(v___x_1737_);
v___x_1739_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_rhs_1727_);
if (lean_obj_tag(v___x_1739_) == 1)
{
lean_object* v_val_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1765_; 
v_val_1740_ = lean_ctor_get(v___x_1739_, 0);
v_isSharedCheck_1765_ = !lean_is_exclusive(v___x_1739_);
if (v_isSharedCheck_1765_ == 0)
{
v___x_1742_ = v___x_1739_;
v_isShared_1743_ = v_isSharedCheck_1765_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_val_1740_);
lean_dec(v___x_1739_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1765_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v_wrap_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1763_; 
v_wrap_1744_ = lean_ctor_get(v_sep_1726_, 1);
v_isSharedCheck_1763_ = !lean_is_exclusive(v_sep_1726_);
if (v_isSharedCheck_1763_ == 0)
{
lean_object* v_unused_1764_; 
v_unused_1764_ = lean_ctor_get(v_sep_1726_, 0);
lean_dec(v_unused_1764_);
v___x_1746_ = v_sep_1726_;
v_isShared_1747_ = v_isSharedCheck_1763_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_wrap_1744_);
lean_dec(v_sep_1726_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1763_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v_stickyVariant_1748_; lean_object* v___x_1749_; lean_object* v_stickySep_1751_; 
v_stickyVariant_1748_ = lean_ctor_get(v_val_1740_, 0);
v___x_1749_ = l_Lean_Fmt_TaggedDoc_space;
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 0, v___x_1749_);
v_stickySep_1751_ = v___x_1746_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1762_, 1, v_wrap_1744_);
v_stickySep_1751_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
lean_object* v___x_1752_; lean_object* v___x_1754_; 
v___x_1752_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1729_, v_stickySep_1751_);
lean_inc_ref(v_stickyVariant_1748_);
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 0, v_stickyVariant_1748_);
v___x_1754_ = v___x_1742_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v_stickyVariant_1748_);
v___x_1754_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v_stickyDoc_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1755_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1731_);
lean_ctor_set(v___x_1755_, 1, v___x_1754_);
lean_ctor_set(v___x_1755_, 2, v___x_1731_);
v___x_1756_ = lean_array_push(v___x_1735_, v___x_1752_);
v___x_1757_ = lean_array_push(v___x_1756_, v___x_1755_);
v_stickyDoc_1758_ = l_Lean_Fmt_TaggedDoc_combine(v___x_1757_);
lean_dec_ref(v___x_1757_);
v___x_1759_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v_val_1740_, v_allowFlattening_1728_);
lean_dec(v_val_1740_);
v___x_1760_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_nonStickyDoc_1738_, v_stickyDoc_1758_, v___x_1759_);
lean_dec(v___x_1759_);
return v___x_1760_;
}
}
}
}
}
else
{
lean_dec(v___x_1739_);
lean_dec_ref(v___x_1735_);
lean_dec_ref_known(v___x_1729_, 1);
lean_dec_ref(v_sep_1726_);
return v_nonStickyDoc_1738_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine___boxed(lean_object* v_lhs_1766_, lean_object* v_sep_1767_, lean_object* v_rhs_1768_, lean_object* v_allowFlattening_1769_){
_start:
{
uint8_t v_allowFlattening_boxed_1770_; lean_object* v_res_1771_; 
v_allowFlattening_boxed_1770_ = lean_unbox(v_allowFlattening_1769_);
v_res_1771_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_1766_, v_sep_1767_, v_rhs_1768_, v_allowFlattening_boxed_1770_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object* v_body_1772_){
_start:
{
lean_object* v___x_1773_; 
v___x_1773_ = l_Lean_Fmt_TaggedDoc_aligned(v_body_1772_);
return v___x_1773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg(lean_object* v_f_1774_, size_t v_sz_1775_, size_t v_i_1776_, lean_object* v_bs_1777_){
_start:
{
uint8_t v___x_1778_; 
v___x_1778_ = lean_usize_dec_lt(v_i_1776_, v_sz_1775_);
if (v___x_1778_ == 0)
{
lean_dec_ref(v_f_1774_);
return v_bs_1777_;
}
else
{
lean_object* v_v_1779_; lean_object* v___x_1780_; lean_object* v_bs_x27_1781_; lean_object* v___y_1783_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; uint8_t v___x_1791_; 
v_v_1779_ = lean_array_uget(v_bs_1777_, v_i_1776_);
v___x_1780_ = lean_unsigned_to_nat(0u);
v_bs_x27_1781_ = lean_array_uset(v_bs_1777_, v_i_1776_, v___x_1780_);
v___x_1788_ = lean_usize_to_nat(v_i_1776_);
v___x_1789_ = lean_unsigned_to_nat(2u);
v___x_1790_ = lean_nat_mod(v___x_1788_, v___x_1789_);
lean_dec(v___x_1788_);
v___x_1791_ = lean_nat_dec_eq(v___x_1790_, v___x_1780_);
lean_dec(v___x_1790_);
if (v___x_1791_ == 0)
{
v___y_1783_ = v_v_1779_;
goto v___jp_1782_;
}
else
{
lean_object* v___x_1792_; 
lean_inc_ref(v_f_1774_);
v___x_1792_ = lean_apply_1(v_f_1774_, v_v_1779_);
v___y_1783_ = v___x_1792_;
goto v___jp_1782_;
}
v___jp_1782_:
{
size_t v___x_1784_; size_t v___x_1785_; lean_object* v___x_1786_; 
v___x_1784_ = ((size_t)1ULL);
v___x_1785_ = lean_usize_add(v_i_1776_, v___x_1784_);
v___x_1786_ = lean_array_uset(v_bs_x27_1781_, v_i_1776_, v___y_1783_);
v_i_1776_ = v___x_1785_;
v_bs_1777_ = v___x_1786_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg___boxed(lean_object* v_f_1793_, lean_object* v_sz_1794_, lean_object* v_i_1795_, lean_object* v_bs_1796_){
_start:
{
size_t v_sz_boxed_1797_; size_t v_i_boxed_1798_; lean_object* v_res_1799_; 
v_sz_boxed_1797_ = lean_unbox_usize(v_sz_1794_);
lean_dec(v_sz_1794_);
v_i_boxed_1798_ = lean_unbox_usize(v_i_1795_);
lean_dec(v_i_1795_);
v_res_1799_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg(v_f_1793_, v_sz_boxed_1797_, v_i_boxed_1798_, v_bs_1796_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_mapElems___redArg(lean_object* v_a_1800_, lean_object* v_f_1801_){
_start:
{
size_t v_sz_1802_; size_t v___x_1803_; lean_object* v___x_1804_; 
v_sz_1802_ = lean_array_size(v_a_1800_);
v___x_1803_ = ((size_t)0ULL);
v___x_1804_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg(v_f_1801_, v_sz_1802_, v___x_1803_, v_a_1800_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_mapElems(lean_object* v_sep_1805_, lean_object* v_a_1806_, lean_object* v_f_1807_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = l_Lean_Fmt_TaggedDoc_SepArray_mapElems___redArg(v_a_1806_, v_f_1807_);
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_mapElems___boxed(lean_object* v_sep_1809_, lean_object* v_a_1810_, lean_object* v_f_1811_){
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l_Lean_Fmt_TaggedDoc_SepArray_mapElems(v_sep_1809_, v_a_1810_, v_f_1811_);
lean_dec_ref(v_sep_1809_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0(lean_object* v_f_1813_, lean_object* v_as_1814_, size_t v_sz_1815_, size_t v_i_1816_, lean_object* v_bs_1817_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___redArg(v_f_1813_, v_sz_1815_, v_i_1816_, v_bs_1817_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0___boxed(lean_object* v_f_1819_, lean_object* v_as_1820_, lean_object* v_sz_1821_, lean_object* v_i_1822_, lean_object* v_bs_1823_){
_start:
{
size_t v_sz_boxed_1824_; size_t v_i_boxed_1825_; lean_object* v_res_1826_; 
v_sz_boxed_1824_ = lean_unbox_usize(v_sz_1821_);
lean_dec(v_sz_1821_);
v_i_boxed_1825_ = lean_unbox_usize(v_i_1822_);
lean_dec(v_i_1822_);
v_res_1826_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_TaggedDoc_SepArray_mapElems_spec__0(v_f_1819_, v_as_1820_, v_sz_boxed_1824_, v_i_boxed_1825_, v_bs_1823_);
lean_dec_ref(v_as_1820_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_pushElem(lean_object* v_sep_1827_, lean_object* v_a_1828_, lean_object* v_elem_1829_){
_start:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; uint8_t v___x_1834_; 
v___x_1830_ = lean_array_get_size(v_a_1828_);
v___x_1831_ = lean_unsigned_to_nat(2u);
v___x_1832_ = lean_nat_mod(v___x_1830_, v___x_1831_);
v___x_1833_ = lean_unsigned_to_nat(0u);
v___x_1834_ = lean_nat_dec_eq(v___x_1832_, v___x_1833_);
lean_dec(v___x_1832_);
if (v___x_1834_ == 0)
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; 
v___x_1835_ = l_Lean_Fmt_Doc_text___override___redArg(v_sep_1827_);
v___x_1836_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1835_);
v___x_1837_ = lean_mk_empty_array_with_capacity(v___x_1831_);
v___x_1838_ = lean_array_push(v___x_1837_, v___x_1836_);
v___x_1839_ = lean_array_push(v___x_1838_, v_elem_1829_);
v___x_1840_ = l_Array_append___redArg(v_a_1828_, v___x_1839_);
lean_dec_ref(v___x_1839_);
return v___x_1840_;
}
else
{
lean_object* v___x_1841_; 
lean_dec_ref(v_sep_1827_);
v___x_1841_ = lean_array_push(v_a_1828_, v_elem_1829_);
return v___x_1841_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(lean_object* v_a_1842_){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1843_ = lean_array_get_size(v_a_1842_);
v___x_1844_ = lean_unsigned_to_nat(1u);
v___x_1845_ = lean_nat_add(v___x_1843_, v___x_1844_);
v___x_1846_ = lean_nat_shiftr(v___x_1845_, v___x_1844_);
lean_dec(v___x_1845_);
return v___x_1846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg___boxed(lean_object* v_a_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(v_a_1847_);
lean_dec_ref(v_a_1847_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems(lean_object* v_sep_1849_, lean_object* v_a_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(v_a_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___boxed(lean_object* v_sep_1852_, lean_object* v_a_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l_Lean_Fmt_TaggedDoc_SepArray_numElems(v_sep_1852_, v_a_1853_);
lean_dec_ref(v_a_1853_);
lean_dec_ref(v_sep_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___lam__0(lean_object* v_docs_1855_){
_start:
{
lean_inc_ref(v_docs_1855_);
return v_docs_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___lam__0___boxed(lean_object* v_docs_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___lam__0(v_docs_1856_);
lean_dec_ref(v_docs_1856_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg(){
_start:
{
lean_object* v___f_1860_; 
v___f_1860_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0));
return v___f_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___boxed(lean_object* v___dummy_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg();
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray(lean_object* v_sep_1863_){
_start:
{
lean_object* v___f_1864_; 
v___f_1864_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0));
return v___f_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___boxed(lean_object* v_sep_1865_){
_start:
{
lean_object* v_res_1866_; 
v_res_1866_ = l_Lean_Fmt_TaggedDoc_instCoeArraySepArray(v_sep_1865_);
lean_dec_ref(v_sep_1865_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___redArg(){
_start:
{
lean_object* v___f_1868_; 
v___f_1868_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0));
return v___f_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___redArg___boxed(lean_object* v___dummy_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___redArg();
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray(lean_object* v_sep_1871_){
_start:
{
lean_object* v___f_1872_; 
v___f_1872_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instCoeArraySepArray___redArg___closed__0));
return v___f_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray___boxed(lean_object* v_sep_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_Fmt_TaggedDoc_instCoeOutSepArrayArray(v_sep_1873_);
lean_dec_ref(v_sep_1873_);
return v_res_1874_;
}
}
static uint8_t _init_l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited_default(void){
_start:
{
uint8_t v___x_1875_; 
v___x_1875_ = 0;
return v___x_1875_;
}
}
static uint8_t _init_l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited(void){
_start:
{
uint8_t v___x_1876_; 
v___x_1876_ = 0;
return v___x_1876_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_mkSelfDelimited___lam__0(uint8_t v_v_1885_, lean_object* v_x_1886_){
_start:
{
return v_v_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited___lam__0___boxed(lean_object* v_v_1887_, lean_object* v_x_1888_){
_start:
{
uint8_t v_v_boxed_1889_; uint8_t v_res_1890_; lean_object* v_r_1891_; 
v_v_boxed_1889_ = lean_unbox(v_v_1887_);
v_res_1890_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited___lam__0(v_v_boxed_1889_, v_x_1888_);
lean_dec_ref(v_x_1888_);
v_r_1891_ = lean_box(v_res_1890_);
return v_r_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited(lean_object* v_doc_1893_, uint8_t v_isBracketed_1894_){
_start:
{
lean_object* v___f_1895_; uint8_t v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___f_1895_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_mkSelfDelimited___closed__0));
v___x_1896_ = 0;
v___x_1897_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14_));
v___x_1898_ = lean_box(v___x_1896_);
v___x_1899_ = lean_box(v_isBracketed_1894_);
v___x_1900_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v___x_1898_, v___x_1897_, v_doc_1893_, v___x_1899_, v___f_1895_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited___boxed(lean_object* v_doc_1901_, lean_object* v_isBracketed_1902_){
_start:
{
uint8_t v_isBracketed_boxed_1903_; lean_object* v_res_1904_; 
v_isBracketed_boxed_1903_ = lean_unbox(v_isBracketed_1902_);
v_res_1904_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_1901_, v_isBracketed_boxed_1903_);
return v_res_1904_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isSelfDelimited(lean_object* v_doc_1905_){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1906_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14_));
v___x_1907_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_1906_, v_doc_1905_);
if (!lean_is_scalar(v___x_1907_))
{
uint8_t v___x_1909_; 
lean_dec_ref_known(v___x_1907_, 1);
v___x_1909_ = 1;
return v___x_1909_;
}
else
{
uint8_t v___x_1908_; 
v___x_1908_ = 0;
return v___x_1908_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isSelfDelimited___boxed(lean_object* v_doc_1910_){
_start:
{
uint8_t v_res_1911_; lean_object* v_r_1912_; 
v_res_1911_ = l_Lean_Fmt_TaggedDoc_isSelfDelimited(v_doc_1910_);
v_r_1912_ = lean_box(v_res_1911_);
return v_r_1912_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isBracketed(lean_object* v_doc_1913_){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1914_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_697857363____hygCtx___hyg_14_));
v___x_1915_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_1914_, v_doc_1913_);
if (!lean_is_scalar(v___x_1915_))
{
lean_object* v_val_1917_; uint8_t v___x_1918_; 
v_val_1917_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_val_1917_);
lean_dec_ref_known(v___x_1915_, 1);
v___x_1918_ = lean_unbox(v_val_1917_);
lean_dec(v_val_1917_);
return v___x_1918_;
}
else
{
uint8_t v___x_1916_; 
v___x_1916_ = 0;
return v___x_1916_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isBracketed___boxed(lean_object* v_doc_1919_){
_start:
{
uint8_t v_res_1920_; lean_object* v_r_1921_; 
v_res_1920_ = l_Lean_Fmt_TaggedDoc_isBracketed(v_doc_1919_);
v_r_1921_ = lean_box(v_res_1920_);
return v_r_1921_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback_default(void){
_start:
{
lean_object* v___x_1922_; 
v___x_1922_ = lean_box(0);
return v___x_1922_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback(void){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_box(0);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback___lam__0(lean_object* v_v_1932_, lean_object* v_x_1933_){
_start:
{
return v_v_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback___lam__0___boxed(lean_object* v_v_1934_, lean_object* v_x_1935_){
_start:
{
lean_object* v_res_1936_; 
v_res_1936_ = l_Lean_Fmt_TaggedDoc_mkRawFallback___lam__0(v_v_1934_, v_x_1935_);
lean_dec_ref(v_x_1935_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback(lean_object* v_doc_1938_){
_start:
{
lean_object* v___f_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; 
v___f_1939_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_mkRawFallback___closed__0));
v___x_1940_ = lean_box(0);
v___x_1941_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13_));
v___x_1942_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v___x_1940_, v___x_1941_, v_doc_1938_, v___x_1940_, v___f_1939_);
return v___x_1942_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_isRawFallback(lean_object* v_doc_1943_){
_start:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1944_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2727796885____hygCtx___hyg_13_));
v___x_1945_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_1944_, v_doc_1943_);
if (!lean_is_scalar(v___x_1945_))
{
uint8_t v___x_1947_; 
lean_dec_ref_known(v___x_1945_, 1);
v___x_1947_ = 1;
return v___x_1947_;
}
else
{
uint8_t v___x_1946_; 
v___x_1946_ = 0;
return v___x_1946_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_isRawFallback___boxed(lean_object* v_doc_1948_){
_start:
{
uint8_t v_res_1949_; lean_object* v_r_1950_; 
v_res_1949_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_doc_1948_);
v_r_1950_ = lean_box(v_res_1949_);
return v_r_1950_;
}
}
static uint8_t _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned_default(void){
_start:
{
uint8_t v___x_1951_; 
v___x_1951_ = 0;
return v___x_1951_;
}
}
static uint8_t _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned(void){
_start:
{
uint8_t v___x_1952_; 
v___x_1952_ = 0;
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_pseudoAligned(lean_object* v_doc_1961_, uint8_t v_mustBeRespected_1962_){
_start:
{
lean_object* v___f_1963_; uint8_t v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___f_1963_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_mkSelfDelimited___closed__0));
v___x_1964_ = 0;
v___x_1965_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14_));
v___x_1966_ = lean_box(v___x_1964_);
v___x_1967_ = lean_box(v_mustBeRespected_1962_);
v___x_1968_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v___x_1966_, v___x_1965_, v_doc_1961_, v___x_1967_, v___f_1963_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_pseudoAligned___boxed(lean_object* v_doc_1969_, lean_object* v_mustBeRespected_1970_){
_start:
{
uint8_t v_mustBeRespected_boxed_1971_; lean_object* v_res_1972_; 
v_mustBeRespected_boxed_1971_ = lean_unbox(v_mustBeRespected_1970_);
v_res_1972_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_1969_, v_mustBeRespected_boxed_1971_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(lean_object* v_doc_1973_){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1974_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2686743071____hygCtx___hyg_14_));
v___x_1975_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_1974_, v_doc_1973_);
return v___x_1975_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_TaggedDoc_needsAppBrackets(lean_object* v_doc_1976_){
_start:
{
uint8_t v___x_1977_; 
lean_inc_ref(v_doc_1976_);
v___x_1977_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_doc_1976_);
if (v___x_1977_ == 0)
{
uint8_t v___x_1978_; 
v___x_1978_ = l_Lean_Fmt_TaggedDoc_isCompoundAtomic(v_doc_1976_);
if (v___x_1978_ == 0)
{
uint8_t v___x_1979_; 
v___x_1979_ = l_Lean_Fmt_TaggedDoc_isSelfDelimited(v_doc_1976_);
if (v___x_1979_ == 0)
{
uint8_t v___x_1980_; 
v___x_1980_ = 1;
return v___x_1980_;
}
else
{
return v___x_1977_;
}
}
else
{
lean_dec_ref(v_doc_1976_);
return v___x_1977_;
}
}
else
{
lean_dec_ref(v_doc_1976_);
return v___x_1977_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_needsAppBrackets___boxed(lean_object* v_doc_1981_){
_start:
{
uint8_t v_res_1982_; lean_object* v_r_1983_; 
v_res_1982_ = l_Lean_Fmt_TaggedDoc_needsAppBrackets(v_doc_1981_);
v_r_1983_ = lean_box(v_res_1982_);
return v_r_1983_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented_default(void){
_start:
{
lean_object* v___x_1984_; 
v___x_1984_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
return v___x_1984_;
}
}
static lean_object* _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented(void){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_pseudoDedented(lean_object* v_indentedVariant_1995_, lean_object* v_dedentedVariant_1996_){
_start:
{
lean_object* v___f_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___f_1997_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_pseudoDedented___closed__0));
v___x_1998_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1999_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14_));
v___x_2000_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v___x_1998_, v___x_1999_, v_indentedVariant_1995_, v_dedentedVariant_1996_, v___f_1997_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TaggedDoc_getPseudoDedented_x3f(lean_object* v_doc_2001_){
_start:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; 
v___x_2002_ = ((lean_object*)(l_Lean_Fmt_TaggedDoc_instImpl_00___x40_Lean_Fmt_FmtM_Primitives_2951978202____hygCtx___hyg_14_));
v___x_2003_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_2002_, v_doc_2001_);
return v___x_2003_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Attribute(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_FmtM_Primitives(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Attribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_multiLineRawTagId = _init_l_Lean_Fmt_multiLineRawTagId();
lean_mark_persistent(l_Lean_Fmt_multiLineRawTagId);
l_Lean_Fmt_firstSyntaxTagId = _init_l_Lean_Fmt_firstSyntaxTagId();
lean_mark_persistent(l_Lean_Fmt_firstSyntaxTagId);
l_Lean_Fmt_TaggedDoc_failure = _init_l_Lean_Fmt_TaggedDoc_failure();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_failure);
l_Lean_Fmt_TaggedDoc_nl = _init_l_Lean_Fmt_TaggedDoc_nl();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_nl);
l_Lean_Fmt_TaggedDoc_break = _init_l_Lean_Fmt_TaggedDoc_break();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_break);
l_Lean_Fmt_TaggedDoc_hardNl = _init_l_Lean_Fmt_TaggedDoc_hardNl();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_hardNl);
l_Lean_Fmt_TaggedDoc_empty = _init_l_Lean_Fmt_TaggedDoc_empty();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_empty);
l_Lean_Fmt_TaggedDoc_space = _init_l_Lean_Fmt_TaggedDoc_space();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_space);
l_Lean_Fmt_TaggedDoc_softSpace = _init_l_Lean_Fmt_TaggedDoc_softSpace();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_softSpace);
l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind_default = _init_l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind_default();
l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind = _init_l_Lean_Fmt_TaggedDoc_instInhabitedStickynessKind();
l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default = _init_l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default);
l_Lean_Fmt_TaggedDoc_instInhabitedSticky = _init_l_Lean_Fmt_TaggedDoc_instInhabitedSticky();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_instInhabitedSticky);
l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited_default = _init_l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited_default();
l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited = _init_l_Lean_Fmt_TaggedDoc_instInhabitedSelfDelimited();
l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback_default = _init_l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback_default();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback_default);
l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback = _init_l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_instInhabitedRawFallback);
l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned_default = _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned_default();
l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned = _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoAligned();
l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented_default = _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented_default();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented_default);
l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented = _init_l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented();
lean_mark_persistent(l_Lean_Fmt_TaggedDoc_instInhabitedPseudoDedented);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_FmtM_Primitives(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Attribute(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_FmtM_Primitives(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Attribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_Primitives(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_FmtM_Primitives(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_FmtM_Primitives(builtin);
}
#ifdef __cplusplus
}
#endif
