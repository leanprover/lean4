// Lean compiler output
// Module: Lean.Fmt.FmtM.Layouts
// Imports: public import Lean.Fmt.FmtM.Primitives import Init.Data import Init.While import Std.Data.Iterators.Producers.Range import Std.Data.Iterators.Combinators.StepSize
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
extern lean_object* l_Lean_Fmt_instInhabitedTaggedDoc_default;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_space;
extern lean_object* l_Lean_Fmt_TaggedDoc_softSpace;
extern lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
extern lean_object* l_Lean_Fmt_TaggedDoc_nl;
lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_break;
lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpace(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_untagged(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Fmt_TaggedDoc_join(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_joinUsing(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_flattened(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_oneOf(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fillWith(lean_object*, lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_instInhabitedFillable_default___redArg(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_PtrKey_ofKey___redArg(lean_object*);
extern lean_object* l_Lean_Fmt_multiLineRawTagId;
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_pseudoAligned(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq(uint8_t, uint8_t);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepBefore(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_withStickyAlt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_getSticky_x3f(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_aligned(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_propagateStickyness(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isBracketed(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_sticky(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_unindented(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_guarded(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fill(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries(lean_object*);
lean_object* l_Lean_Fmt_Doc_hardNl___redArg();
uint8_t l_Lean_Fmt_TaggedDoc_isRawFallback(lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isAtomic(lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isSelfDelimited(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_isAlwaysEmpty___boxed(lean_object*);
lean_object* l_Array_popWhile___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_join___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_flattened___override___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_oneOf___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_empty___redArg();
lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnHeight(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fillWrapping(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fillSomeUsingSpaceWrapping(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_unflattenable(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Layouts_array___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Layouts_array___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_array___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_array(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_array___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_lines___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_lines___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_lines___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_lines___boxed(lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_spacedLines(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomic___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomicInfixOperator(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomicInfixOperator___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_spacedAtomic___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_fill(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_fill___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingSep_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingSep_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingNl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingNl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSep_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSep_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSpacedSep_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSpacedSep_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_SepArrayFormat_trailingSep(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_trailingSep___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Fmt_Layouts_array___closed__0_value),((lean_object*)&l_Lean_Fmt_Layouts_array___closed__0_value)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_sepArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_sepArray___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepArray___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_sepLines___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_sepLines___closed__0;
static lean_once_cell_t l_Lean_Fmt_Layouts_sepLines___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_sepLines___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepLines(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepLines___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_sepFill___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_sepFill___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_sepFill___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepFill(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepFill___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1;
static lean_once_cell_t l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Layouts_retainedWhitespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Layouts_retainedWhitespace___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_retainedWhitespace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_Layouts_retainedWhitespace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Fmt_Layouts_retainedWhitespace___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_Layouts_retainedWhitespace___closed__1 = (const lean_object*)&l_Lean_Fmt_Layouts_retainedWhitespace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_retainedWhitespace(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_retainedWhitespace___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_unsafe__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_isAligned___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_isAligned___redArg___closed__0;
static lean_once_cell_t l_Lean_Fmt_Layouts_isAligned___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_isAligned___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_isAligned(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0;
static lean_once_cell_t l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1;
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_prefixOperator___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_postfixOperator(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_postfixOperator___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_permitDenseLayout(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_permitDenseLayout___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__1_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_nested, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__3_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_isAlwaysEmpty___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Fmt_Layouts_array___closed__0_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__1_value)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Layouts"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "infixOperator"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__4 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__4_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "compactFirstOperationAssertion"};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__5 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__5_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__2_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 54, 146, 101, 77, 208, 96, 214)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__4_value),LEAN_SCALAR_PTR_LITERAL(245, 49, 203, 135, 141, 45, 148, 127)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value_aux_3),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__5_value),LEAN_SCALAR_PTR_LITERAL(186, 171, 99, 10, 123, 142, 237, 98)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__0_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__6_value)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__7 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__7_value;
LEAN_EXPORT const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Layouts_infixOperator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_Layouts_infixOperator___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_infixOperator___closed__0_value;
static const lean_array_object l_Lean_Fmt_Layouts_infixOperator___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_Layouts_infixOperator___closed__1 = (const lean_object*)&l_Lean_Fmt_Layouts_infixOperator___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_infixOperator___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_typeAscription___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_dense_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_dense_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_sparse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_sparse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_bracketed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_Layouts_bracketed___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_bracketed___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_parens___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_parens___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_parens___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_parenthesizedSeq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alt(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_alts___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_alts___closed__0;
static lean_once_cell_t l_Lean_Fmt_Layouts_alts___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_alts___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alts(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alts___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sticky_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sticky_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_nonSticky_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_nonSticky_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Fmt_Layouts_sepFill___closed__0_value)}};
static const lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_Layouts_sepFill___closed__0_value)}};
static const lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__1 = (const lean_object*)&l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(lean_object*);
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Layouts_applicationWithSomeFilled___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_applicationWithSomeFilled___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_application(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_application___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PseudoApplicationFormat_toApplicationFormat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_sep_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_sep_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_elems_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_elems_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_Layouts_array___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_Layouts_metaApplication___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_Layouts_metaApplication___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_metaApplication___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_pipeOperator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_pipeOperator___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_pipeOperator___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_pipeOperator(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_instInhabitedBlock;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___lam__0(lean_object*);
static const lean_closure_object l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_Layouts_instCoeTaggedDocBlock = (const lean_object*)&l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Layouts_blocks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Layouts_blocks___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_blocks___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_blocks___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Layouts_tuple___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Layouts_tuple___closed__0;
static const lean_ctor_object l_Lean_Fmt_Layouts_tuple___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_tuple___closed__1 = (const lean_object*)&l_Lean_Fmt_Layouts_tuple___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_tuple(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_tuple___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_collection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_Layouts_localSignature___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Layouts_localSignature___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Fmt_Layouts_localSignature___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_localSignature___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_Layouts_localSignature___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_localSignature___closed__1 = (const lean_object*)&l_Lean_Fmt_Layouts_localSignature___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_Layouts_globalSignature___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Layouts_globalSignature___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Layouts_globalSignature___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_globalSignature___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_matchDeclaration(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_whereDeclaration___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_whereDeclaration___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_whereDeclaration___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_Layouts_binder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Layouts_fill___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Layouts_binder___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_binder___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_binder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_binder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_letDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_letDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_letDecl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_letDecl(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_letDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_quantified(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Layouts_subtype___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_Layouts_subtype___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_subtype___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_subtype(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Layouts_conditional___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Layouts_conditional___closed__0 = (const lean_object*)&l_Lean_Fmt_Layouts_conditional___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_conditional(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_conditional___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_strLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 3)
{
uint8_t v_allowFlattening_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v_allowFlattening_7_ = lean_ctor_get_uint8(v_t_5_, 0);
v___x_8_ = lean_box(v_allowFlattening_7_);
v___x_9_ = lean_apply_1(v_k_6_, v___x_8_);
return v___x_9_;
}
else
{
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg___boxed(lean_object* v_t_10_, lean_object* v_k_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_10_, v_k_11_);
lean_dec(v_t_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim(lean_object* v_motive_13_, lean_object* v_ctorIdx_14_, lean_object* v_t_15_, lean_object* v_h_16_, lean_object* v_k_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_15_, v_k_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___boxed(lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim(v_motive_19_, v_ctorIdx_20_, v_t_21_, v_h_22_, v_k_23_);
lean_dec(v_t_21_);
lean_dec(v_ctorIdx_20_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___redArg(lean_object* v_t_25_, lean_object* v_join_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_25_, v_join_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___redArg___boxed(lean_object* v_t_28_, lean_object* v_join_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___redArg(v_t_28_, v_join_29_);
lean_dec(v_t_28_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim(lean_object* v_motive_31_, lean_object* v_t_32_, lean_object* v_h_33_, lean_object* v_join_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_32_, v_join_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim___boxed(lean_object* v_motive_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_join_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_join_elim(v_motive_36_, v_t_37_, v_h_38_, v_join_39_);
lean_dec(v_t_37_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___redArg(lean_object* v_t_41_, lean_object* v_joinUsingSpace_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_41_, v_joinUsingSpace_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___redArg___boxed(lean_object* v_t_44_, lean_object* v_joinUsingSpace_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___redArg(v_t_44_, v_joinUsingSpace_45_);
lean_dec(v_t_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim(lean_object* v_motive_47_, lean_object* v_t_48_, lean_object* v_h_49_, lean_object* v_joinUsingSpace_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_48_, v_joinUsingSpace_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim___boxed(lean_object* v_motive_52_, lean_object* v_t_53_, lean_object* v_h_54_, lean_object* v_joinUsingSpace_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSpace_elim(v_motive_52_, v_t_53_, v_h_54_, v_joinUsingSpace_55_);
lean_dec(v_t_53_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___redArg(lean_object* v_t_57_, lean_object* v_joinUsingSoftSpace_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_57_, v_joinUsingSoftSpace_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___redArg___boxed(lean_object* v_t_60_, lean_object* v_joinUsingSoftSpace_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___redArg(v_t_60_, v_joinUsingSoftSpace_61_);
lean_dec(v_t_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim(lean_object* v_motive_63_, lean_object* v_t_64_, lean_object* v_h_65_, lean_object* v_joinUsingSoftSpace_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_64_, v_joinUsingSoftSpace_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim___boxed(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_joinUsingSoftSpace_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingSoftSpace_elim(v_motive_68_, v_t_69_, v_h_70_, v_joinUsingSoftSpace_71_);
lean_dec(v_t_69_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___redArg(lean_object* v_t_73_, lean_object* v_joinUsingNl_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_73_, v_joinUsingNl_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___redArg___boxed(lean_object* v_t_76_, lean_object* v_joinUsingNl_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___redArg(v_t_76_, v_joinUsingNl_77_);
lean_dec(v_t_76_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim(lean_object* v_motive_79_, lean_object* v_t_80_, lean_object* v_h_81_, lean_object* v_joinUsingNl_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_80_, v_joinUsingNl_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim___boxed(lean_object* v_motive_84_, lean_object* v_t_85_, lean_object* v_h_86_, lean_object* v_joinUsingNl_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingNl_elim(v_motive_84_, v_t_85_, v_h_86_, v_joinUsingNl_87_);
lean_dec(v_t_85_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___redArg(lean_object* v_t_89_, lean_object* v_joinUsingBreak_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_89_, v_joinUsingBreak_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___redArg___boxed(lean_object* v_t_92_, lean_object* v_joinUsingBreak_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___redArg(v_t_92_, v_joinUsingBreak_93_);
lean_dec(v_t_92_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim(lean_object* v_motive_95_, lean_object* v_t_96_, lean_object* v_h_97_, lean_object* v_joinUsingBreak_98_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_96_, v_joinUsingBreak_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim___boxed(lean_object* v_motive_100_, lean_object* v_t_101_, lean_object* v_h_102_, lean_object* v_joinUsingBreak_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_joinUsingBreak_elim(v_motive_100_, v_t_101_, v_h_102_, v_joinUsingBreak_103_);
lean_dec(v_t_101_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___redArg(lean_object* v_t_105_, lean_object* v_fill_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_105_, v_fill_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___redArg___boxed(lean_object* v_t_108_, lean_object* v_fill_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___redArg(v_t_108_, v_fill_109_);
lean_dec(v_t_108_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim(lean_object* v_motive_111_, lean_object* v_t_112_, lean_object* v_h_113_, lean_object* v_fill_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_ctorElim___redArg(v_t_112_, v_fill_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim___boxed(lean_object* v_motive_116_, lean_object* v_t_117_, lean_object* v_h_118_, lean_object* v_fill_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_Fmt_Layouts_Types_ArrayFormat_fill_elim(v_motive_116_, v_t_117_, v_h_118_, v_fill_119_);
lean_dec(v_t_117_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___lam__0(lean_object* v___y_121_){
_start:
{
lean_inc_ref(v___y_121_);
return v___y_121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___lam__0___boxed(lean_object* v___y_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___lam__0(v___y_122_);
lean_dec_ref(v___y_122_);
return v_res_123_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1(void){
_start:
{
lean_object* v___f_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___f_125_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_126_ = l_Lean_Fmt_TaggedDoc_space;
v___x_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v___f_125_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1(size_t v_sz_128_, size_t v_i_129_, lean_object* v_bs_130_){
_start:
{
uint8_t v___x_131_; 
v___x_131_ = lean_usize_dec_lt(v_i_129_, v_sz_128_);
if (v___x_131_ == 0)
{
return v_bs_130_;
}
else
{
lean_object* v_v_132_; lean_object* v___x_133_; lean_object* v_bs_x27_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; size_t v___x_138_; size_t v___x_139_; lean_object* v___x_140_; 
v_v_132_ = lean_array_uget(v_bs_130_, v_i_129_);
v___x_133_ = lean_unsigned_to_nat(0u);
v_bs_x27_134_ = lean_array_uset(v_bs_130_, v_i_129_, v___x_133_);
v___x_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_135_, 0, v_v_132_);
v___x_136_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1);
v___x_137_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_135_, v___x_136_);
v___x_138_ = ((size_t)1ULL);
v___x_139_ = lean_usize_add(v_i_129_, v___x_138_);
v___x_140_ = lean_array_uset(v_bs_x27_134_, v_i_129_, v___x_137_);
v_i_129_ = v___x_139_;
v_bs_130_ = v___x_140_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___boxed(lean_object* v_sz_142_, lean_object* v_i_143_, lean_object* v_bs_144_){
_start:
{
size_t v_sz_boxed_145_; size_t v_i_boxed_146_; lean_object* v_res_147_; 
v_sz_boxed_145_ = lean_unbox_usize(v_sz_142_);
lean_dec(v_sz_142_);
v_i_boxed_146_ = lean_unbox_usize(v_i_143_);
lean_dec(v_i_143_);
v_res_147_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1(v_sz_boxed_145_, v_i_boxed_146_, v_bs_144_);
return v_res_147_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___closed__0(void){
_start:
{
lean_object* v___f_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___f_148_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_149_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v___f_148_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0(size_t v_sz_151_, size_t v_i_152_, lean_object* v_bs_153_){
_start:
{
uint8_t v___x_154_; 
v___x_154_ = lean_usize_dec_lt(v_i_152_, v_sz_151_);
if (v___x_154_ == 0)
{
return v_bs_153_;
}
else
{
lean_object* v_v_155_; lean_object* v___x_156_; lean_object* v_bs_x27_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; size_t v___x_161_; size_t v___x_162_; lean_object* v___x_163_; 
v_v_155_ = lean_array_uget(v_bs_153_, v_i_152_);
v___x_156_ = lean_unsigned_to_nat(0u);
v_bs_x27_157_ = lean_array_uset(v_bs_153_, v_i_152_, v___x_156_);
v___x_158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_158_, 0, v_v_155_);
v___x_159_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___closed__0);
v___x_160_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_158_, v___x_159_);
v___x_161_ = ((size_t)1ULL);
v___x_162_ = lean_usize_add(v_i_152_, v___x_161_);
v___x_163_ = lean_array_uset(v_bs_x27_157_, v_i_152_, v___x_160_);
v_i_152_ = v___x_162_;
v_bs_153_ = v___x_163_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0___boxed(lean_object* v_sz_165_, lean_object* v_i_166_, lean_object* v_bs_167_){
_start:
{
size_t v_sz_boxed_168_; size_t v_i_boxed_169_; lean_object* v_res_170_; 
v_sz_boxed_168_ = lean_unbox_usize(v_sz_165_);
lean_dec(v_sz_165_);
v_i_boxed_169_ = lean_unbox_usize(v_i_166_);
lean_dec(v_i_166_);
v_res_170_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0(v_sz_boxed_168_, v_i_boxed_169_, v_bs_167_);
return v_res_170_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___closed__0(void){
_start:
{
lean_object* v___f_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___f_171_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_172_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v___f_171_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3(size_t v_sz_174_, size_t v_i_175_, lean_object* v_bs_176_){
_start:
{
uint8_t v___x_177_; 
v___x_177_ = lean_usize_dec_lt(v_i_175_, v_sz_174_);
if (v___x_177_ == 0)
{
return v_bs_176_;
}
else
{
lean_object* v_v_178_; lean_object* v___x_179_; lean_object* v_bs_x27_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; size_t v___x_184_; size_t v___x_185_; lean_object* v___x_186_; 
v_v_178_ = lean_array_uget(v_bs_176_, v_i_175_);
v___x_179_ = lean_unsigned_to_nat(0u);
v_bs_x27_180_ = lean_array_uset(v_bs_176_, v_i_175_, v___x_179_);
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v_v_178_);
v___x_182_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___closed__0);
v___x_183_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_181_, v___x_182_);
v___x_184_ = ((size_t)1ULL);
v___x_185_ = lean_usize_add(v_i_175_, v___x_184_);
v___x_186_ = lean_array_uset(v_bs_x27_180_, v_i_175_, v___x_183_);
v_i_175_ = v___x_185_;
v_bs_176_ = v___x_186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3___boxed(lean_object* v_sz_188_, lean_object* v_i_189_, lean_object* v_bs_190_){
_start:
{
size_t v_sz_boxed_191_; size_t v_i_boxed_192_; lean_object* v_res_193_; 
v_sz_boxed_191_ = lean_unbox_usize(v_sz_188_);
lean_dec(v_sz_188_);
v_i_boxed_192_ = lean_unbox_usize(v_i_189_);
lean_dec(v_i_189_);
v_res_193_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3(v_sz_boxed_191_, v_i_boxed_192_, v_bs_190_);
return v_res_193_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___closed__0(void){
_start:
{
lean_object* v___f_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___f_194_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_195_ = l_Lean_Fmt_TaggedDoc_break;
v___x_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
lean_ctor_set(v___x_196_, 1, v___f_194_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5(size_t v_sz_197_, size_t v_i_198_, lean_object* v_bs_199_){
_start:
{
uint8_t v___x_200_; 
v___x_200_ = lean_usize_dec_lt(v_i_198_, v_sz_197_);
if (v___x_200_ == 0)
{
return v_bs_199_;
}
else
{
lean_object* v_v_201_; lean_object* v___x_202_; lean_object* v_bs_x27_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; size_t v___x_207_; size_t v___x_208_; lean_object* v___x_209_; 
v_v_201_ = lean_array_uget(v_bs_199_, v_i_198_);
v___x_202_ = lean_unsigned_to_nat(0u);
v_bs_x27_203_ = lean_array_uset(v_bs_199_, v_i_198_, v___x_202_);
v___x_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_204_, 0, v_v_201_);
v___x_205_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___closed__0);
v___x_206_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_204_, v___x_205_);
v___x_207_ = ((size_t)1ULL);
v___x_208_ = lean_usize_add(v_i_198_, v___x_207_);
v___x_209_ = lean_array_uset(v_bs_x27_203_, v_i_198_, v___x_206_);
v_i_198_ = v___x_208_;
v_bs_199_ = v___x_209_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5___boxed(lean_object* v_sz_211_, lean_object* v_i_212_, lean_object* v_bs_213_){
_start:
{
size_t v_sz_boxed_214_; size_t v_i_boxed_215_; lean_object* v_res_216_; 
v_sz_boxed_214_ = lean_unbox_usize(v_sz_211_);
lean_dec(v_sz_211_);
v_i_boxed_215_ = lean_unbox_usize(v_i_212_);
lean_dec(v_i_212_);
v_res_216_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5(v_sz_boxed_214_, v_i_boxed_215_, v_bs_213_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(lean_object* v_as_217_, size_t v_i_218_, size_t v_stop_219_, lean_object* v_b_220_){
_start:
{
lean_object* v___y_222_; uint8_t v___x_226_; 
v___x_226_ = lean_usize_dec_eq(v_i_218_, v_stop_219_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_227_ = lean_array_uget_borrowed(v_as_217_, v_i_218_);
v___x_228_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; 
lean_inc(v___x_227_);
v___x_229_ = lean_array_push(v_b_220_, v___x_227_);
v___y_222_ = v___x_229_;
goto v___jp_221_;
}
else
{
v___y_222_ = v_b_220_;
goto v___jp_221_;
}
}
else
{
return v_b_220_;
}
v___jp_221_:
{
size_t v___x_223_; size_t v___x_224_; 
v___x_223_ = ((size_t)1ULL);
v___x_224_ = lean_usize_add(v_i_218_, v___x_223_);
v_i_218_ = v___x_224_;
v_b_220_ = v___y_222_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6___boxed(lean_object* v_as_230_, lean_object* v_i_231_, lean_object* v_stop_232_, lean_object* v_b_233_){
_start:
{
size_t v_i_boxed_234_; size_t v_stop_boxed_235_; lean_object* v_res_236_; 
v_i_boxed_234_ = lean_unbox_usize(v_i_231_);
lean_dec(v_i_231_);
v_stop_boxed_235_ = lean_unbox_usize(v_stop_232_);
lean_dec(v_stop_232_);
v_res_236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_as_230_, v_i_boxed_234_, v_stop_boxed_235_, v_b_233_);
lean_dec_ref(v_as_230_);
return v_res_236_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___closed__0(void){
_start:
{
lean_object* v___f_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___f_237_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_238_ = l_Lean_Fmt_TaggedDoc_softSpace;
v___x_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___f_237_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2(size_t v_sz_240_, size_t v_i_241_, lean_object* v_bs_242_){
_start:
{
uint8_t v___x_243_; 
v___x_243_ = lean_usize_dec_lt(v_i_241_, v_sz_240_);
if (v___x_243_ == 0)
{
return v_bs_242_;
}
else
{
lean_object* v_v_244_; lean_object* v___x_245_; lean_object* v_bs_x27_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; size_t v___x_250_; size_t v___x_251_; lean_object* v___x_252_; 
v_v_244_ = lean_array_uget(v_bs_242_, v_i_241_);
v___x_245_ = lean_unsigned_to_nat(0u);
v_bs_x27_246_ = lean_array_uset(v_bs_242_, v_i_241_, v___x_245_);
v___x_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_247_, 0, v_v_244_);
v___x_248_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___closed__0);
v___x_249_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_247_, v___x_248_);
v___x_250_ = ((size_t)1ULL);
v___x_251_ = lean_usize_add(v_i_241_, v___x_250_);
v___x_252_ = lean_array_uset(v_bs_x27_246_, v_i_241_, v___x_249_);
v_i_241_ = v___x_251_;
v_bs_242_ = v___x_252_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2___boxed(lean_object* v_sz_254_, lean_object* v_i_255_, lean_object* v_bs_256_){
_start:
{
size_t v_sz_boxed_257_; size_t v_i_boxed_258_; lean_object* v_res_259_; 
v_sz_boxed_257_ = lean_unbox_usize(v_sz_254_);
lean_dec(v_sz_254_);
v_i_boxed_258_ = lean_unbox_usize(v_i_255_);
lean_dec(v_i_255_);
v_res_259_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2(v_sz_boxed_257_, v_i_boxed_258_, v_bs_256_);
return v_res_259_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0(void){
_start:
{
lean_object* v___f_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___f_260_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_261_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v___f_260_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4(size_t v_sz_263_, size_t v_i_264_, lean_object* v_bs_265_){
_start:
{
uint8_t v___x_266_; 
v___x_266_ = lean_usize_dec_lt(v_i_264_, v_sz_263_);
if (v___x_266_ == 0)
{
return v_bs_265_;
}
else
{
lean_object* v_v_267_; lean_object* v___x_268_; lean_object* v_bs_x27_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; size_t v___x_273_; size_t v___x_274_; lean_object* v___x_275_; 
v_v_267_ = lean_array_uget(v_bs_265_, v_i_264_);
v___x_268_ = lean_unsigned_to_nat(0u);
v_bs_x27_269_ = lean_array_uset(v_bs_265_, v_i_264_, v___x_268_);
v___x_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_270_, 0, v_v_267_);
v___x_271_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0);
v___x_272_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_270_, v___x_271_);
v___x_273_ = ((size_t)1ULL);
v___x_274_ = lean_usize_add(v_i_264_, v___x_273_);
v___x_275_ = lean_array_uset(v_bs_x27_269_, v_i_264_, v___x_272_);
v_i_264_ = v___x_274_;
v_bs_265_ = v___x_275_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___boxed(lean_object* v_sz_277_, lean_object* v_i_278_, lean_object* v_bs_279_){
_start:
{
size_t v_sz_boxed_280_; size_t v_i_boxed_281_; lean_object* v_res_282_; 
v_sz_boxed_280_ = lean_unbox_usize(v_sz_277_);
lean_dec(v_sz_277_);
v_i_boxed_281_ = lean_unbox_usize(v_i_278_);
lean_dec(v_i_278_);
v_res_282_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4(v_sz_boxed_280_, v_i_boxed_281_, v_bs_279_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_array(lean_object* v_array_285_, lean_object* v_format_286_){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___y_290_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_287_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_288_ = lean_unsigned_to_nat(0u);
v___x_325_ = lean_array_get_size(v_array_285_);
v___x_326_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_327_ = lean_nat_dec_lt(v___x_288_, v___x_325_);
if (v___x_327_ == 0)
{
v___y_290_ = v___x_326_;
goto v___jp_289_;
}
else
{
size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; 
v___x_328_ = ((size_t)0ULL);
v___x_329_ = lean_usize_of_nat(v___x_325_);
v___x_330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_array_285_, v___x_328_, v___x_329_, v___x_326_);
v___y_290_ = v___x_330_;
goto v___jp_289_;
}
v___jp_289_:
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_array_get_size(v___y_290_);
v___x_292_ = lean_nat_dec_eq(v___x_291_, v___x_288_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_293_ = lean_unsigned_to_nat(1u);
v___x_294_ = lean_nat_dec_eq(v___x_291_, v___x_293_);
if (v___x_294_ == 0)
{
if (!lean_is_scalar(v_format_286_))
{
uint8_t v_allowFlattening_307_; 
v_allowFlattening_307_ = lean_ctor_get_uint8(v_format_286_, 0);
if (v_allowFlattening_307_ == 0)
{
size_t v_sz_308_; size_t v___x_309_; lean_object* v_terms_310_; lean_object* v___x_311_; 
v_sz_308_ = lean_array_size(v___y_290_);
v___x_309_ = ((size_t)0ULL);
v_terms_310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__3(v_sz_308_, v___x_309_, v___y_290_);
v___x_311_ = l_Lean_Fmt_TaggedDoc_combine(v_terms_310_);
lean_dec_ref(v_terms_310_);
return v___x_311_;
}
else
{
size_t v_sz_312_; size_t v___x_313_; lean_object* v_terms_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_sz_312_ = lean_array_size(v___y_290_);
v___x_313_ = ((size_t)0ULL);
v_terms_314_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4(v_sz_312_, v___x_313_, v___y_290_);
v___x_315_ = l_Lean_Fmt_TaggedDoc_combine(v_terms_314_);
lean_dec_ref(v_terms_314_);
v___x_316_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_315_);
return v___x_316_;
}
}
else
switch(lean_unbox(v_format_286_))
{
case 0:
{
size_t v_sz_295_; size_t v___x_296_; lean_object* v_terms_297_; lean_object* v___x_298_; 
v_sz_295_ = lean_array_size(v___y_290_);
v___x_296_ = ((size_t)0ULL);
v_terms_297_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__0(v_sz_295_, v___x_296_, v___y_290_);
v___x_298_ = l_Lean_Fmt_TaggedDoc_combine(v_terms_297_);
lean_dec_ref(v_terms_297_);
return v___x_298_;
}
case 1:
{
size_t v_sz_299_; size_t v___x_300_; lean_object* v_terms_301_; lean_object* v___x_302_; 
v_sz_299_ = lean_array_size(v___y_290_);
v___x_300_ = ((size_t)0ULL);
v_terms_301_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1(v_sz_299_, v___x_300_, v___y_290_);
v___x_302_ = l_Lean_Fmt_TaggedDoc_combine(v_terms_301_);
lean_dec_ref(v_terms_301_);
return v___x_302_;
}
case 2:
{
size_t v_sz_303_; size_t v___x_304_; lean_object* v_terms_305_; lean_object* v___x_306_; 
v_sz_303_ = lean_array_size(v___y_290_);
v___x_304_ = ((size_t)0ULL);
v_terms_305_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__2(v_sz_303_, v___x_304_, v___y_290_);
v___x_306_ = l_Lean_Fmt_TaggedDoc_combine(v_terms_305_);
lean_dec_ref(v_terms_305_);
return v___x_306_;
}
case 4:
{
size_t v_sz_317_; size_t v___x_318_; lean_object* v_terms_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v_sz_317_ = lean_array_size(v___y_290_);
v___x_318_ = ((size_t)0ULL);
v_terms_319_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__5(v_sz_317_, v___x_318_, v___y_290_);
v___x_320_ = l_Lean_Fmt_TaggedDoc_combine(v_terms_319_);
lean_dec_ref(v_terms_319_);
v___x_321_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_320_);
return v___x_321_;
}
case 5:
{
lean_object* v___x_322_; 
v___x_322_ = l_Lean_Fmt_TaggedDoc_fillUsingSpace(v___y_290_);
return v___x_322_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_array_get(v___x_287_, v___y_290_, v___x_288_);
lean_dec_ref(v___y_290_);
return v___x_323_;
}
}
else
{
lean_object* v___x_324_; 
lean_dec_ref(v___y_290_);
v___x_324_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_324_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_array___boxed(lean_object* v_array_331_, lean_object* v_format_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_Lean_Fmt_Layouts_array(v_array_331_, v_format_332_);
lean_dec(v_format_332_);
lean_dec_ref(v_array_331_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_lines(lean_object* v_lines_336_){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = ((lean_object*)(l_Lean_Fmt_Layouts_lines___closed__0));
v___x_338_ = l_Lean_Fmt_Layouts_array(v_lines_336_, v___x_337_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_lines___boxed(lean_object* v_lines_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l_Lean_Fmt_Layouts_lines(v_lines_339_);
lean_dec_ref(v_lines_339_);
return v_res_340_;
}
}
static uint8_t _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_342_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0(size_t v_sz_343_, size_t v_i_344_, lean_object* v_bs_345_){
_start:
{
uint8_t v___x_346_; 
v___x_346_ = lean_usize_dec_lt(v_i_344_, v_sz_343_);
if (v___x_346_ == 0)
{
return v_bs_345_;
}
else
{
lean_object* v___f_347_; lean_object* v_v_348_; lean_object* v___x_349_; lean_object* v_bs_x27_350_; lean_object* v___x_351_; lean_object* v___y_353_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___f_347_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v_v_348_ = lean_array_uget(v_bs_345_, v_i_344_);
v___x_349_ = lean_unsigned_to_nat(0u);
v_bs_x27_350_ = lean_array_uset(v_bs_345_, v_i_344_, v___x_349_);
v___x_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_351_, 0, v_v_348_);
v___x_360_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_361_ = lean_uint8_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___closed__0);
if (v___x_361_ == 0)
{
lean_object* v_doc_362_; uint8_t v___x_363_; 
v_doc_362_ = lean_ctor_get(v___x_360_, 0);
v___x_363_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; lean_object* v___x_365_; 
lean_inc_n(v_doc_362_, 2);
v___x_364_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_362_, v_doc_362_);
v___x_365_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_364_);
v___y_353_ = v___x_365_;
goto v___jp_352_;
}
else
{
lean_object* v___x_366_; 
lean_inc(v_doc_362_);
v___x_366_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_362_);
v___y_353_ = v___x_366_;
goto v___jp_352_;
}
}
else
{
v___y_353_ = v___x_360_;
goto v___jp_352_;
}
v___jp_352_:
{
lean_object* v___x_354_; lean_object* v___x_355_; size_t v___x_356_; size_t v___x_357_; lean_object* v___x_358_; 
v___x_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_354_, 0, v___y_353_);
lean_ctor_set(v___x_354_, 1, v___f_347_);
v___x_355_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_351_, v___x_354_);
v___x_356_ = ((size_t)1ULL);
v___x_357_ = lean_usize_add(v_i_344_, v___x_356_);
v___x_358_ = lean_array_uset(v_bs_x27_350_, v_i_344_, v___x_355_);
v_i_344_ = v___x_357_;
v_bs_345_ = v___x_358_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0___boxed(lean_object* v_sz_367_, lean_object* v_i_368_, lean_object* v_bs_369_){
_start:
{
size_t v_sz_boxed_370_; size_t v_i_boxed_371_; lean_object* v_res_372_; 
v_sz_boxed_370_ = lean_unbox_usize(v_sz_367_);
lean_dec(v_sz_367_);
v_i_boxed_371_ = lean_unbox_usize(v_i_368_);
lean_dec(v_i_368_);
v_res_372_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0(v_sz_boxed_370_, v_i_boxed_371_, v_bs_369_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_spacedLines(lean_object* v_lines_373_){
_start:
{
size_t v_sz_374_; size_t v___x_375_; lean_object* v_lines_376_; lean_object* v___x_377_; 
v_sz_374_ = lean_array_size(v_lines_373_);
v___x_375_ = ((size_t)0ULL);
v_lines_376_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_spacedLines_spec__0(v_sz_374_, v___x_375_, v_lines_373_);
v___x_377_ = l_Lean_Fmt_TaggedDoc_combine(v_lines_376_);
lean_dec_ref(v_lines_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomic(lean_object* v_terms_378_){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_box(0);
v___x_380_ = l_Lean_Fmt_Layouts_array(v_terms_378_, v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomic___boxed(lean_object* v_terms_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_Fmt_Layouts_atomic(v_terms_381_);
lean_dec_ref(v_terms_381_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomicInfixOperator(lean_object* v_terms_383_){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___y_387_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_384_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_394_ = lean_array_get_size(v_terms_383_);
v___x_395_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_396_ = lean_nat_dec_lt(v___x_385_, v___x_394_);
if (v___x_396_ == 0)
{
v___y_387_ = v___x_395_;
goto v___jp_386_;
}
else
{
size_t v___x_397_; size_t v___x_398_; lean_object* v___x_399_; 
v___x_397_ = ((size_t)0ULL);
v___x_398_ = lean_usize_of_nat(v___x_394_);
v___x_399_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_terms_383_, v___x_397_, v___x_398_, v___x_395_);
v___y_387_ = v___x_399_;
goto v___jp_386_;
}
v___jp_386_:
{
lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_388_ = lean_array_get_size(v___y_387_);
v___x_389_ = lean_unsigned_to_nat(1u);
v___x_390_ = lean_nat_dec_eq(v___x_388_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = l_Lean_Fmt_Layouts_atomic(v___y_387_);
lean_dec_ref(v___y_387_);
v___x_392_ = l_Lean_Fmt_TaggedDoc_nested(v___x_391_);
return v___x_392_;
}
else
{
lean_object* v___x_393_; 
v___x_393_ = lean_array_get(v___x_384_, v___y_387_, v___x_385_);
lean_dec_ref(v___y_387_);
return v___x_393_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_atomicInfixOperator___boxed(lean_object* v_terms_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lean_Fmt_Layouts_atomicInfixOperator(v_terms_400_);
lean_dec_ref(v_terms_400_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object* v_terms_402_){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = lean_box(1);
v___x_404_ = l_Lean_Fmt_Layouts_array(v_terms_402_, v___x_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_spacedAtomic___boxed(lean_object* v_terms_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lean_Fmt_Layouts_spacedAtomic(v_terms_405_);
lean_dec_ref(v_terms_405_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object* v_terms_407_){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_box(2);
v___x_409_ = l_Lean_Fmt_Layouts_array(v_terms_407_, v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic___boxed(lean_object* v_terms_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v_terms_410_);
lean_dec_ref(v_terms_410_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_fill(lean_object* v_terms_412_){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = lean_box(5);
v___x_414_ = l_Lean_Fmt_Layouts_array(v_terms_412_, v___x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_fill___boxed(lean_object* v_terms_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_Lean_Fmt_Layouts_fill(v_terms_415_);
lean_dec_ref(v_terms_415_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object* v_terms_417_, uint8_t v_spacing_418_){
_start:
{
if (v_spacing_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_box(4);
v___x_420_ = l_Lean_Fmt_Layouts_array(v_terms_417_, v___x_419_);
return v___x_420_;
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = lean_alloc_ctor(3, 0, 1);
lean_ctor_set_uint8(v___x_421_, 0, v_spacing_418_);
v___x_422_ = l_Lean_Fmt_Layouts_array(v_terms_417_, v___x_421_);
lean_dec_ref_known(v___x_421_, 0);
return v___x_422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical___boxed(lean_object* v_terms_423_, lean_object* v_spacing_424_){
_start:
{
uint8_t v_spacing_boxed_425_; lean_object* v_res_426_; 
v_spacing_boxed_425_ = lean_unbox(v_spacing_424_);
v_res_426_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_terms_423_, v_spacing_boxed_425_);
lean_dec_ref(v_terms_423_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorIdx___impl(uint8_t v_x_427_){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_box(v_x_427_);
v___x_429_ = lean_obj_tag_nat(v___x_428_);
lean_dec(v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorIdx___impl___boxed(lean_object* v_x_430_){
_start:
{
uint8_t v_x_4__boxed_431_; lean_object* v_res_432_; 
v_x_4__boxed_431_ = lean_unbox(v_x_430_);
v_res_432_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorIdx___impl(v_x_4__boxed_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___redArg(lean_object* v_k_433_){
_start:
{
lean_inc(v_k_433_);
return v_k_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___redArg___boxed(lean_object* v_k_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___redArg(v_k_434_);
lean_dec(v_k_434_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim(lean_object* v_motive_436_, lean_object* v_ctorIdx_437_, uint8_t v_t_438_, lean_object* v_h_439_, lean_object* v_k_440_){
_start:
{
lean_inc(v_k_440_);
return v_k_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim___boxed(lean_object* v_motive_441_, lean_object* v_ctorIdx_442_, lean_object* v_t_443_, lean_object* v_h_444_, lean_object* v_k_445_){
_start:
{
uint8_t v_t_boxed_446_; lean_object* v_res_447_; 
v_t_boxed_446_ = lean_unbox(v_t_443_);
v_res_447_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_ctorElim(v_motive_441_, v_ctorIdx_442_, v_t_boxed_446_, v_h_444_, v_k_445_);
lean_dec(v_k_445_);
lean_dec(v_ctorIdx_442_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___redArg(lean_object* v_includeTrailingSep_448_){
_start:
{
lean_inc(v_includeTrailingSep_448_);
return v_includeTrailingSep_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___redArg___boxed(lean_object* v_includeTrailingSep_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___redArg(v_includeTrailingSep_449_);
lean_dec(v_includeTrailingSep_449_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim(lean_object* v_motive_451_, uint8_t v_t_452_, lean_object* v_h_453_, lean_object* v_includeTrailingSep_454_){
_start:
{
lean_inc(v_includeTrailingSep_454_);
return v_includeTrailingSep_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim___boxed(lean_object* v_motive_455_, lean_object* v_t_456_, lean_object* v_h_457_, lean_object* v_includeTrailingSep_458_){
_start:
{
uint8_t v_t_boxed_459_; lean_object* v_res_460_; 
v_t_boxed_459_ = lean_unbox(v_t_456_);
v_res_460_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_includeTrailingSep_elim(v_motive_455_, v_t_boxed_459_, v_h_457_, v_includeTrailingSep_458_);
lean_dec(v_includeTrailingSep_458_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___redArg(lean_object* v_excludeTrailingSep_461_){
_start:
{
lean_inc(v_excludeTrailingSep_461_);
return v_excludeTrailingSep_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___redArg___boxed(lean_object* v_excludeTrailingSep_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___redArg(v_excludeTrailingSep_462_);
lean_dec(v_excludeTrailingSep_462_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim(lean_object* v_motive_464_, uint8_t v_t_465_, lean_object* v_h_466_, lean_object* v_excludeTrailingSep_467_){
_start:
{
lean_inc(v_excludeTrailingSep_467_);
return v_excludeTrailingSep_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim___boxed(lean_object* v_motive_468_, lean_object* v_t_469_, lean_object* v_h_470_, lean_object* v_excludeTrailingSep_471_){
_start:
{
uint8_t v_t_boxed_472_; lean_object* v_res_473_; 
v_t_boxed_472_ = lean_unbox(v_t_469_);
v_res_473_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_excludeTrailingSep_elim(v_motive_468_, v_t_boxed_472_, v_h_470_, v_excludeTrailingSep_471_);
lean_dec(v_excludeTrailingSep_471_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___redArg(lean_object* v_retainTrailingSep_474_){
_start:
{
lean_inc(v_retainTrailingSep_474_);
return v_retainTrailingSep_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___redArg___boxed(lean_object* v_retainTrailingSep_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___redArg(v_retainTrailingSep_475_);
lean_dec(v_retainTrailingSep_475_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim(lean_object* v_motive_477_, uint8_t v_t_478_, lean_object* v_h_479_, lean_object* v_retainTrailingSep_480_){
_start:
{
lean_inc(v_retainTrailingSep_480_);
return v_retainTrailingSep_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim___boxed(lean_object* v_motive_481_, lean_object* v_t_482_, lean_object* v_h_483_, lean_object* v_retainTrailingSep_484_){
_start:
{
uint8_t v_t_boxed_485_; lean_object* v_res_486_; 
v_t_boxed_485_ = lean_unbox(v_t_482_);
v_res_486_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_TrailingSep_retainTrailingSep_elim(v_motive_481_, v_t_boxed_485_, v_h_483_, v_retainTrailingSep_484_);
lean_dec(v_retainTrailingSep_484_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorIdx___impl(lean_object* v_x_487_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = lean_obj_tag_nat(v_x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorIdx___impl___boxed(lean_object* v_x_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorIdx___impl(v_x_489_);
lean_dec_ref(v_x_489_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(lean_object* v_t_491_, lean_object* v_k_492_){
_start:
{
switch(lean_ptr_tag(v_t_491_))
{
case 1:
{
uint8_t v_allowFlattening_493_; lean_object* v_afterElem_x3f_494_; uint8_t v_trailingSep_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v_allowFlattening_493_ = lean_ctor_get_uint8(v_t_491_, sizeof(void*)*1);
v_afterElem_x3f_494_ = lean_ctor_get(v_t_491_, 0);
lean_inc(v_afterElem_x3f_494_);
v_trailingSep_495_ = lean_ctor_get_uint8(v_t_491_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_t_491_, 1);
v___x_496_ = lean_box(v_allowFlattening_493_);
v___x_497_ = lean_box(v_trailingSep_495_);
v___x_498_ = lean_apply_3(v_k_492_, v___x_496_, v_afterElem_x3f_494_, v___x_497_);
return v___x_498_;
}
case 3:
{
lean_object* v_afterElem_x3f_499_; uint8_t v_trailingSep_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v_afterElem_x3f_499_ = lean_ctor_get(v_t_491_, 0);
lean_inc(v_afterElem_x3f_499_);
v_trailingSep_500_ = lean_ctor_get_uint8(v_t_491_, sizeof(void*)*1);
lean_dec_ref_known(v_t_491_, 1);
v___x_501_ = lean_box(v_trailingSep_500_);
v___x_502_ = lean_apply_2(v_k_492_, v_afterElem_x3f_499_, v___x_501_);
return v___x_502_;
}
default: 
{
lean_object* v_afterElem_x3f_503_; lean_object* v_afterSep_x3f_504_; uint8_t v_trailingSep_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v_afterElem_x3f_503_ = lean_ctor_get(v_t_491_, 0);
lean_inc(v_afterElem_x3f_503_);
v_afterSep_x3f_504_ = lean_ctor_get(v_t_491_, 1);
lean_inc(v_afterSep_x3f_504_);
v_trailingSep_505_ = lean_ctor_get_uint8(v_t_491_, sizeof(void*)*2);
lean_dec_ref(v_t_491_);
v___x_506_ = lean_box(v_trailingSep_505_);
v___x_507_ = lean_apply_3(v_k_492_, v_afterElem_x3f_503_, v_afterSep_x3f_504_, v___x_506_);
return v___x_507_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim(lean_object* v_motive_508_, lean_object* v_ctorIdx_509_, lean_object* v_t_510_, lean_object* v_h_511_, lean_object* v_k_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_510_, v_k_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___boxed(lean_object* v_motive_514_, lean_object* v_ctorIdx_515_, lean_object* v_t_516_, lean_object* v_h_517_, lean_object* v_k_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim(v_motive_514_, v_ctorIdx_515_, v_t_516_, v_h_517_, v_k_518_);
lean_dec(v_ctorIdx_515_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingSep_elim___redArg(lean_object* v_t_520_, lean_object* v_joinUsingSep_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_520_, v_joinUsingSep_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingSep_elim(lean_object* v_motive_523_, lean_object* v_t_524_, lean_object* v_h_525_, lean_object* v_joinUsingSep_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_524_, v_joinUsingSep_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingNl_elim___redArg(lean_object* v_t_528_, lean_object* v_joinUsingNl_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_528_, v_joinUsingNl_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_joinUsingNl_elim(lean_object* v_motive_531_, lean_object* v_t_532_, lean_object* v_h_533_, lean_object* v_joinUsingNl_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_532_, v_joinUsingNl_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSep_elim___redArg(lean_object* v_t_536_, lean_object* v_fillUsingSep_537_){
_start:
{
lean_object* v___x_538_; 
v___x_538_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_536_, v_fillUsingSep_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSep_elim(lean_object* v_motive_539_, lean_object* v_t_540_, lean_object* v_h_541_, lean_object* v_fillUsingSep_542_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_540_, v_fillUsingSep_542_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSpacedSep_elim___redArg(lean_object* v_t_544_, lean_object* v_fillUsingSpacedSep_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_544_, v_fillUsingSpacedSep_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_fillUsingSpacedSep_elim(lean_object* v_motive_547_, lean_object* v_t_548_, lean_object* v_h_549_, lean_object* v_fillUsingSpacedSep_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_ctorElim___redArg(v_t_548_, v_fillUsingSpacedSep_550_);
return v___x_551_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_SepArrayFormat_trailingSep(lean_object* v_x_552_){
_start:
{
switch(lean_ptr_tag(v_x_552_))
{
case 1:
{
uint8_t v_trailingSep_553_; 
v_trailingSep_553_ = lean_ctor_get_uint8(v_x_552_, sizeof(void*)*1 + 1);
return v_trailingSep_553_;
}
case 3:
{
uint8_t v_trailingSep_554_; 
v_trailingSep_554_ = lean_ctor_get_uint8(v_x_552_, sizeof(void*)*1);
return v_trailingSep_554_;
}
default: 
{
uint8_t v_trailingSep_555_; 
v_trailingSep_555_ = lean_ctor_get_uint8(v_x_552_, sizeof(void*)*2);
return v_trailingSep_555_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SepArrayFormat_trailingSep___boxed(lean_object* v_x_556_){
_start:
{
uint8_t v_res_557_; lean_object* v_r_558_; 
v_res_557_ = l_Lean_Fmt_Layouts_Types_SepArrayFormat_trailingSep(v_x_556_);
lean_dec_ref(v_x_556_);
v_r_558_ = lean_box(v_res_557_);
return v_r_558_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg(lean_object* v_sepArray_559_, lean_object* v_sep_560_, uint8_t v_trailingSep_561_, lean_object* v___x_562_, lean_object* v_a_563_, lean_object* v_b_564_){
_start:
{
lean_object* v_inner_565_; lean_object* v_next_566_; 
v_inner_565_ = lean_ctor_get(v_a_563_, 2);
lean_inc(v_inner_565_);
v_next_566_ = lean_ctor_get(v_inner_565_, 0);
lean_inc(v_next_566_);
if (!lean_is_scalar(v_next_566_))
{
lean_object* v_nextIdx_567_; lean_object* v_n_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_617_; 
v_nextIdx_567_ = lean_ctor_get(v_a_563_, 0);
v_n_568_ = lean_ctor_get(v_a_563_, 1);
v_isSharedCheck_617_ = !lean_is_exclusive(v_a_563_);
if (v_isSharedCheck_617_ == 0)
{
lean_object* v_unused_618_; 
v_unused_618_ = lean_ctor_get(v_a_563_, 2);
lean_dec(v_unused_618_);
v___x_570_ = v_a_563_;
v_isShared_571_ = v_isSharedCheck_617_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_n_568_);
lean_inc(v_nextIdx_567_);
lean_dec(v_a_563_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_617_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v_upperBound_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_615_; 
v_upperBound_572_ = lean_ctor_get(v_inner_565_, 1);
v_isSharedCheck_615_ = !lean_is_exclusive(v_inner_565_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; 
v_unused_616_ = lean_ctor_get(v_inner_565_, 0);
lean_dec(v_unused_616_);
v___x_574_ = v_inner_565_;
v_isShared_575_ = v_isSharedCheck_615_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_upperBound_572_);
lean_dec(v_inner_565_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_615_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v_val_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_614_; 
v_val_576_ = lean_ctor_get(v_next_566_, 0);
v_isSharedCheck_614_ = !lean_is_exclusive(v_next_566_);
if (v_isSharedCheck_614_ == 0)
{
v___x_578_ = v_next_566_;
v_isShared_579_ = v_isSharedCheck_614_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_val_576_);
lean_dec(v_next_566_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_614_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = lean_nat_add(v_val_576_, v_nextIdx_567_);
lean_dec(v_nextIdx_567_);
lean_dec(v_val_576_);
v___x_581_ = lean_nat_dec_lt(v___x_580_, v_upperBound_572_);
if (v___x_581_ == 0)
{
lean_dec(v___x_580_);
lean_del_object(v___x_578_);
lean_del_object(v___x_574_);
lean_dec(v_upperBound_572_);
lean_del_object(v___x_570_);
lean_dec(v_n_568_);
lean_dec_ref(v_sep_560_);
return v_b_564_;
}
else
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_586_; 
v___x_582_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_583_ = lean_unsigned_to_nat(1u);
v___x_584_ = lean_nat_add(v___x_580_, v___x_583_);
lean_inc(v___x_584_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 0, v___x_584_);
v___x_586_ = v___x_578_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_584_);
v___x_586_ = v_reuseFailAlloc_613_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_588_; 
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 0, v___x_586_);
v___x_588_ = v___x_574_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_586_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_upperBound_572_);
v___x_588_ = v_reuseFailAlloc_612_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
lean_object* v___x_590_; 
lean_inc(v_n_568_);
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 2, v___x_588_);
lean_ctor_set(v___x_570_, 0, v_n_568_);
v___x_590_ = v___x_570_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_n_568_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_n_568_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v___x_588_);
v___x_590_ = v_reuseFailAlloc_611_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = lean_array_get_borrowed(v___x_582_, v_sepArray_559_, v___x_580_);
v___x_592_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; lean_object* v___y_595_; lean_object* v___y_599_; 
lean_inc(v___x_591_);
v___x_593_ = lean_array_push(v_b_564_, v___x_591_);
if (v_trailingSep_561_ == 2)
{
lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_608_ = lean_nat_sub(v___x_562_, v___x_583_);
v___x_609_ = lean_nat_dec_eq(v___x_580_, v___x_608_);
lean_dec(v___x_608_);
lean_dec(v___x_580_);
if (v___x_609_ == 0)
{
goto v___jp_603_;
}
else
{
lean_dec_ref(v___x_590_);
lean_dec(v___x_584_);
lean_dec_ref(v_sep_560_);
return v___x_593_;
}
}
else
{
lean_dec(v___x_580_);
goto v___jp_603_;
}
v___jp_594_:
{
lean_object* v___x_596_; 
v___x_596_ = lean_array_push(v___x_593_, v___y_595_);
v_a_563_ = v___x_590_;
v_b_564_ = v___x_596_;
goto _start;
}
v___jp_598_:
{
uint8_t v___x_600_; 
v___x_600_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_599_);
if (v___x_600_ == 0)
{
v___y_595_ = v___y_599_;
goto v___jp_594_;
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; 
lean_dec_ref(v___y_599_);
lean_inc_ref(v_sep_560_);
v___x_601_ = l_Lean_Fmt_Doc_text___override___redArg(v_sep_560_);
v___x_602_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_601_);
v___y_595_ = v___x_602_;
goto v___jp_594_;
}
}
v___jp_603_:
{
lean_object* v___x_604_; uint8_t v___x_605_; 
v___x_604_ = lean_array_get_size(v_sepArray_559_);
v___x_605_ = lean_nat_dec_lt(v___x_584_, v___x_604_);
if (v___x_605_ == 0)
{
lean_object* v___x_606_; 
lean_dec(v___x_584_);
v___x_606_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_599_ = v___x_606_;
goto v___jp_598_;
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_array_fget_borrowed(v_sepArray_559_, v___x_584_);
lean_dec(v___x_584_);
lean_inc(v___x_607_);
v___y_599_ = v___x_607_;
goto v___jp_598_;
}
}
}
else
{
lean_dec(v___x_584_);
lean_dec(v___x_580_);
v_a_563_ = v___x_590_;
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
else
{
lean_dec(v_inner_565_);
lean_dec_ref(v_a_563_);
lean_dec_ref(v_sep_560_);
return v_b_564_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg___boxed(lean_object* v_sepArray_619_, lean_object* v_sep_620_, lean_object* v_trailingSep_621_, lean_object* v___x_622_, lean_object* v_a_623_, lean_object* v_b_624_){
_start:
{
uint8_t v_trailingSep_boxed_625_; lean_object* v_res_626_; 
v_trailingSep_boxed_625_ = lean_unbox(v_trailingSep_621_);
v_res_626_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg(v_sepArray_619_, v_sep_620_, v_trailingSep_boxed_625_, v___x_622_, v_a_623_, v_b_624_);
lean_dec(v___x_622_);
lean_dec_ref(v_sepArray_619_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(lean_object* v_sep_629_, lean_object* v_sepArray_630_, uint8_t v_trailingSep_631_){
_start:
{
lean_object* v___x_632_; lean_object* v_r_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_632_ = lean_unsigned_to_nat(0u);
v_r_633_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_634_ = lean_array_get_size(v_sepArray_630_);
v___x_635_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize___closed__0));
v___x_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v___x_634_);
v___x_637_ = lean_unsigned_to_nat(1u);
v___x_638_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_638_, 0, v___x_632_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
lean_ctor_set(v___x_638_, 2, v___x_636_);
v___x_639_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg(v_sepArray_630_, v_sep_629_, v_trailingSep_631_, v___x_634_, v___x_638_, v_r_633_);
if (v_trailingSep_631_ == 1)
{
lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_640_ = lean_unsigned_to_nat(2u);
v___x_641_ = lean_array_get_size(v___x_639_);
v___x_642_ = lean_nat_mod(v___x_641_, v___x_640_);
v___x_643_ = lean_nat_dec_eq(v___x_642_, v___x_632_);
lean_dec(v___x_642_);
if (v___x_643_ == 0)
{
return v___x_639_;
}
else
{
lean_object* v___x_644_; 
v___x_644_ = lean_array_pop(v___x_639_);
return v___x_644_;
}
}
else
{
return v___x_639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize___boxed(lean_object* v_sep_645_, lean_object* v_sepArray_646_, lean_object* v_trailingSep_647_){
_start:
{
uint8_t v_trailingSep_boxed_648_; lean_object* v_res_649_; 
v_trailingSep_boxed_648_ = lean_unbox(v_trailingSep_647_);
v_res_649_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_645_, v_sepArray_646_, v_trailingSep_boxed_648_);
lean_dec_ref(v_sepArray_646_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0(lean_object* v_sepArray_650_, lean_object* v_sep_651_, uint8_t v_trailingSep_652_, lean_object* v___x_653_, lean_object* v_inst_654_, lean_object* v_R_655_, lean_object* v_a_656_, lean_object* v_b_657_, lean_object* v_c_658_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___redArg(v_sepArray_650_, v_sep_651_, v_trailingSep_652_, v___x_653_, v_a_656_, v_b_657_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0___boxed(lean_object* v_sepArray_660_, lean_object* v_sep_661_, lean_object* v_trailingSep_662_, lean_object* v___x_663_, lean_object* v_inst_664_, lean_object* v_R_665_, lean_object* v_a_666_, lean_object* v_b_667_, lean_object* v_c_668_){
_start:
{
uint8_t v_trailingSep_boxed_669_; lean_object* v_res_670_; 
v_trailingSep_boxed_669_ = lean_unbox(v_trailingSep_662_);
v_res_670_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize_spec__0(v_sepArray_660_, v_sep_661_, v_trailingSep_boxed_669_, v___x_663_, v_inst_664_, v_R_665_, v_a_666_, v_b_667_, v_c_668_);
lean_dec(v___x_663_);
lean_dec_ref(v_sepArray_660_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg(lean_object* v_sepArray_671_, lean_object* v_sep_672_, lean_object* v_afterSep_x3f_673_, lean_object* v_afterElem_x3f_674_, size_t v_sz_675_, size_t v_i_676_, lean_object* v_bs_677_){
_start:
{
uint8_t v___x_678_; 
v___x_678_ = lean_usize_dec_lt(v_i_676_, v_sz_675_);
if (v___x_678_ == 0)
{
lean_dec(v_afterElem_x3f_674_);
lean_dec(v_afterSep_x3f_673_);
lean_dec_ref(v_sep_672_);
return v_bs_677_;
}
else
{
lean_object* v_v_679_; lean_object* v___x_680_; lean_object* v_bs_x27_681_; lean_object* v___y_683_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v_v_679_ = lean_array_uget(v_bs_677_, v_i_676_);
v___x_680_ = lean_unsigned_to_nat(0u);
v_bs_x27_681_ = lean_array_uset(v_bs_677_, v_i_676_, v___x_680_);
v___x_702_ = lean_usize_to_nat(v_i_676_);
v___x_703_ = lean_array_get_size(v_sepArray_671_);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_sub(v___x_703_, v___x_704_);
v___x_706_ = lean_nat_dec_eq(v___x_702_, v___x_705_);
lean_dec(v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v_isElem_709_; lean_object* v___y_711_; 
v___x_707_ = lean_unsigned_to_nat(2u);
v___x_708_ = lean_nat_mod(v___x_702_, v___x_707_);
lean_dec(v___x_702_);
v_isElem_709_ = lean_nat_dec_eq(v___x_708_, v___x_680_);
lean_dec(v___x_708_);
if (v_isElem_709_ == 0)
{
lean_inc(v_afterSep_x3f_673_);
v___y_711_ = v_afterSep_x3f_673_;
goto v___jp_710_;
}
else
{
lean_inc(v_afterElem_x3f_674_);
v___y_711_ = v_afterElem_x3f_674_;
goto v___jp_710_;
}
v___jp_710_:
{
if (v_isElem_709_ == 0)
{
uint8_t v___x_712_; 
v___x_712_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_v_679_);
if (v___x_712_ == 0)
{
v___y_689_ = v___y_711_;
v___y_690_ = v_v_679_;
goto v___jp_688_;
}
else
{
lean_object* v___x_713_; lean_object* v___x_714_; 
lean_dec(v_v_679_);
lean_inc_ref(v_sep_672_);
v___x_713_ = l_Lean_Fmt_Doc_text___override___redArg(v_sep_672_);
v___x_714_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_713_);
v___y_689_ = v___y_711_;
v___y_690_ = v___x_714_;
goto v___jp_688_;
}
}
else
{
v___y_689_ = v___y_711_;
v___y_690_ = v_v_679_;
goto v___jp_688_;
}
}
}
else
{
lean_dec(v___x_702_);
v___y_683_ = v_v_679_;
goto v___jp_682_;
}
v___jp_682_:
{
size_t v___x_684_; size_t v___x_685_; lean_object* v___x_686_; 
v___x_684_ = ((size_t)1ULL);
v___x_685_ = lean_usize_add(v_i_676_, v___x_684_);
v___x_686_ = lean_array_uset(v_bs_x27_681_, v_i_676_, v___y_683_);
v_i_676_ = v___x_685_;
v_bs_677_ = v___x_686_;
goto _start;
}
v___jp_688_:
{
if (lean_obj_tag(v___y_689_) == 1)
{
lean_object* v_val_691_; uint8_t v___x_692_; 
v_val_691_ = lean_ctor_get(v___y_689_, 0);
lean_inc(v_val_691_);
lean_dec_ref_known(v___y_689_, 1);
v___x_692_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_690_);
if (v___x_692_ == 0)
{
uint8_t v___x_693_; 
v___x_693_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_val_691_);
if (v___x_693_ == 0)
{
lean_object* v_doc_694_; lean_object* v_doc_695_; uint8_t v___x_696_; 
v_doc_694_ = lean_ctor_get(v___y_690_, 0);
lean_inc(v_doc_694_);
lean_dec_ref(v___y_690_);
v_doc_695_ = lean_ctor_get(v_val_691_, 0);
lean_inc(v_doc_695_);
lean_dec(v_val_691_);
v___x_696_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_694_);
if (v___x_696_ == 0)
{
uint8_t v___x_697_; 
v___x_697_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_695_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_694_, v_doc_695_);
v___x_699_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_698_);
v___y_683_ = v___x_699_;
goto v___jp_682_;
}
else
{
lean_object* v___x_700_; 
lean_dec(v_doc_695_);
v___x_700_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_694_);
v___y_683_ = v___x_700_;
goto v___jp_682_;
}
}
else
{
lean_object* v___x_701_; 
lean_dec(v_doc_694_);
v___x_701_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_695_);
v___y_683_ = v___x_701_;
goto v___jp_682_;
}
}
else
{
lean_dec(v_val_691_);
v___y_683_ = v___y_690_;
goto v___jp_682_;
}
}
else
{
lean_dec_ref(v___y_690_);
v___y_683_ = v_val_691_;
goto v___jp_682_;
}
}
else
{
lean_dec(v___y_689_);
v___y_683_ = v___y_690_;
goto v___jp_682_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg___boxed(lean_object* v_sepArray_715_, lean_object* v_sep_716_, lean_object* v_afterSep_x3f_717_, lean_object* v_afterElem_x3f_718_, lean_object* v_sz_719_, lean_object* v_i_720_, lean_object* v_bs_721_){
_start:
{
size_t v_sz_boxed_722_; size_t v_i_boxed_723_; lean_object* v_res_724_; 
v_sz_boxed_722_ = lean_unbox_usize(v_sz_719_);
lean_dec(v_sz_719_);
v_i_boxed_723_ = lean_unbox_usize(v_i_720_);
lean_dec(v_i_720_);
v_res_724_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg(v_sepArray_715_, v_sep_716_, v_afterSep_x3f_717_, v_afterElem_x3f_718_, v_sz_boxed_722_, v_i_boxed_723_, v_bs_721_);
lean_dec_ref(v_sepArray_715_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep(lean_object* v_sep_725_, lean_object* v_sepArray_726_, lean_object* v_afterElem_x3f_727_, lean_object* v_afterSep_x3f_728_){
_start:
{
size_t v_sz_729_; size_t v___x_730_; lean_object* v_docs_731_; lean_object* v___x_732_; 
v_sz_729_ = lean_array_size(v_sepArray_726_);
v___x_730_ = ((size_t)0ULL);
lean_inc_ref(v_sepArray_726_);
v_docs_731_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg(v_sepArray_726_, v_sep_725_, v_afterSep_x3f_728_, v_afterElem_x3f_727_, v_sz_729_, v___x_730_, v_sepArray_726_);
lean_dec_ref(v_sepArray_726_);
v___x_732_ = l_Lean_Fmt_TaggedDoc_join(v_docs_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0(lean_object* v_sepArray_733_, lean_object* v_sep_734_, lean_object* v_afterSep_x3f_735_, lean_object* v_afterElem_x3f_736_, lean_object* v_as_737_, size_t v_sz_738_, size_t v_i_739_, lean_object* v_bs_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___redArg(v_sepArray_733_, v_sep_734_, v_afterSep_x3f_735_, v_afterElem_x3f_736_, v_sz_738_, v_i_739_, v_bs_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0___boxed(lean_object* v_sepArray_742_, lean_object* v_sep_743_, lean_object* v_afterSep_x3f_744_, lean_object* v_afterElem_x3f_745_, lean_object* v_as_746_, lean_object* v_sz_747_, lean_object* v_i_748_, lean_object* v_bs_749_){
_start:
{
size_t v_sz_boxed_750_; size_t v_i_boxed_751_; lean_object* v_res_752_; 
v_sz_boxed_750_ = lean_unbox_usize(v_sz_747_);
lean_dec(v_sz_747_);
v_i_boxed_751_ = lean_unbox_usize(v_i_748_);
lean_dec(v_i_748_);
v_res_752_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep_spec__0(v_sepArray_742_, v_sep_743_, v_afterSep_x3f_744_, v_afterElem_x3f_745_, v_as_746_, v_sz_boxed_750_, v_i_boxed_751_, v_bs_749_);
lean_dec_ref(v_as_746_);
lean_dec_ref(v_sepArray_742_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg(lean_object* v_upperBound_753_, lean_object* v___x_754_, lean_object* v_sep_755_, lean_object* v_a_756_, lean_object* v_b_757_){
_start:
{
lean_object* v_a_759_; uint8_t v___x_763_; 
v___x_763_ = lean_nat_dec_lt(v_a_756_, v_upperBound_753_);
if (v___x_763_ == 0)
{
lean_dec(v_a_756_);
lean_dec_ref(v_sep_755_);
return v_b_757_;
}
else
{
lean_object* v_fst_764_; lean_object* v_snd_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_785_; 
v_fst_764_ = lean_ctor_get(v_b_757_, 0);
v_snd_765_ = lean_ctor_get(v_b_757_, 1);
v_isSharedCheck_785_ = !lean_is_exclusive(v_b_757_);
if (v_isSharedCheck_785_ == 0)
{
v___x_767_ = v_b_757_;
v_isShared_768_ = v_isSharedCheck_785_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_snd_765_);
lean_inc(v_fst_764_);
lean_dec(v_b_757_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_785_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___y_770_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_775_ = lean_unsigned_to_nat(0u);
v___x_776_ = lean_array_fget_borrowed(v___x_754_, v_a_756_);
v___x_777_ = lean_unsigned_to_nat(2u);
v___x_778_ = lean_nat_mod(v_a_756_, v___x_777_);
v___x_779_ = lean_nat_dec_eq(v___x_778_, v___x_775_);
lean_dec(v___x_778_);
if (v___x_779_ == 0)
{
uint8_t v___x_780_; 
v___x_780_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_776_);
if (v___x_780_ == 0)
{
lean_inc(v___x_776_);
v___y_770_ = v___x_776_;
goto v___jp_769_;
}
else
{
lean_object* v___x_781_; lean_object* v___x_782_; 
lean_inc_ref(v_sep_755_);
v___x_781_ = l_Lean_Fmt_Doc_text___override___redArg(v_sep_755_);
v___x_782_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_781_);
v___y_770_ = v___x_782_;
goto v___jp_769_;
}
}
else
{
lean_object* v___x_783_; lean_object* v___x_784_; 
lean_del_object(v___x_767_);
lean_inc(v___x_776_);
v___x_783_ = lean_array_push(v_fst_764_, v___x_776_);
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v_snd_765_);
v_a_759_ = v___x_784_;
goto v___jp_758_;
}
v___jp_769_:
{
lean_object* v___x_771_; lean_object* v___x_773_; 
v___x_771_ = lean_array_push(v_snd_765_, v___y_770_);
if (v_isShared_768_ == 0)
{
lean_ctor_set(v___x_767_, 1, v___x_771_);
v___x_773_ = v___x_767_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_fst_764_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v___x_771_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
v_a_759_ = v___x_773_;
goto v___jp_758_;
}
}
}
}
v___jp_758_:
{
lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_760_ = lean_unsigned_to_nat(1u);
v___x_761_ = lean_nat_add(v_a_756_, v___x_760_);
lean_dec(v_a_756_);
v_a_756_ = v___x_761_;
v_b_757_ = v_a_759_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg___boxed(lean_object* v_upperBound_786_, lean_object* v___x_787_, lean_object* v_sep_788_, lean_object* v_a_789_, lean_object* v_b_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg(v_upperBound_786_, v___x_787_, v_sep_788_, v_a_789_, v_b_790_);
lean_dec_ref(v___x_787_);
lean_dec(v_upperBound_786_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split(lean_object* v_sep_794_, lean_object* v_sepArray_795_){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v_fst_800_; lean_object* v_snd_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_808_; 
v___x_796_ = lean_unsigned_to_nat(0u);
v___x_797_ = lean_array_get_size(v_sepArray_795_);
v___x_798_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split___closed__0));
v___x_799_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg(v___x_797_, v_sepArray_795_, v_sep_794_, v___x_796_, v___x_798_);
v_fst_800_ = lean_ctor_get(v___x_799_, 0);
v_snd_801_ = lean_ctor_get(v___x_799_, 1);
v_isSharedCheck_808_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_808_ == 0)
{
v___x_803_ = v___x_799_;
v_isShared_804_ = v_isSharedCheck_808_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_snd_801_);
lean_inc(v_fst_800_);
lean_dec(v___x_799_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_808_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_806_; 
if (v_isShared_804_ == 0)
{
v___x_806_ = v___x_803_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v_fst_800_);
lean_ctor_set(v_reuseFailAlloc_807_, 1, v_snd_801_);
v___x_806_ = v_reuseFailAlloc_807_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
return v___x_806_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split___boxed(lean_object* v_sep_809_, lean_object* v_sepArray_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split(v_sep_809_, v_sepArray_810_);
lean_dec_ref(v_sepArray_810_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0(lean_object* v_upperBound_812_, lean_object* v___x_813_, lean_object* v_sep_814_, lean_object* v_inst_815_, lean_object* v_R_816_, lean_object* v_a_817_, lean_object* v_b_818_, lean_object* v_c_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___redArg(v_upperBound_812_, v___x_813_, v_sep_814_, v_a_817_, v_b_818_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0___boxed(lean_object* v_upperBound_821_, lean_object* v___x_822_, lean_object* v_sep_823_, lean_object* v_inst_824_, lean_object* v_R_825_, lean_object* v_a_826_, lean_object* v_b_827_, lean_object* v_c_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split_spec__0(v_upperBound_821_, v___x_822_, v_sep_823_, v_inst_824_, v_R_825_, v_a_826_, v_b_827_, v_c_828_);
lean_dec_ref(v___x_822_);
lean_dec(v_upperBound_821_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg(lean_object* v_fst_830_, lean_object* v_val_831_, size_t v_sz_832_, size_t v_i_833_, lean_object* v_bs_834_){
_start:
{
uint8_t v___x_835_; 
v___x_835_ = lean_usize_dec_lt(v_i_833_, v_sz_832_);
if (v___x_835_ == 0)
{
lean_dec_ref(v_val_831_);
return v_bs_834_;
}
else
{
lean_object* v_v_836_; lean_object* v___x_837_; lean_object* v_bs_x27_838_; lean_object* v___y_840_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v_v_836_ = lean_array_uget(v_bs_834_, v_i_833_);
v___x_837_ = lean_unsigned_to_nat(0u);
v_bs_x27_838_ = lean_array_uset(v_bs_834_, v_i_833_, v___x_837_);
v___x_845_ = lean_usize_to_nat(v_i_833_);
v___x_846_ = lean_array_get_size(v_fst_830_);
v___x_847_ = lean_unsigned_to_nat(1u);
v___x_848_ = lean_nat_sub(v___x_846_, v___x_847_);
v___x_849_ = lean_nat_dec_eq(v___x_845_, v___x_848_);
lean_dec(v___x_848_);
lean_dec(v___x_845_);
if (v___x_849_ == 0)
{
uint8_t v___x_850_; 
v___x_850_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_v_836_);
if (v___x_850_ == 0)
{
uint8_t v___x_851_; 
v___x_851_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_val_831_);
if (v___x_851_ == 0)
{
lean_object* v_doc_852_; lean_object* v_doc_853_; uint8_t v___x_854_; 
v_doc_852_ = lean_ctor_get(v_v_836_, 0);
lean_inc(v_doc_852_);
lean_dec(v_v_836_);
v_doc_853_ = lean_ctor_get(v_val_831_, 0);
v___x_854_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_852_);
if (v___x_854_ == 0)
{
uint8_t v___x_855_; 
v___x_855_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_853_);
if (v___x_855_ == 0)
{
lean_object* v___x_856_; lean_object* v___x_857_; 
lean_inc(v_doc_853_);
v___x_856_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_852_, v_doc_853_);
v___x_857_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_856_);
v___y_840_ = v___x_857_;
goto v___jp_839_;
}
else
{
lean_object* v___x_858_; 
v___x_858_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_852_);
v___y_840_ = v___x_858_;
goto v___jp_839_;
}
}
else
{
lean_object* v___x_859_; 
lean_dec(v_doc_852_);
lean_inc(v_doc_853_);
v___x_859_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_853_);
v___y_840_ = v___x_859_;
goto v___jp_839_;
}
}
else
{
v___y_840_ = v_v_836_;
goto v___jp_839_;
}
}
else
{
lean_dec(v_v_836_);
lean_inc_ref(v_val_831_);
v___y_840_ = v_val_831_;
goto v___jp_839_;
}
}
else
{
v___y_840_ = v_v_836_;
goto v___jp_839_;
}
v___jp_839_:
{
size_t v___x_841_; size_t v___x_842_; lean_object* v___x_843_; 
v___x_841_ = ((size_t)1ULL);
v___x_842_ = lean_usize_add(v_i_833_, v___x_841_);
v___x_843_ = lean_array_uset(v_bs_x27_838_, v_i_833_, v___y_840_);
v_i_833_ = v___x_842_;
v_bs_834_ = v___x_843_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg___boxed(lean_object* v_fst_860_, lean_object* v_val_861_, lean_object* v_sz_862_, lean_object* v_i_863_, lean_object* v_bs_864_){
_start:
{
size_t v_sz_boxed_865_; size_t v_i_boxed_866_; lean_object* v_res_867_; 
v_sz_boxed_865_ = lean_unbox_usize(v_sz_862_);
lean_dec(v_sz_862_);
v_i_boxed_866_ = lean_unbox_usize(v_i_863_);
lean_dec(v_i_863_);
v_res_867_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg(v_fst_860_, v_val_861_, v_sz_boxed_865_, v_i_boxed_866_, v_bs_864_);
lean_dec_ref(v_fst_860_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl(lean_object* v_sep_868_, lean_object* v_sepArray_869_, lean_object* v_afterElem_x3f_870_){
_start:
{
lean_object* v_elems_872_; lean_object* v___x_875_; 
v___x_875_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split(v_sep_868_, v_sepArray_869_);
if (lean_obj_tag(v_afterElem_x3f_870_) == 1)
{
lean_object* v_fst_876_; lean_object* v_val_877_; size_t v_sz_878_; size_t v___x_879_; lean_object* v_elems_880_; 
v_fst_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc_n(v_fst_876_, 2);
lean_dec_ref(v___x_875_);
v_val_877_ = lean_ctor_get(v_afterElem_x3f_870_, 0);
lean_inc(v_val_877_);
lean_dec_ref_known(v_afterElem_x3f_870_, 1);
v_sz_878_ = lean_array_size(v_fst_876_);
v___x_879_ = ((size_t)0ULL);
v_elems_880_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg(v_fst_876_, v_val_877_, v_sz_878_, v___x_879_, v_fst_876_);
lean_dec(v_fst_876_);
v_elems_872_ = v_elems_880_;
goto v___jp_871_;
}
else
{
lean_object* v_fst_881_; 
lean_dec(v_afterElem_x3f_870_);
v_fst_881_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_fst_881_);
lean_dec_ref(v___x_875_);
v_elems_872_ = v_fst_881_;
goto v___jp_871_;
}
v___jp_871_:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_874_ = l_Lean_Fmt_TaggedDoc_joinUsing(v___x_873_, v_elems_872_);
return v___x_874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl___boxed(lean_object* v_sep_882_, lean_object* v_sepArray_883_, lean_object* v_afterElem_x3f_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl(v_sep_882_, v_sepArray_883_, v_afterElem_x3f_884_);
lean_dec_ref(v_sepArray_883_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0(lean_object* v_fst_886_, lean_object* v_val_887_, lean_object* v_as_888_, size_t v_sz_889_, size_t v_i_890_, lean_object* v_bs_891_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg(v_fst_886_, v_val_887_, v_sz_889_, v_i_890_, v_bs_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___boxed(lean_object* v_fst_893_, lean_object* v_val_894_, lean_object* v_as_895_, lean_object* v_sz_896_, lean_object* v_i_897_, lean_object* v_bs_898_){
_start:
{
size_t v_sz_boxed_899_; size_t v_i_boxed_900_; lean_object* v_res_901_; 
v_sz_boxed_899_ = lean_unbox_usize(v_sz_896_);
lean_dec(v_sz_896_);
v_i_boxed_900_ = lean_unbox_usize(v_i_897_);
lean_dec(v_i_897_);
v_res_901_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0(v_fst_893_, v_val_894_, v_as_895_, v_sz_boxed_899_, v_i_boxed_900_, v_bs_898_);
lean_dec_ref(v_as_895_);
lean_dec_ref(v_fst_893_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(lean_object* v_sep_902_, lean_object* v_sepArray_903_, lean_object* v_afterElem_904_){
_start:
{
lean_object* v___x_905_; lean_object* v_fst_906_; lean_object* v_snd_907_; lean_object* v___y_909_; lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_905_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_split(v_sep_902_, v_sepArray_903_);
v_fst_906_ = lean_ctor_get(v___x_905_, 0);
v_snd_907_ = lean_ctor_get(v___x_905_, 1);
v___x_912_ = lean_array_get_size(v_snd_907_);
v___x_913_ = lean_unsigned_to_nat(0u);
v___x_914_ = lean_nat_dec_eq(v___x_912_, v___x_913_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; uint8_t v___x_916_; 
v___x_915_ = lean_array_get_size(v_fst_906_);
v___x_916_ = lean_nat_dec_eq(v___x_912_, v___x_915_);
if (v___x_916_ == 0)
{
lean_dec_ref(v_afterElem_904_);
return v___x_905_;
}
else
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
lean_inc(v_snd_907_);
lean_inc(v_fst_906_);
lean_dec_ref(v___x_905_);
v___x_917_ = lean_unsigned_to_nat(1u);
v___x_918_ = lean_nat_sub(v___x_915_, v___x_917_);
v___x_919_ = lean_nat_dec_lt(v___x_918_, v___x_915_);
if (v___x_919_ == 0)
{
lean_dec(v___x_918_);
lean_dec_ref(v_afterElem_904_);
v___y_909_ = v_fst_906_;
goto v___jp_908_;
}
else
{
lean_object* v___x_920_; lean_object* v_xs_921_; lean_object* v_v_922_; lean_object* v___x_923_; lean_object* v_xs_x27_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_920_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_xs_921_ = lean_ensure_exclusive_array(v_fst_906_);
v_v_922_ = lean_array_fget_borrowed(v_xs_921_, v___x_918_);
v___x_923_ = lean_box(0);
v_xs_x27_924_ = lean_array_fset_exclusive_no_dec(v_xs_921_, v___x_918_, v___x_923_);
v___x_925_ = lean_nat_sub(v___x_912_, v___x_917_);
v___x_926_ = lean_array_get_borrowed(v___x_920_, v_snd_907_, v___x_925_);
lean_dec(v___x_925_);
v___x_927_ = lean_unsigned_to_nat(3u);
v___x_928_ = lean_mk_empty_array_with_capacity(v___x_927_);
v___x_929_ = lean_array_push(v___x_928_, v_v_922_);
v___x_930_ = lean_array_push(v___x_929_, v_afterElem_904_);
lean_inc(v___x_926_);
v___x_931_ = lean_array_push(v___x_930_, v___x_926_);
v___x_932_ = l_Lean_Fmt_TaggedDoc_join(v___x_931_);
v___x_933_ = lean_array_fset(v_xs_x27_924_, v___x_918_, v___x_932_);
lean_dec(v___x_918_);
v___y_909_ = v___x_933_;
goto v___jp_908_;
}
}
}
else
{
lean_dec_ref(v_afterElem_904_);
return v___x_905_;
}
v___jp_908_:
{
lean_object* v_seps_910_; lean_object* v___x_911_; 
v_seps_910_ = lean_array_pop(v_snd_907_);
v___x_911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_911_, 0, v___y_909_);
lean_ctor_set(v___x_911_, 1, v_seps_910_);
return v___x_911_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep___boxed(lean_object* v_sep_934_, lean_object* v_sepArray_935_, lean_object* v_afterElem_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(v_sep_934_, v_sepArray_935_, v_afterElem_936_);
lean_dec_ref(v_sepArray_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0(lean_object* v___x_938_, lean_object* v_snd_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v_i_942_){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v_sep_949_; lean_object* v___x_950_; 
v___x_943_ = lean_array_get_borrowed(v___x_938_, v_snd_939_, v_i_942_);
v___x_944_ = lean_unsigned_to_nat(3u);
v___x_945_ = lean_mk_empty_array_with_capacity(v___x_944_);
v___x_946_ = lean_array_push(v___x_945_, v___y_940_);
lean_inc(v___x_943_);
v___x_947_ = lean_array_push(v___x_946_, v___x_943_);
v___x_948_ = lean_array_push(v___x_947_, v___y_941_);
v_sep_949_ = l_Lean_Fmt_TaggedDoc_join(v___x_948_);
lean_inc_ref(v_sep_949_);
v___x_950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_950_, 0, v_sep_949_);
lean_ctor_set(v___x_950_, 1, v_sep_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0___boxed(lean_object* v___x_951_, lean_object* v_snd_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v_i_955_){
_start:
{
lean_object* v_res_956_; 
v_res_956_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0(v___x_951_, v_snd_952_, v___y_953_, v___y_954_, v_i_955_);
lean_dec(v_i_955_);
lean_dec_ref(v_snd_952_);
lean_dec_ref(v___x_951_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(lean_object* v_sep_957_, lean_object* v_sepArray_958_, lean_object* v_afterElem_x3f_959_, lean_object* v_afterSep_x3f_960_){
_start:
{
lean_object* v___x_961_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_971_; 
v___x_961_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
if (!lean_is_scalar(v_afterElem_x3f_959_))
{
lean_object* v_val_975_; 
v_val_975_ = lean_ctor_get(v_afterElem_x3f_959_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v_afterElem_x3f_959_, 1);
v___y_971_ = v_val_975_;
goto v___jp_970_;
}
else
{
lean_object* v___x_974_; 
v___x_974_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_971_ = v___x_974_;
goto v___jp_970_;
}
v___jp_962_:
{
lean_object* v___x_965_; lean_object* v_fst_966_; lean_object* v_snd_967_; lean_object* v___f_968_; lean_object* v___x_969_; 
lean_inc_ref(v___y_963_);
v___x_965_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(v_sep_957_, v_sepArray_958_, v___y_963_);
v_fst_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_fst_966_);
v_snd_967_ = lean_ctor_get(v___x_965_, 1);
lean_inc(v_snd_967_);
lean_dec_ref(v___x_965_);
v___f_968_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0___boxed), 5, 4);
lean_closure_set(v___f_968_, 0, v___x_961_);
lean_closure_set(v___f_968_, 1, v_snd_967_);
lean_closure_set(v___f_968_, 2, v___y_963_);
lean_closure_set(v___f_968_, 3, v___y_964_);
v___x_969_ = l_Lean_Fmt_TaggedDoc_fillWith(v_fst_966_, v___f_968_);
return v___x_969_;
}
v___jp_970_:
{
if (!lean_is_scalar(v_afterSep_x3f_960_))
{
lean_object* v_val_973_; 
v_val_973_ = lean_ctor_get(v_afterSep_x3f_960_, 0);
lean_inc(v_val_973_);
lean_dec_ref_known(v_afterSep_x3f_960_, 1);
v___y_963_ = v___y_971_;
v___y_964_ = v_val_973_;
goto v___jp_962_;
}
else
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_963_ = v___y_971_;
v___y_964_ = v___x_972_;
goto v___jp_962_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___boxed(lean_object* v_sep_976_, lean_object* v_sepArray_977_, lean_object* v_afterElem_x3f_978_, lean_object* v_afterSep_x3f_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(v_sep_976_, v_sepArray_977_, v_afterElem_x3f_978_, v_afterSep_x3f_979_);
lean_dec_ref(v_sepArray_977_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0(lean_object* v___x_981_, lean_object* v_snd_982_, lean_object* v___y_983_, lean_object* v_i_984_){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v_sep_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_985_ = lean_array_get_borrowed(v___x_981_, v_snd_982_, v_i_984_);
v___x_986_ = lean_unsigned_to_nat(2u);
v___x_987_ = lean_mk_empty_array_with_capacity(v___x_986_);
lean_inc_ref(v___x_987_);
v___x_988_ = lean_array_push(v___x_987_, v___y_983_);
lean_inc(v___x_985_);
v___x_989_ = lean_array_push(v___x_988_, v___x_985_);
v_sep_990_ = l_Lean_Fmt_TaggedDoc_join(v___x_989_);
v___x_991_ = l_Lean_Fmt_TaggedDoc_space;
lean_inc_ref(v_sep_990_);
v___x_992_ = lean_array_push(v___x_987_, v_sep_990_);
v___x_993_ = lean_array_push(v___x_992_, v___x_991_);
v___x_994_ = l_Lean_Fmt_TaggedDoc_join(v___x_993_);
v___x_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
lean_ctor_set(v___x_995_, 1, v_sep_990_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0___boxed(lean_object* v___x_996_, lean_object* v_snd_997_, lean_object* v___y_998_, lean_object* v_i_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0(v___x_996_, v_snd_997_, v___y_998_, v_i_999_);
lean_dec(v_i_999_);
lean_dec_ref(v_snd_997_);
lean_dec_ref(v___x_996_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(lean_object* v_sep_1001_, lean_object* v_sepArray_1002_, lean_object* v_afterElem_x3f_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v___y_1006_; 
v___x_1004_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
if (!lean_is_scalar(v_afterElem_x3f_1003_))
{
lean_object* v_val_1013_; 
v_val_1013_ = lean_ctor_get(v_afterElem_x3f_1003_, 0);
lean_inc(v_val_1013_);
lean_dec_ref_known(v_afterElem_x3f_1003_, 1);
v___y_1006_ = v_val_1013_;
goto v___jp_1005_;
}
else
{
lean_object* v___x_1012_; 
v___x_1012_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_1006_ = v___x_1012_;
goto v___jp_1005_;
}
v___jp_1005_:
{
lean_object* v___x_1007_; lean_object* v_fst_1008_; lean_object* v_snd_1009_; lean_object* v___f_1010_; lean_object* v___x_1011_; 
lean_inc_ref(v___y_1006_);
v___x_1007_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(v_sep_1001_, v_sepArray_1002_, v___y_1006_);
v_fst_1008_ = lean_ctor_get(v___x_1007_, 0);
lean_inc(v_fst_1008_);
v_snd_1009_ = lean_ctor_get(v___x_1007_, 1);
lean_inc(v_snd_1009_);
lean_dec_ref(v___x_1007_);
v___f_1010_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1010_, 0, v___x_1004_);
lean_closure_set(v___f_1010_, 1, v_snd_1009_);
lean_closure_set(v___f_1010_, 2, v___y_1006_);
v___x_1011_ = l_Lean_Fmt_TaggedDoc_fillWith(v_fst_1008_, v___f_1010_);
return v___x_1011_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___boxed(lean_object* v_sep_1014_, lean_object* v_sepArray_1015_, lean_object* v_afterElem_x3f_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(v_sep_1014_, v_sepArray_1015_, v_afterElem_x3f_1016_);
lean_dec_ref(v_sepArray_1015_);
return v_res_1017_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepArray___closed__0(void){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = l_Lean_Fmt_TaggedDoc_space;
v___x_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepArray(lean_object* v_sep_1020_, lean_object* v_sepArray_1021_, lean_object* v_format_1022_){
_start:
{
lean_object* v___x_1023_; uint8_t v___y_1025_; 
v___x_1023_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
switch(lean_ptr_tag(v_format_1022_))
{
case 1:
{
uint8_t v_trailingSep_1053_; 
v_trailingSep_1053_ = lean_ctor_get_uint8(v_format_1022_, sizeof(void*)*1 + 1);
v___y_1025_ = v_trailingSep_1053_;
goto v___jp_1024_;
}
case 3:
{
uint8_t v_trailingSep_1054_; 
v_trailingSep_1054_ = lean_ctor_get_uint8(v_format_1022_, sizeof(void*)*1);
v___y_1025_ = v_trailingSep_1054_;
goto v___jp_1024_;
}
default: 
{
uint8_t v_trailingSep_1055_; 
v_trailingSep_1055_ = lean_ctor_get_uint8(v_format_1022_, sizeof(void*)*2);
v___y_1025_ = v_trailingSep_1055_;
goto v___jp_1024_;
}
}
v___jp_1024_:
{
lean_object* v_sepArray_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
lean_inc_ref(v_sep_1020_);
v_sepArray_1026_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_1020_, v_sepArray_1021_, v___y_1025_);
v___x_1027_ = lean_array_get_size(v_sepArray_1026_);
v___x_1028_ = lean_unsigned_to_nat(0u);
v___x_1029_ = lean_nat_dec_eq(v___x_1027_, v___x_1028_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; uint8_t v___x_1031_; 
v___x_1030_ = lean_unsigned_to_nat(1u);
v___x_1031_ = lean_nat_dec_eq(v___x_1027_, v___x_1030_);
if (v___x_1031_ == 0)
{
switch(lean_ptr_tag(v_format_1022_))
{
case 0:
{
lean_object* v_afterElem_x3f_1032_; lean_object* v_afterSep_x3f_1033_; lean_object* v___x_1034_; 
v_afterElem_x3f_1032_ = lean_ctor_get(v_format_1022_, 0);
lean_inc(v_afterElem_x3f_1032_);
v_afterSep_x3f_1033_ = lean_ctor_get(v_format_1022_, 1);
lean_inc(v_afterSep_x3f_1033_);
lean_dec_ref_known(v_format_1022_, 2);
v___x_1034_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep(v_sep_1020_, v_sepArray_1026_, v_afterElem_x3f_1032_, v_afterSep_x3f_1033_);
return v___x_1034_;
}
case 1:
{
uint8_t v_allowFlattening_1035_; lean_object* v_afterElem_x3f_1036_; lean_object* v_joinedUsingNl_1037_; 
v_allowFlattening_1035_ = lean_ctor_get_uint8(v_format_1022_, sizeof(void*)*1);
v_afterElem_x3f_1036_ = lean_ctor_get(v_format_1022_, 0);
lean_inc_n(v_afterElem_x3f_1036_, 2);
lean_dec_ref_known(v_format_1022_, 1);
lean_inc_ref(v_sep_1020_);
v_joinedUsingNl_1037_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl(v_sep_1020_, v_sepArray_1026_, v_afterElem_x3f_1036_);
if (v_allowFlattening_1035_ == 0)
{
lean_dec(v_afterElem_x3f_1036_);
lean_dec_ref(v_sepArray_1026_);
lean_dec_ref(v_sep_1020_);
return v_joinedUsingNl_1037_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1038_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepArray___closed__0, &l_Lean_Fmt_Layouts_sepArray___closed__0_once, _init_l_Lean_Fmt_Layouts_sepArray___closed__0);
v___x_1039_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep(v_sep_1020_, v_sepArray_1026_, v_afterElem_x3f_1036_, v___x_1038_);
v___x_1040_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_1039_);
v___x_1041_ = lean_unsigned_to_nat(2u);
v___x_1042_ = lean_mk_empty_array_with_capacity(v___x_1041_);
v___x_1043_ = lean_array_push(v___x_1042_, v___x_1040_);
v___x_1044_ = lean_array_push(v___x_1043_, v_joinedUsingNl_1037_);
v___x_1045_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_1044_);
return v___x_1045_;
}
}
case 2:
{
lean_object* v_afterElem_x3f_1046_; lean_object* v_afterSep_x3f_1047_; lean_object* v___x_1048_; 
v_afterElem_x3f_1046_ = lean_ctor_get(v_format_1022_, 0);
lean_inc(v_afterElem_x3f_1046_);
v_afterSep_x3f_1047_ = lean_ctor_get(v_format_1022_, 1);
lean_inc(v_afterSep_x3f_1047_);
lean_dec_ref_known(v_format_1022_, 2);
v___x_1048_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(v_sep_1020_, v_sepArray_1026_, v_afterElem_x3f_1046_, v_afterSep_x3f_1047_);
lean_dec_ref(v_sepArray_1026_);
return v___x_1048_;
}
case 3:
{
lean_object* v_afterElem_x3f_1049_; lean_object* v___x_1050_; 
v_afterElem_x3f_1049_ = lean_ctor_get(v_format_1022_, 0);
lean_inc(v_afterElem_x3f_1049_);
lean_dec_ref_known(v_format_1022_, 1);
v___x_1050_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(v_sep_1020_, v_sepArray_1026_, v_afterElem_x3f_1049_);
lean_dec_ref(v_sepArray_1026_);
return v___x_1050_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1051_; 
lean_dec_ref(v_format_1022_);
lean_dec_ref(v_sep_1020_);
v___x_1051_ = lean_array_get(v___x_1023_, v_sepArray_1026_, v___x_1028_);
lean_dec_ref(v_sepArray_1026_);
return v___x_1051_;
}
}
else
{
lean_object* v___x_1052_; 
lean_dec_ref(v_sepArray_1026_);
lean_dec_ref(v_format_1022_);
lean_dec_ref(v_sep_1020_);
v___x_1052_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_1052_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepArray___boxed(lean_object* v_sep_1056_, lean_object* v_sepArray_1057_, lean_object* v_format_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1056_, v_sepArray_1057_, v_format_1058_);
lean_dec_ref(v_sepArray_1057_);
return v_res_1059_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepLines___closed__0(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
return v___x_1061_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepLines___closed__1(void){
_start:
{
uint8_t v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1062_ = 1;
v___x_1063_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepLines___closed__0, &l_Lean_Fmt_Layouts_sepLines___closed__0_once, _init_l_Lean_Fmt_Layouts_sepLines___closed__0);
v___x_1064_ = lean_box(0);
v___x_1065_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
lean_ctor_set(v___x_1065_, 1, v___x_1063_);
lean_ctor_set_uint8(v___x_1065_, sizeof(void*)*2, v___x_1062_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepLines(lean_object* v_sep_1066_, lean_object* v_lines_1067_, uint8_t v_includeSeps_1068_){
_start:
{
if (v_includeSeps_1068_ == 0)
{
lean_object* v___x_1069_; uint8_t v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1069_ = lean_box(0);
v___x_1070_ = 1;
v___x_1071_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_1071_, 0, v___x_1069_);
lean_ctor_set_uint8(v___x_1071_, sizeof(void*)*1, v_includeSeps_1068_);
lean_ctor_set_uint8(v___x_1071_, sizeof(void*)*1 + 1, v___x_1070_);
v___x_1072_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1066_, v_lines_1067_, v___x_1071_);
return v___x_1072_;
}
else
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepLines___closed__1, &l_Lean_Fmt_Layouts_sepLines___closed__1_once, _init_l_Lean_Fmt_Layouts_sepLines___closed__1);
v___x_1074_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1066_, v_lines_1067_, v___x_1073_);
return v___x_1074_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepLines___boxed(lean_object* v_sep_1075_, lean_object* v_lines_1076_, lean_object* v_includeSeps_1077_){
_start:
{
uint8_t v_includeSeps_boxed_1078_; lean_object* v_res_1079_; 
v_includeSeps_boxed_1078_ = lean_unbox(v_includeSeps_1077_);
v_res_1079_ = l_Lean_Fmt_Layouts_sepLines(v_sep_1075_, v_lines_1076_, v_includeSeps_boxed_1078_);
lean_dec_ref(v_lines_1076_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepFill(lean_object* v_sep_1083_, lean_object* v_elems_1084_){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = ((lean_object*)(l_Lean_Fmt_Layouts_sepFill___closed__0));
v___x_1086_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1083_, v_elems_1084_, v___x_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepFill___boxed(lean_object* v_sep_1087_, lean_object* v_elems_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_Lean_Fmt_Layouts_sepFill(v_sep_1087_, v_elems_1088_);
lean_dec_ref(v_elems_1088_);
return v_res_1089_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
return v___x_1095_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2(void){
_start:
{
uint8_t v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1096_ = 1;
v___x_1097_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1, &l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1_once, _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1);
v___x_1098_ = lean_box(0);
v___x_1099_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
lean_ctor_set(v___x_1099_, 1, v___x_1097_);
lean_ctor_set_uint8(v___x_1099_, sizeof(void*)*2, v___x_1096_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical(lean_object* v_sep_1100_, lean_object* v_elems_1101_, uint8_t v_includeSeps_1102_){
_start:
{
uint8_t v___x_1103_; lean_object* v_elems_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1103_ = 1;
lean_inc_ref(v_sep_1100_);
v_elems_1104_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_1100_, v_elems_1101_, v___x_1103_);
v___x_1105_ = lean_array_get_size(v_elems_1104_);
v___x_1106_ = lean_unsigned_to_nat(1u);
v___x_1107_ = lean_nat_dec_eq(v___x_1105_, v___x_1106_);
if (v___x_1107_ == 0)
{
if (v_includeSeps_1102_ == 0)
{
lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1108_ = ((lean_object*)(l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__0));
v___x_1109_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1100_, v_elems_1104_, v___x_1108_);
lean_dec_ref(v_elems_1104_);
return v___x_1109_;
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2, &l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2_once, _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2);
v___x_1111_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1100_, v_elems_1104_, v___x_1110_);
lean_dec_ref(v_elems_1104_);
v___x_1112_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_1111_);
return v___x_1112_;
}
}
else
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
lean_dec_ref(v_sep_1100_);
v___x_1113_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1114_ = lean_unsigned_to_nat(0u);
v___x_1115_ = lean_array_get(v___x_1113_, v_elems_1104_, v___x_1114_);
lean_dec_ref(v_elems_1104_);
return v___x_1115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical___boxed(lean_object* v_sep_1116_, lean_object* v_elems_1117_, lean_object* v_includeSeps_1118_){
_start:
{
uint8_t v_includeSeps_boxed_1119_; lean_object* v_res_1120_; 
v_includeSeps_boxed_1119_ = lean_unbox(v_includeSeps_1118_);
v_res_1120_ = l_Lean_Fmt_Layouts_sepHorizontalOrVertical(v_sep_1116_, v_elems_1117_, v_includeSeps_boxed_1119_);
lean_dec_ref(v_elems_1117_);
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(lean_object* v___x_1121_, lean_object* v_docsWithIntermediateWhitespace_1122_, lean_object* v_a_1123_){
_start:
{
lean_object* v_fst_1124_; lean_object* v_snd_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1154_; 
v_fst_1124_ = lean_ctor_get(v_a_1123_, 0);
v_snd_1125_ = lean_ctor_get(v_a_1123_, 1);
v_isSharedCheck_1154_ = !lean_is_exclusive(v_a_1123_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1127_ = v_a_1123_;
v_isShared_1128_ = v_isSharedCheck_1154_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_snd_1125_);
lean_inc(v_fst_1124_);
lean_dec(v_a_1123_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1154_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_nat_dec_lt(v_snd_1125_, v___x_1121_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1131_; 
if (v_isShared_1128_ == 0)
{
v___x_1131_ = v___x_1127_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_fst_1124_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v_snd_1125_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
else
{
lean_object* v___f_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___y_1138_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___f_1133_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_1134_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1135_ = lean_unsigned_to_nat(1u);
v___x_1136_ = lean_array_get_borrowed(v___x_1134_, v_docsWithIntermediateWhitespace_1122_, v_snd_1125_);
v___x_1149_ = lean_nat_add(v_snd_1125_, v___x_1135_);
v___x_1150_ = lean_array_get_size(v_docsWithIntermediateWhitespace_1122_);
v___x_1151_ = lean_nat_dec_lt(v___x_1149_, v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; 
lean_dec(v___x_1149_);
v___x_1152_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_1138_ = v___x_1152_;
goto v___jp_1137_;
}
else
{
lean_object* v___x_1153_; 
v___x_1153_ = lean_array_fget_borrowed(v_docsWithIntermediateWhitespace_1122_, v___x_1149_);
lean_dec(v___x_1149_);
lean_inc(v___x_1153_);
v___y_1138_ = v___x_1153_;
goto v___jp_1137_;
}
v___jp_1137_:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1146_; 
lean_inc(v___x_1136_);
v___x_1139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1139_, 0, v___x_1136_);
v___x_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1140_, 0, v___y_1138_);
lean_ctor_set(v___x_1140_, 1, v___f_1133_);
v___x_1141_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1139_, v___x_1140_);
v___x_1142_ = lean_array_push(v_fst_1124_, v___x_1141_);
v___x_1143_ = lean_unsigned_to_nat(2u);
v___x_1144_ = lean_nat_add(v_snd_1125_, v___x_1143_);
lean_dec(v_snd_1125_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 1, v___x_1144_);
lean_ctor_set(v___x_1127_, 0, v___x_1142_);
v___x_1146_ = v___x_1127_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1148_, 1, v___x_1144_);
v___x_1146_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
v_a_1123_ = v___x_1146_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg___boxed(lean_object* v___x_1155_, lean_object* v_docsWithIntermediateWhitespace_1156_, lean_object* v_a_1157_){
_start:
{
lean_object* v_res_1158_; 
v_res_1158_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(v___x_1155_, v_docsWithIntermediateWhitespace_1156_, v_a_1157_);
lean_dec_ref(v_docsWithIntermediateWhitespace_1156_);
lean_dec(v___x_1155_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_retainedWhitespace(lean_object* v_docsWithIntermediateWhitespace_1164_){
_start:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1165_ = lean_array_get_size(v_docsWithIntermediateWhitespace_1164_);
v___x_1166_ = lean_unsigned_to_nat(0u);
v___x_1167_ = lean_nat_dec_eq(v___x_1165_, v___x_1166_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1168_; uint8_t v___x_1169_; 
v___x_1168_ = lean_unsigned_to_nat(1u);
v___x_1169_ = lean_nat_dec_eq(v___x_1165_, v___x_1168_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v_fst_1172_; lean_object* v___x_1173_; 
v___x_1170_ = ((lean_object*)(l_Lean_Fmt_Layouts_retainedWhitespace___closed__1));
v___x_1171_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(v___x_1165_, v_docsWithIntermediateWhitespace_1164_, v___x_1170_);
v_fst_1172_ = lean_ctor_get(v___x_1171_, 0);
lean_inc(v_fst_1172_);
lean_dec_ref(v___x_1171_);
v___x_1173_ = l_Lean_Fmt_TaggedDoc_combine(v_fst_1172_);
lean_dec(v_fst_1172_);
return v___x_1173_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1175_ = lean_array_get_borrowed(v___x_1174_, v_docsWithIntermediateWhitespace_1164_, v___x_1166_);
lean_inc(v___x_1175_);
return v___x_1175_;
}
}
else
{
lean_object* v___x_1176_; 
v___x_1176_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_1176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_retainedWhitespace___boxed(lean_object* v_docsWithIntermediateWhitespace_1177_){
_start:
{
lean_object* v_res_1178_; 
v_res_1178_ = l_Lean_Fmt_Layouts_retainedWhitespace(v_docsWithIntermediateWhitespace_1177_);
lean_dec_ref(v_docsWithIntermediateWhitespace_1177_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0(lean_object* v___x_1179_, lean_object* v_docsWithIntermediateWhitespace_1180_, lean_object* v_inst_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(v___x_1179_, v_docsWithIntermediateWhitespace_1180_, v_a_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___boxed(lean_object* v___x_1184_, lean_object* v_docsWithIntermediateWhitespace_1185_, lean_object* v_inst_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0(v___x_1184_, v_docsWithIntermediateWhitespace_1185_, v_inst_1186_, v_a_1187_);
lean_dec_ref(v_docsWithIntermediateWhitespace_1185_);
lean_dec(v___x_1184_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_unsafe__1___redArg(lean_object* v_v_1189_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_1189_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_unsafe__1(lean_object* v_00_u03c4_1191_, lean_object* v_v_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(lean_object* v_a_1194_, lean_object* v_x_1195_){
_start:
{
if (!lean_is_scalar(v_x_1195_))
{
lean_object* v_key_1197_; lean_object* v_value_1198_; lean_object* v_tail_1199_; size_t v_ptr_1200_; size_t v_ptr_1201_; uint8_t v___x_1202_; 
v_key_1197_ = lean_ctor_get(v_x_1195_, 0);
v_value_1198_ = lean_ctor_get(v_x_1195_, 1);
v_tail_1199_ = lean_ctor_get(v_x_1195_, 2);
v_ptr_1200_ = lean_ctor_get_usize(v_key_1197_, 1);
v_ptr_1201_ = lean_ctor_get_usize(v_a_1194_, 1);
v___x_1202_ = lean_usize_dec_eq(v_ptr_1200_, v_ptr_1201_);
if (v___x_1202_ == 0)
{
v_x_1195_ = v_tail_1199_;
goto _start;
}
else
{
lean_object* v___x_1204_; 
lean_inc(v_value_1198_);
v___x_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1204_, 0, v_value_1198_);
return v___x_1204_;
}
}
else
{
lean_object* v___x_1196_; 
v___x_1196_ = lean_box(0);
return v___x_1196_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg___boxed(lean_object* v_a_1205_, lean_object* v_x_1206_){
_start:
{
lean_object* v_res_1207_; 
v_res_1207_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(v_a_1205_, v_x_1206_);
lean_dec(v_x_1206_);
lean_dec_ref(v_a_1205_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(lean_object* v_m_1208_, lean_object* v_a_1209_){
_start:
{
lean_object* v_buckets_1210_; size_t v_ptr_1211_; lean_object* v___x_1212_; uint64_t v___x_1213_; uint64_t v___x_1214_; uint64_t v___x_1215_; uint64_t v_fold_1216_; uint64_t v___x_1217_; uint64_t v___x_1218_; uint64_t v___x_1219_; size_t v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; size_t v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
v_buckets_1210_ = lean_ctor_get(v_m_1208_, 1);
v_ptr_1211_ = lean_ctor_get_usize(v_a_1209_, 1);
v___x_1212_ = lean_array_get_size(v_buckets_1210_);
v___x_1213_ = lean_usize_to_uint64(v_ptr_1211_);
v___x_1214_ = 32ULL;
v___x_1215_ = lean_uint64_shift_right(v___x_1213_, v___x_1214_);
v_fold_1216_ = lean_uint64_xor(v___x_1213_, v___x_1215_);
v___x_1217_ = 16ULL;
v___x_1218_ = lean_uint64_shift_right(v_fold_1216_, v___x_1217_);
v___x_1219_ = lean_uint64_xor(v_fold_1216_, v___x_1218_);
v___x_1220_ = lean_uint64_to_usize(v___x_1219_);
v___x_1221_ = lean_usize_of_nat(v___x_1212_);
v___x_1222_ = ((size_t)1ULL);
v___x_1223_ = lean_usize_sub(v___x_1221_, v___x_1222_);
v___x_1224_ = lean_usize_land(v___x_1220_, v___x_1223_);
v___x_1225_ = lean_array_uget_borrowed(v_buckets_1210_, v___x_1224_);
v___x_1226_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(v_a_1209_, v___x_1225_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg___boxed(lean_object* v_m_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(v_m_1227_, v_a_1228_);
lean_dec_ref(v_a_1228_);
lean_dec_ref(v_m_1227_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(lean_object* v_a_1230_, lean_object* v_b_1231_, lean_object* v_x_1232_){
_start:
{
if (!lean_is_scalar(v_x_1232_))
{
lean_object* v_key_1233_; lean_object* v_value_1234_; lean_object* v_tail_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1249_; 
v_key_1233_ = lean_ctor_get(v_x_1232_, 0);
v_value_1234_ = lean_ctor_get(v_x_1232_, 1);
v_tail_1235_ = lean_ctor_get(v_x_1232_, 2);
v_isSharedCheck_1249_ = !lean_is_exclusive(v_x_1232_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1237_ = v_x_1232_;
v_isShared_1238_ = v_isSharedCheck_1249_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_tail_1235_);
lean_inc(v_value_1234_);
lean_inc(v_key_1233_);
lean_dec(v_x_1232_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1249_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
size_t v_ptr_1239_; size_t v_ptr_1240_; uint8_t v___x_1241_; 
v_ptr_1239_ = lean_ctor_get_usize(v_key_1233_, 1);
v_ptr_1240_ = lean_ctor_get_usize(v_a_1230_, 1);
v___x_1241_ = lean_usize_dec_eq(v_ptr_1239_, v_ptr_1240_);
if (v___x_1241_ == 0)
{
lean_object* v___x_1242_; lean_object* v___x_1244_; 
v___x_1242_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(v_a_1230_, v_b_1231_, v_tail_1235_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 2, v___x_1242_);
v___x_1244_ = v___x_1237_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_key_1233_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_value_1234_);
lean_ctor_set(v_reuseFailAlloc_1245_, 2, v___x_1242_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
else
{
lean_object* v___x_1247_; 
lean_dec(v_value_1234_);
lean_dec(v_key_1233_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 1, v_b_1231_);
lean_ctor_set(v___x_1237_, 0, v_a_1230_);
v___x_1247_ = v___x_1237_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_a_1230_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_b_1231_);
lean_ctor_set(v_reuseFailAlloc_1248_, 2, v_tail_1235_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
}
else
{
lean_dec(v_b_1231_);
lean_dec_ref(v_a_1230_);
return v_x_1232_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_1250_, lean_object* v_x_1251_){
_start:
{
if (!lean_is_scalar(v_x_1251_))
{
lean_object* v_key_1252_; lean_object* v_value_1253_; lean_object* v_tail_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1278_; 
v_key_1252_ = lean_ctor_get(v_x_1251_, 0);
v_value_1253_ = lean_ctor_get(v_x_1251_, 1);
v_tail_1254_ = lean_ctor_get(v_x_1251_, 2);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_x_1251_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1256_ = v_x_1251_;
v_isShared_1257_ = v_isSharedCheck_1278_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_tail_1254_);
lean_inc(v_value_1253_);
lean_inc(v_key_1252_);
lean_dec(v_x_1251_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1278_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
size_t v_ptr_1258_; lean_object* v___x_1259_; uint64_t v___x_1260_; uint64_t v___x_1261_; uint64_t v___x_1262_; uint64_t v_fold_1263_; uint64_t v___x_1264_; uint64_t v___x_1265_; uint64_t v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; size_t v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1274_; 
v_ptr_1258_ = lean_ctor_get_usize(v_key_1252_, 1);
v___x_1259_ = lean_array_get_size(v_x_1250_);
v___x_1260_ = lean_usize_to_uint64(v_ptr_1258_);
v___x_1261_ = 32ULL;
v___x_1262_ = lean_uint64_shift_right(v___x_1260_, v___x_1261_);
v_fold_1263_ = lean_uint64_xor(v___x_1260_, v___x_1262_);
v___x_1264_ = 16ULL;
v___x_1265_ = lean_uint64_shift_right(v_fold_1263_, v___x_1264_);
v___x_1266_ = lean_uint64_xor(v_fold_1263_, v___x_1265_);
v___x_1267_ = lean_uint64_to_usize(v___x_1266_);
v___x_1268_ = lean_usize_of_nat(v___x_1259_);
v___x_1269_ = ((size_t)1ULL);
v___x_1270_ = lean_usize_sub(v___x_1268_, v___x_1269_);
v___x_1271_ = lean_usize_land(v___x_1267_, v___x_1270_);
v___x_1272_ = lean_array_uget_borrowed(v_x_1250_, v___x_1271_);
lean_inc(v___x_1272_);
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 2, v___x_1272_);
v___x_1274_ = v___x_1256_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_key_1252_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_value_1253_);
lean_ctor_set(v_reuseFailAlloc_1277_, 2, v___x_1272_);
v___x_1274_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
lean_object* v___x_1275_; 
v___x_1275_ = lean_array_uset(v_x_1250_, v___x_1271_, v___x_1274_);
v_x_1250_ = v___x_1275_;
v_x_1251_ = v_tail_1254_;
goto _start;
}
}
}
else
{
return v_x_1250_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(lean_object* v_i_1279_, lean_object* v_source_1280_, lean_object* v_target_1281_){
_start:
{
lean_object* v___x_1282_; uint8_t v___x_1283_; 
v___x_1282_ = lean_array_get_size(v_source_1280_);
v___x_1283_ = lean_nat_dec_lt(v_i_1279_, v___x_1282_);
if (v___x_1283_ == 0)
{
lean_dec_ref(v_source_1280_);
lean_dec(v_i_1279_);
return v_target_1281_;
}
else
{
lean_object* v_xs_1284_; lean_object* v_es_1285_; lean_object* v___x_1286_; lean_object* v_source_1287_; lean_object* v_target_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v_xs_1284_ = lean_ensure_exclusive_array(v_source_1280_);
v_es_1285_ = lean_array_fget_borrowed(v_xs_1284_, v_i_1279_);
v___x_1286_ = lean_box(0);
v_source_1287_ = lean_array_fset_exclusive_no_dec(v_xs_1284_, v_i_1279_, v___x_1286_);
v_target_1288_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(v_target_1281_, v_es_1285_);
v___x_1289_ = lean_unsigned_to_nat(1u);
v___x_1290_ = lean_nat_add(v_i_1279_, v___x_1289_);
lean_dec(v_i_1279_);
v_i_1279_ = v___x_1290_;
v_source_1280_ = v_source_1287_;
v_target_1281_ = v_target_1288_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(lean_object* v_data_1292_){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v_nbuckets_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1293_ = lean_array_get_size(v_data_1292_);
v___x_1294_ = lean_unsigned_to_nat(2u);
v_nbuckets_1295_ = lean_nat_mul(v___x_1293_, v___x_1294_);
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = lean_box(0);
v___x_1298_ = lean_mk_array(v_nbuckets_1295_, v___x_1297_);
v___x_1299_ = lean_array_propagate_mark(v_data_1292_, v___x_1298_);
v___x_1300_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(v___x_1296_, v_data_1292_, v___x_1299_);
return v___x_1300_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(lean_object* v_a_1301_, lean_object* v_x_1302_){
_start:
{
if (!lean_is_scalar(v_x_1302_))
{
lean_object* v_key_1304_; lean_object* v_tail_1305_; size_t v_ptr_1306_; size_t v_ptr_1307_; uint8_t v___x_1308_; 
v_key_1304_ = lean_ctor_get(v_x_1302_, 0);
v_tail_1305_ = lean_ctor_get(v_x_1302_, 2);
v_ptr_1306_ = lean_ctor_get_usize(v_key_1304_, 1);
v_ptr_1307_ = lean_ctor_get_usize(v_a_1301_, 1);
v___x_1308_ = lean_usize_dec_eq(v_ptr_1306_, v_ptr_1307_);
if (v___x_1308_ == 0)
{
v_x_1302_ = v_tail_1305_;
goto _start;
}
else
{
return v___x_1308_;
}
}
else
{
uint8_t v___x_1303_; 
v___x_1303_ = 0;
return v___x_1303_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg___boxed(lean_object* v_a_1310_, lean_object* v_x_1311_){
_start:
{
uint8_t v_res_1312_; lean_object* v_r_1313_; 
v_res_1312_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(v_a_1310_, v_x_1311_);
lean_dec(v_x_1311_);
lean_dec_ref(v_a_1310_);
v_r_1313_ = lean_box(v_res_1312_);
return v_r_1313_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(lean_object* v_m_1314_, lean_object* v_a_1315_, lean_object* v_b_1316_){
_start:
{
lean_object* v_size_1317_; lean_object* v_buckets_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1362_; 
v_size_1317_ = lean_ctor_get(v_m_1314_, 0);
v_buckets_1318_ = lean_ctor_get(v_m_1314_, 1);
v_isSharedCheck_1362_ = !lean_is_exclusive(v_m_1314_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1320_ = v_m_1314_;
v_isShared_1321_ = v_isSharedCheck_1362_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_buckets_1318_);
lean_inc(v_size_1317_);
lean_dec(v_m_1314_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1362_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
size_t v_ptr_1322_; lean_object* v___x_1323_; uint64_t v___x_1324_; uint64_t v___x_1325_; uint64_t v___x_1326_; uint64_t v_fold_1327_; uint64_t v___x_1328_; uint64_t v___x_1329_; uint64_t v___x_1330_; size_t v___x_1331_; size_t v___x_1332_; size_t v___x_1333_; size_t v___x_1334_; size_t v___x_1335_; lean_object* v_bkt_1336_; uint8_t v___x_1337_; 
v_ptr_1322_ = lean_ctor_get_usize(v_a_1315_, 1);
v___x_1323_ = lean_array_get_size(v_buckets_1318_);
v___x_1324_ = lean_usize_to_uint64(v_ptr_1322_);
v___x_1325_ = 32ULL;
v___x_1326_ = lean_uint64_shift_right(v___x_1324_, v___x_1325_);
v_fold_1327_ = lean_uint64_xor(v___x_1324_, v___x_1326_);
v___x_1328_ = 16ULL;
v___x_1329_ = lean_uint64_shift_right(v_fold_1327_, v___x_1328_);
v___x_1330_ = lean_uint64_xor(v_fold_1327_, v___x_1329_);
v___x_1331_ = lean_uint64_to_usize(v___x_1330_);
v___x_1332_ = lean_usize_of_nat(v___x_1323_);
v___x_1333_ = ((size_t)1ULL);
v___x_1334_ = lean_usize_sub(v___x_1332_, v___x_1333_);
v___x_1335_ = lean_usize_land(v___x_1331_, v___x_1334_);
v_bkt_1336_ = lean_array_uget_borrowed(v_buckets_1318_, v___x_1335_);
v___x_1337_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(v_a_1315_, v_bkt_1336_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v_size_x27_1339_; lean_object* v___x_1340_; lean_object* v_buckets_x27_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; uint8_t v___x_1347_; 
v___x_1338_ = lean_unsigned_to_nat(1u);
v_size_x27_1339_ = lean_nat_add(v_size_1317_, v___x_1338_);
lean_dec(v_size_1317_);
lean_inc(v_bkt_1336_);
v___x_1340_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1340_, 0, v_a_1315_);
lean_ctor_set(v___x_1340_, 1, v_b_1316_);
lean_ctor_set(v___x_1340_, 2, v_bkt_1336_);
v_buckets_x27_1341_ = lean_array_uset(v_buckets_1318_, v___x_1335_, v___x_1340_);
v___x_1342_ = lean_unsigned_to_nat(4u);
v___x_1343_ = lean_nat_mul(v_size_x27_1339_, v___x_1342_);
v___x_1344_ = lean_unsigned_to_nat(3u);
v___x_1345_ = lean_nat_div(v___x_1343_, v___x_1344_);
lean_dec(v___x_1343_);
v___x_1346_ = lean_array_get_size(v_buckets_x27_1341_);
v___x_1347_ = lean_nat_dec_le(v___x_1345_, v___x_1346_);
lean_dec(v___x_1345_);
if (v___x_1347_ == 0)
{
lean_object* v_val_1348_; lean_object* v___x_1350_; 
v_val_1348_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(v_buckets_x27_1341_);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 1, v_val_1348_);
lean_ctor_set(v___x_1320_, 0, v_size_x27_1339_);
v___x_1350_ = v___x_1320_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v_size_x27_1339_);
lean_ctor_set(v_reuseFailAlloc_1351_, 1, v_val_1348_);
v___x_1350_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
return v___x_1350_;
}
}
else
{
lean_object* v___x_1353_; 
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 1, v_buckets_x27_1341_);
lean_ctor_set(v___x_1320_, 0, v_size_x27_1339_);
v___x_1353_ = v___x_1320_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_size_x27_1339_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_buckets_x27_1341_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
else
{
lean_object* v___x_1355_; lean_object* v_buckets_x27_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1360_; 
lean_inc(v_bkt_1336_);
v___x_1355_ = lean_box(0);
v_buckets_x27_1356_ = lean_array_uset(v_buckets_1318_, v___x_1335_, v___x_1355_);
v___x_1357_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(v_a_1315_, v_b_1316_, v_bkt_1336_);
v___x_1358_ = lean_array_uset(v_buckets_x27_1356_, v___x_1335_, v___x_1357_);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 1, v___x_1358_);
v___x_1360_ = v___x_1320_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_size_1317_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v___x_1358_);
v___x_1360_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
return v___x_1360_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(lean_object* v_a_1363_, lean_object* v_a_1364_){
_start:
{
lean_object* v___y_1366_; 
switch(lean_obj_tag(v_a_1363_))
{
case 1:
{
lean_dec_ref_known(v_a_1363_, 2);
v___y_1366_ = v_a_1364_;
goto v___jp_1365_;
}
case 2:
{
lean_dec_ref_known(v_a_1363_, 2);
v___y_1366_ = v_a_1364_;
goto v___jp_1365_;
}
case 3:
{
lean_object* v_id_1370_; lean_object* v_d_1371_; lean_object* v___x_1372_; uint8_t v___x_1373_; 
v_id_1370_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_id_1370_);
v_d_1371_ = lean_ctor_get(v_a_1363_, 2);
lean_inc(v_d_1371_);
lean_dec_ref_known(v_a_1363_, 3);
v___x_1372_ = l_Lean_Fmt_multiLineRawTagId;
v___x_1373_ = lean_nat_dec_eq(v_id_1370_, v___x_1372_);
lean_dec(v_id_1370_);
if (v___x_1373_ == 0)
{
lean_object* v___x_1374_; 
v___x_1374_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1371_, v_a_1364_);
return v___x_1374_;
}
else
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
lean_dec(v_d_1371_);
v___x_1375_ = lean_box(v___x_1373_);
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
lean_ctor_set(v___x_1376_, 1, v_a_1364_);
return v___x_1376_;
}
}
case 4:
{
lean_object* v_d_1377_; lean_object* v___x_1378_; 
v_d_1377_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_d_1377_);
lean_dec_ref_known(v_a_1363_, 2);
v___x_1378_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1377_, v_a_1364_);
return v___x_1378_;
}
case 5:
{
lean_object* v_d_1379_; lean_object* v___x_1380_; 
v_d_1379_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_d_1379_);
lean_dec_ref_known(v_a_1363_, 2);
v___x_1380_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1379_, v_a_1364_);
return v___x_1380_;
}
case 6:
{
lean_object* v_d_1381_; lean_object* v___x_1382_; 
v_d_1381_ = lean_ctor_get(v_a_1363_, 2);
lean_inc(v_d_1381_);
lean_dec_ref_known(v_a_1363_, 3);
v___x_1382_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1381_, v_a_1364_);
return v___x_1382_;
}
case 7:
{
uint8_t v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
lean_dec_ref_known(v_a_1363_, 2);
v___x_1383_ = 1;
v___x_1384_ = lean_box(v___x_1383_);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
lean_ctor_set(v___x_1385_, 1, v_a_1364_);
return v___x_1385_;
}
case 8:
{
lean_object* v_d_1386_; lean_object* v___x_1387_; 
v_d_1386_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_d_1386_);
lean_dec_ref_known(v_a_1363_, 2);
v___x_1387_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1386_, v_a_1364_);
return v___x_1387_;
}
case 9:
{
lean_object* v_d_1388_; lean_object* v___x_1389_; 
v_d_1388_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_d_1388_);
lean_dec_ref_known(v_a_1363_, 2);
v___x_1389_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1388_, v_a_1364_);
return v___x_1389_;
}
case 10:
{
lean_object* v_d_1390_; lean_object* v___x_1391_; 
v_d_1390_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_d_1390_);
lean_dec_ref_known(v_a_1363_, 2);
v___x_1391_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1390_, v_a_1364_);
return v___x_1391_;
}
case 11:
{
lean_object* v_d_1392_; lean_object* v___x_1393_; 
v_d_1392_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_d_1392_);
lean_dec_ref_known(v_a_1363_, 2);
v___x_1393_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1392_, v_a_1364_);
return v___x_1393_;
}
case 12:
{
lean_object* v_d_1394_; lean_object* v___x_1395_; 
v_d_1394_ = lean_ctor_get(v_a_1363_, 2);
lean_inc(v_d_1394_);
lean_dec_ref_known(v_a_1363_, 3);
v___x_1395_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1394_, v_a_1364_);
return v___x_1395_;
}
case 13:
{
lean_object* v_d_1396_; lean_object* v___x_1397_; 
v_d_1396_ = lean_ctor_get(v_a_1363_, 2);
lean_inc(v_d_1396_);
lean_dec_ref_known(v_a_1363_, 3);
v___x_1397_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1396_, v_a_1364_);
return v___x_1397_;
}
case 14:
{
lean_object* v_a_1398_; lean_object* v_b_1399_; lean_object* v___x_1400_; lean_object* v_fst_1401_; lean_object* v_snd_1402_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
v_a_1398_ = lean_ctor_get(v_a_1363_, 1);
lean_inc(v_a_1398_);
v_b_1399_ = lean_ctor_get(v_a_1363_, 2);
lean_inc(v_b_1399_);
lean_dec_ref_known(v_a_1363_, 3);
v___x_1400_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_a_1398_, v_a_1364_);
v_fst_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_fst_1401_);
v_snd_1402_ = lean_ctor_get(v___x_1400_, 1);
lean_inc(v_snd_1402_);
lean_dec_ref(v___x_1400_);
v___x_1403_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_b_1399_, v_snd_1402_);
v___x_1404_ = lean_unbox(v_fst_1401_);
if (v___x_1404_ == 0)
{
lean_object* v_snd_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1412_; 
v_snd_1405_ = lean_ctor_get(v___x_1403_, 1);
v_isSharedCheck_1412_ = !lean_is_exclusive(v___x_1403_);
if (v_isSharedCheck_1412_ == 0)
{
lean_object* v_unused_1413_; 
v_unused_1413_ = lean_ctor_get(v___x_1403_, 0);
lean_dec(v_unused_1413_);
v___x_1407_ = v___x_1403_;
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_snd_1405_);
lean_dec(v___x_1403_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v_fst_1401_);
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_fst_1401_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v_snd_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
else
{
lean_dec(v_fst_1401_);
return v___x_1403_;
}
}
default: 
{
uint8_t v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_dec(v_a_1363_);
v___x_1414_ = 0;
v___x_1415_ = lean_box(v___x_1414_);
v___x_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
lean_ctor_set(v___x_1416_, 1, v_a_1364_);
return v___x_1416_;
}
}
v___jp_1365_:
{
uint8_t v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1367_ = 0;
v___x_1368_ = lean_box(v___x_1367_);
v___x_1369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
lean_ctor_set(v___x_1369_, 1, v___y_1366_);
return v___x_1369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(lean_object* v_v_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v_cacheKey_1419_; lean_object* v___x_1420_; 
lean_inc(v_v_1417_);
v_cacheKey_1419_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_1417_);
v___x_1420_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(v_a_1418_, v_cacheKey_1419_);
if (lean_obj_tag(v___x_1420_) == 1)
{
lean_object* v_val_1421_; lean_object* v___x_1422_; 
lean_dec_ref(v_cacheKey_1419_);
lean_dec(v_v_1417_);
v_val_1421_ = lean_ctor_get(v___x_1420_, 0);
lean_inc(v_val_1421_);
lean_dec_ref_known(v___x_1420_, 1);
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v_val_1421_);
lean_ctor_set(v___x_1422_, 1, v_a_1418_);
return v___x_1422_;
}
else
{
lean_object* v___x_1423_; lean_object* v_fst_1424_; lean_object* v_snd_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1433_; 
lean_dec(v___x_1420_);
v___x_1423_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(v_v_1417_, v_a_1418_);
v_fst_1424_ = lean_ctor_get(v___x_1423_, 0);
v_snd_1425_ = lean_ctor_get(v___x_1423_, 1);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1423_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1427_ = v___x_1423_;
v_isShared_1428_ = v_isSharedCheck_1433_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_snd_1425_);
lean_inc(v_fst_1424_);
lean_dec(v___x_1423_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1433_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1429_; lean_object* v___x_1431_; 
lean_inc(v_fst_1424_);
v___x_1429_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(v_snd_1425_, v_cacheKey_1419_, v_fst_1424_);
if (v_isShared_1428_ == 0)
{
lean_ctor_set(v___x_1427_, 1, v___x_1429_);
v___x_1431_ = v___x_1427_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_fst_1424_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go(lean_object* v_00_u03c4_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_){
_start:
{
lean_object* v___x_1437_; 
v___x_1437_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(v_a_1435_, v_a_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized(lean_object* v_00_u03c4_1438_, lean_object* v_v_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_v_1439_, v_a_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0(lean_object* v_00_u03c4_1442_, lean_object* v_00_u03b2_1443_, lean_object* v_m_1444_, lean_object* v_a_1445_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(v_m_1444_, v_a_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___boxed(lean_object* v_00_u03c4_1447_, lean_object* v_00_u03b2_1448_, lean_object* v_m_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0(v_00_u03c4_1447_, v_00_u03b2_1448_, v_m_1449_, v_a_1450_);
lean_dec_ref(v_a_1450_);
lean_dec_ref(v_m_1449_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1(lean_object* v_00_u03c4_1452_, lean_object* v_00_u03b2_1453_, lean_object* v_m_1454_, lean_object* v_a_1455_, lean_object* v_b_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(v_m_1454_, v_a_1455_, v_b_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1(lean_object* v_00_u03c4_1458_, lean_object* v_00_u03b2_1459_, lean_object* v_a_1460_, lean_object* v_x_1461_){
_start:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(v_a_1460_, v_x_1461_);
return v___x_1462_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___boxed(lean_object* v_00_u03c4_1463_, lean_object* v_00_u03b2_1464_, lean_object* v_a_1465_, lean_object* v_x_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1(v_00_u03c4_1463_, v_00_u03b2_1464_, v_a_1465_, v_x_1466_);
lean_dec(v_x_1466_);
lean_dec_ref(v_a_1465_);
return v_res_1467_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3(lean_object* v_00_u03c4_1468_, lean_object* v_00_u03b2_1469_, lean_object* v_a_1470_, lean_object* v_x_1471_){
_start:
{
uint8_t v___x_1472_; 
v___x_1472_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(v_a_1470_, v_x_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___boxed(lean_object* v_00_u03c4_1473_, lean_object* v_00_u03b2_1474_, lean_object* v_a_1475_, lean_object* v_x_1476_){
_start:
{
uint8_t v_res_1477_; lean_object* v_r_1478_; 
v_res_1477_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3(v_00_u03c4_1473_, v_00_u03b2_1474_, v_a_1475_, v_x_1476_);
lean_dec(v_x_1476_);
lean_dec_ref(v_a_1475_);
v_r_1478_ = lean_box(v_res_1477_);
return v_r_1478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4(lean_object* v_00_u03c4_1479_, lean_object* v_00_u03b2_1480_, lean_object* v_data_1481_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(v_data_1481_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5(lean_object* v_00_u03c4_1483_, lean_object* v_00_u03b2_1484_, lean_object* v_a_1485_, lean_object* v_b_1486_, lean_object* v_x_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(v_a_1485_, v_b_1486_, v_x_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5(lean_object* v_00_u03c4_1489_, lean_object* v_00_u03b2_1490_, lean_object* v_i_1491_, lean_object* v_source_1492_, lean_object* v_target_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(v_i_1491_, v_source_1492_, v_target_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03c4_1495_, lean_object* v_00_u03b2_1496_, lean_object* v_x_1497_, lean_object* v_x_1498_){
_start:
{
lean_object* v___x_1499_; 
v___x_1499_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(v_x_1497_, v_x_1498_);
return v___x_1499_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__0(void){
_start:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1500_ = lean_box(0);
v___x_1501_ = lean_unsigned_to_nat(16u);
v___x_1502_ = lean_mk_array(v___x_1501_, v___x_1500_);
return v___x_1502_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__1(void){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1503_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___redArg___closed__0, &l_Lean_Fmt_Layouts_isAligned___redArg___closed__0_once, _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__0);
v___x_1504_ = lean_unsigned_to_nat(0u);
v___x_1505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1504_);
lean_ctor_set(v___x_1505_, 1, v___x_1503_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___redArg(lean_object* v_v_1506_){
_start:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v_fst_1509_; 
v___x_1507_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___redArg___closed__1, &l_Lean_Fmt_Layouts_isAligned___redArg___closed__1_once, _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__1);
v___x_1508_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_v_1506_, v___x_1507_);
v_fst_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_fst_1509_);
lean_dec_ref(v___x_1508_);
return v_fst_1509_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_isAligned(lean_object* v_00_u03c4_1510_, lean_object* v_inst_1511_, lean_object* v_inst_1512_, lean_object* v_v_1513_){
_start:
{
lean_object* v___x_1514_; uint8_t v___x_1515_; 
v___x_1514_ = l_Lean_Fmt_Layouts_isAligned___redArg(v_v_1513_);
v___x_1515_ = lean_unbox(v___x_1514_);
lean_dec(v___x_1514_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___boxed(lean_object* v_00_u03c4_1516_, lean_object* v_inst_1517_, lean_object* v_inst_1518_, lean_object* v_v_1519_){
_start:
{
uint8_t v_res_1520_; lean_object* v_r_1521_; 
v_res_1520_ = l_Lean_Fmt_Layouts_isAligned(v_00_u03c4_1516_, v_inst_1517_, v_inst_1518_, v_v_1519_);
lean_dec_ref(v_inst_1518_);
lean_dec_ref(v_inst_1517_);
v_r_1521_ = lean_box(v_res_1520_);
return v_r_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl(uint8_t v_x_1522_){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = lean_box(v_x_1522_);
v___x_1524_ = lean_obj_tag_nat(v___x_1523_);
lean_dec(v___x_1523_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl___boxed(lean_object* v_x_1525_){
_start:
{
uint8_t v_x_4__boxed_1526_; lean_object* v_res_1527_; 
v_x_4__boxed_1526_ = lean_unbox(v_x_1525_);
v_res_1527_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl(v_x_4__boxed_1526_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg(lean_object* v_k_1528_){
_start:
{
lean_inc(v_k_1528_);
return v_k_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg___boxed(lean_object* v_k_1529_){
_start:
{
lean_object* v_res_1530_; 
v_res_1530_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg(v_k_1529_);
lean_dec(v_k_1529_);
return v_res_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim(lean_object* v_motive_1531_, lean_object* v_ctorIdx_1532_, uint8_t v_t_1533_, lean_object* v_h_1534_, lean_object* v_k_1535_){
_start:
{
lean_inc(v_k_1535_);
return v_k_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___boxed(lean_object* v_motive_1536_, lean_object* v_ctorIdx_1537_, lean_object* v_t_1538_, lean_object* v_h_1539_, lean_object* v_k_1540_){
_start:
{
uint8_t v_t_boxed_1541_; lean_object* v_res_1542_; 
v_t_boxed_1541_ = lean_unbox(v_t_1538_);
v_res_1542_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim(v_motive_1536_, v_ctorIdx_1537_, v_t_boxed_1541_, v_h_1539_, v_k_1540_);
lean_dec(v_k_1540_);
lean_dec(v_ctorIdx_1537_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg(lean_object* v_withoutSpacing_1543_){
_start:
{
lean_inc(v_withoutSpacing_1543_);
return v_withoutSpacing_1543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg___boxed(lean_object* v_withoutSpacing_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg(v_withoutSpacing_1544_);
lean_dec(v_withoutSpacing_1544_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim(lean_object* v_motive_1546_, uint8_t v_t_1547_, lean_object* v_h_1548_, lean_object* v_withoutSpacing_1549_){
_start:
{
lean_inc(v_withoutSpacing_1549_);
return v_withoutSpacing_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___boxed(lean_object* v_motive_1550_, lean_object* v_t_1551_, lean_object* v_h_1552_, lean_object* v_withoutSpacing_1553_){
_start:
{
uint8_t v_t_boxed_1554_; lean_object* v_res_1555_; 
v_t_boxed_1554_ = lean_unbox(v_t_1551_);
v_res_1555_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim(v_motive_1550_, v_t_boxed_1554_, v_h_1552_, v_withoutSpacing_1553_);
lean_dec(v_withoutSpacing_1553_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg(lean_object* v_withoutSpacingIfAtomic_1556_){
_start:
{
lean_inc(v_withoutSpacingIfAtomic_1556_);
return v_withoutSpacingIfAtomic_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg___boxed(lean_object* v_withoutSpacingIfAtomic_1557_){
_start:
{
lean_object* v_res_1558_; 
v_res_1558_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg(v_withoutSpacingIfAtomic_1557_);
lean_dec(v_withoutSpacingIfAtomic_1557_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim(lean_object* v_motive_1559_, uint8_t v_t_1560_, lean_object* v_h_1561_, lean_object* v_withoutSpacingIfAtomic_1562_){
_start:
{
lean_inc(v_withoutSpacingIfAtomic_1562_);
return v_withoutSpacingIfAtomic_1562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___boxed(lean_object* v_motive_1563_, lean_object* v_t_1564_, lean_object* v_h_1565_, lean_object* v_withoutSpacingIfAtomic_1566_){
_start:
{
uint8_t v_t_boxed_1567_; lean_object* v_res_1568_; 
v_t_boxed_1567_ = lean_unbox(v_t_1564_);
v_res_1568_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim(v_motive_1563_, v_t_boxed_1567_, v_h_1565_, v_withoutSpacingIfAtomic_1566_);
lean_dec(v_withoutSpacingIfAtomic_1566_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg(lean_object* v_withSpacing_1569_){
_start:
{
lean_inc(v_withSpacing_1569_);
return v_withSpacing_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg___boxed(lean_object* v_withSpacing_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg(v_withSpacing_1570_);
lean_dec(v_withSpacing_1570_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim(lean_object* v_motive_1572_, uint8_t v_t_1573_, lean_object* v_h_1574_, lean_object* v_withSpacing_1575_){
_start:
{
lean_inc(v_withSpacing_1575_);
return v_withSpacing_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___boxed(lean_object* v_motive_1576_, lean_object* v_t_1577_, lean_object* v_h_1578_, lean_object* v_withSpacing_1579_){
_start:
{
uint8_t v_t_boxed_1580_; lean_object* v_res_1581_; 
v_t_boxed_1580_ = lean_unbox(v_t_1577_);
v_res_1581_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim(v_motive_1576_, v_t_boxed_1580_, v_h_1578_, v_withSpacing_1579_);
lean_dec(v_withSpacing_1579_);
return v_res_1581_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1582_ = lean_box(0);
v___x_1583_ = lean_unsigned_to_nat(16u);
v___x_1584_ = lean_mk_array(v___x_1583_, v___x_1582_);
return v___x_1584_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1585_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0, &l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0_once, _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0);
v___x_1586_ = lean_unsigned_to_nat(0u);
v___x_1587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___x_1586_);
lean_ctor_set(v___x_1587_, 1, v___x_1585_);
return v___x_1587_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(lean_object* v_v_1588_){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v_fst_1591_; uint8_t v___x_1592_; 
v___x_1589_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1, &l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1_once, _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1);
v___x_1590_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_v_1588_, v___x_1589_);
v_fst_1591_ = lean_ctor_get(v___x_1590_, 0);
lean_inc(v_fst_1591_);
lean_dec_ref(v___x_1590_);
v___x_1592_ = lean_unbox(v_fst_1591_);
lean_dec(v_fst_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___boxed(lean_object* v_v_1593_){
_start:
{
uint8_t v_res_1594_; lean_object* v_r_1595_; 
v_res_1594_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_v_1593_);
v_r_1595_ = lean_box(v_res_1594_);
return v_r_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object* v_prefixOperatorTk_1596_, lean_object* v_operand_1597_, uint8_t v_format_1598_){
_start:
{
uint8_t v___x_1599_; lean_object* v___y_1601_; 
v___x_1599_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_prefixOperatorTk_1596_);
if (v___x_1599_ == 0)
{
if (v_format_1598_ == 0)
{
goto v___jp_1605_;
}
else
{
if (v_format_1598_ == 1)
{
uint8_t v___x_1621_; 
v___x_1621_ = l_Lean_Fmt_TaggedDoc_isAtomic(v_operand_1597_);
if (v___x_1621_ == 0)
{
uint8_t v___x_1622_; 
lean_inc_ref(v_operand_1597_);
v___x_1622_ = l_Lean_Fmt_TaggedDoc_isSelfDelimited(v_operand_1597_);
if (v___x_1622_ == 0)
{
goto v___jp_1612_;
}
else
{
goto v___jp_1619_;
}
}
else
{
goto v___jp_1619_;
}
}
else
{
goto v___jp_1612_;
}
}
}
else
{
lean_dec_ref(v_prefixOperatorTk_1596_);
return v_operand_1597_;
}
v___jp_1600_:
{
lean_object* v_doc_1602_; uint8_t v___x_1603_; 
v_doc_1602_ = lean_ctor_get(v_operand_1597_, 0);
lean_inc(v_doc_1602_);
lean_dec_ref(v_operand_1597_);
v___x_1603_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_1602_);
if (v___x_1603_ == 0)
{
return v___y_1601_;
}
else
{
lean_object* v_doc_1604_; 
v_doc_1604_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___y_1601_, v___x_1599_);
return v_doc_1604_;
}
}
v___jp_1605_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1606_ = lean_unsigned_to_nat(2u);
v___x_1607_ = lean_mk_empty_array_with_capacity(v___x_1606_);
v___x_1608_ = lean_array_push(v___x_1607_, v_prefixOperatorTk_1596_);
lean_inc_ref(v_operand_1597_);
v___x_1609_ = lean_array_push(v___x_1608_, v_operand_1597_);
v___x_1610_ = l_Lean_Fmt_Layouts_atomic(v___x_1609_);
lean_dec_ref(v___x_1609_);
v___x_1611_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1610_);
v___y_1601_ = v___x_1611_;
goto v___jp_1600_;
}
v___jp_1612_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1613_ = lean_unsigned_to_nat(2u);
v___x_1614_ = lean_mk_empty_array_with_capacity(v___x_1613_);
v___x_1615_ = lean_array_push(v___x_1614_, v_prefixOperatorTk_1596_);
lean_inc_ref(v_operand_1597_);
v___x_1616_ = lean_array_push(v___x_1615_, v_operand_1597_);
v___x_1617_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_1616_);
lean_dec_ref(v___x_1616_);
v___x_1618_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1617_);
v___y_1601_ = v___x_1618_;
goto v___jp_1600_;
}
v___jp_1619_:
{
uint8_t v___x_1620_; 
lean_inc_ref(v_operand_1597_);
v___x_1620_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_operand_1597_);
if (v___x_1620_ == 0)
{
goto v___jp_1605_;
}
else
{
goto v___jp_1612_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_prefixOperator___boxed(lean_object* v_prefixOperatorTk_1623_, lean_object* v_operand_1624_, lean_object* v_format_1625_){
_start:
{
uint8_t v_format_boxed_1626_; lean_object* v_res_1627_; 
v_format_boxed_1626_ = lean_unbox(v_format_1625_);
v_res_1627_ = l_Lean_Fmt_Layouts_prefixOperator(v_prefixOperatorTk_1623_, v_operand_1624_, v_format_boxed_1626_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl(uint8_t v_x_1628_){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1629_ = lean_box(v_x_1628_);
v___x_1630_ = lean_obj_tag_nat(v___x_1629_);
lean_dec(v___x_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl___boxed(lean_object* v_x_1631_){
_start:
{
uint8_t v_x_4__boxed_1632_; lean_object* v_res_1633_; 
v_x_4__boxed_1632_ = lean_unbox(v_x_1631_);
v_res_1633_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl(v_x_4__boxed_1632_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg(lean_object* v_k_1634_){
_start:
{
lean_inc(v_k_1634_);
return v_k_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg___boxed(lean_object* v_k_1635_){
_start:
{
lean_object* v_res_1636_; 
v_res_1636_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg(v_k_1635_);
lean_dec(v_k_1635_);
return v_res_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim(lean_object* v_motive_1637_, lean_object* v_ctorIdx_1638_, uint8_t v_t_1639_, lean_object* v_h_1640_, lean_object* v_k_1641_){
_start:
{
lean_inc(v_k_1641_);
return v_k_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___boxed(lean_object* v_motive_1642_, lean_object* v_ctorIdx_1643_, lean_object* v_t_1644_, lean_object* v_h_1645_, lean_object* v_k_1646_){
_start:
{
uint8_t v_t_boxed_1647_; lean_object* v_res_1648_; 
v_t_boxed_1647_ = lean_unbox(v_t_1644_);
v_res_1648_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim(v_motive_1642_, v_ctorIdx_1643_, v_t_boxed_1647_, v_h_1645_, v_k_1646_);
lean_dec(v_k_1646_);
lean_dec(v_ctorIdx_1643_);
return v_res_1648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg(lean_object* v_withoutSpacing_1649_){
_start:
{
lean_inc(v_withoutSpacing_1649_);
return v_withoutSpacing_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg___boxed(lean_object* v_withoutSpacing_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg(v_withoutSpacing_1650_);
lean_dec(v_withoutSpacing_1650_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim(lean_object* v_motive_1652_, uint8_t v_t_1653_, lean_object* v_h_1654_, lean_object* v_withoutSpacing_1655_){
_start:
{
lean_inc(v_withoutSpacing_1655_);
return v_withoutSpacing_1655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___boxed(lean_object* v_motive_1656_, lean_object* v_t_1657_, lean_object* v_h_1658_, lean_object* v_withoutSpacing_1659_){
_start:
{
uint8_t v_t_boxed_1660_; lean_object* v_res_1661_; 
v_t_boxed_1660_ = lean_unbox(v_t_1657_);
v_res_1661_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim(v_motive_1656_, v_t_boxed_1660_, v_h_1658_, v_withoutSpacing_1659_);
lean_dec(v_withoutSpacing_1659_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg(lean_object* v_withSpacing_1662_){
_start:
{
lean_inc(v_withSpacing_1662_);
return v_withSpacing_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg___boxed(lean_object* v_withSpacing_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg(v_withSpacing_1663_);
lean_dec(v_withSpacing_1663_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim(lean_object* v_motive_1665_, uint8_t v_t_1666_, lean_object* v_h_1667_, lean_object* v_withSpacing_1668_){
_start:
{
lean_inc(v_withSpacing_1668_);
return v_withSpacing_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___boxed(lean_object* v_motive_1669_, lean_object* v_t_1670_, lean_object* v_h_1671_, lean_object* v_withSpacing_1672_){
_start:
{
uint8_t v_t_boxed_1673_; lean_object* v_res_1674_; 
v_t_boxed_1673_ = lean_unbox(v_t_1670_);
v_res_1674_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim(v_motive_1669_, v_t_boxed_1673_, v_h_1671_, v_withSpacing_1672_);
lean_dec(v_withSpacing_1672_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_postfixOperator(lean_object* v_operand_1675_, lean_object* v_postfixOperatorTk_1676_, uint8_t v_format_1677_){
_start:
{
uint8_t v___x_1678_; 
v___x_1678_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_postfixOperatorTk_1676_);
if (v___x_1678_ == 0)
{
if (v_format_1677_ == 1)
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1679_ = lean_unsigned_to_nat(2u);
v___x_1680_ = lean_mk_empty_array_with_capacity(v___x_1679_);
v___x_1681_ = lean_array_push(v___x_1680_, v_operand_1675_);
v___x_1682_ = lean_array_push(v___x_1681_, v_postfixOperatorTk_1676_);
v___x_1683_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_1682_);
lean_dec_ref(v___x_1682_);
v___x_1684_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1683_);
return v___x_1684_;
}
else
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1685_ = lean_unsigned_to_nat(2u);
v___x_1686_ = lean_mk_empty_array_with_capacity(v___x_1685_);
v___x_1687_ = lean_array_push(v___x_1686_, v_operand_1675_);
v___x_1688_ = lean_array_push(v___x_1687_, v_postfixOperatorTk_1676_);
v___x_1689_ = l_Lean_Fmt_Layouts_atomic(v___x_1688_);
lean_dec_ref(v___x_1688_);
v___x_1690_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1689_);
return v___x_1690_;
}
}
else
{
lean_dec_ref(v_postfixOperatorTk_1676_);
return v_operand_1675_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_postfixOperator___boxed(lean_object* v_operand_1691_, lean_object* v_postfixOperatorTk_1692_, lean_object* v_format_1693_){
_start:
{
uint8_t v_format_boxed_1694_; lean_object* v_res_1695_; 
v_format_boxed_1694_ = lean_unbox(v_format_1693_);
v_res_1695_ = l_Lean_Fmt_Layouts_postfixOperator(v_operand_1691_, v_postfixOperatorTk_1692_, v_format_boxed_1694_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl(lean_object* v_x_1696_){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_obj_tag_nat(v_x_1696_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl___boxed(lean_object* v_x_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl(v_x_1698_);
lean_dec_ref(v_x_1698_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(lean_object* v_t_1700_, lean_object* v_k_1701_){
_start:
{
if (lean_ptr_tag(v_t_1700_) == 0)
{
uint8_t v_hardNestedFirstOperand_1702_; uint8_t v_trailingOperator_1703_; uint8_t v_spacing_1704_; uint8_t v_respectPseudoAlignment_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v_hardNestedFirstOperand_1702_ = lean_ctor_get_uint8(v_t_1700_, 0);
v_trailingOperator_1703_ = lean_ctor_get_uint8(v_t_1700_, 1);
v_spacing_1704_ = lean_ctor_get_uint8(v_t_1700_, 2);
v_respectPseudoAlignment_1705_ = lean_ctor_get_uint8(v_t_1700_, 3);
v___x_1706_ = lean_box(v_hardNestedFirstOperand_1702_);
v___x_1707_ = lean_box(v_trailingOperator_1703_);
v___x_1708_ = lean_box(v_spacing_1704_);
v___x_1709_ = lean_box(v_respectPseudoAlignment_1705_);
v___x_1710_ = lean_apply_4(v_k_1701_, v___x_1706_, v___x_1707_, v___x_1708_, v___x_1709_);
return v___x_1710_;
}
else
{
uint8_t v_hardNestedFirstOperand_1711_; uint8_t v_trailingOperator_1712_; uint8_t v_spacing_1713_; uint8_t v_alignedOperators_1714_; uint8_t v_separateFinalOperand_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v_hardNestedFirstOperand_1711_ = lean_ctor_get_uint8(v_t_1700_, 0);
v_trailingOperator_1712_ = lean_ctor_get_uint8(v_t_1700_, 1);
v_spacing_1713_ = lean_ctor_get_uint8(v_t_1700_, 2);
v_alignedOperators_1714_ = lean_ctor_get_uint8(v_t_1700_, 3);
v_separateFinalOperand_1715_ = lean_ctor_get_uint8(v_t_1700_, 4);
v___x_1716_ = lean_box(v_hardNestedFirstOperand_1711_);
v___x_1717_ = lean_box(v_trailingOperator_1712_);
v___x_1718_ = lean_box(v_spacing_1713_);
v___x_1719_ = lean_box(v_alignedOperators_1714_);
v___x_1720_ = lean_box(v_separateFinalOperand_1715_);
v___x_1721_ = lean_apply_5(v_k_1701_, v___x_1716_, v___x_1717_, v___x_1718_, v___x_1719_, v___x_1720_);
return v___x_1721_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg___boxed(lean_object* v_t_1722_, lean_object* v_k_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1722_, v_k_1723_);
lean_dec_ref(v_t_1722_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim(lean_object* v_motive_1725_, lean_object* v_ctorIdx_1726_, lean_object* v_t_1727_, lean_object* v_h_1728_, lean_object* v_k_1729_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1727_, v_k_1729_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___boxed(lean_object* v_motive_1731_, lean_object* v_ctorIdx_1732_, lean_object* v_t_1733_, lean_object* v_h_1734_, lean_object* v_k_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim(v_motive_1731_, v_ctorIdx_1732_, v_t_1733_, v_h_1734_, v_k_1735_);
lean_dec_ref(v_t_1733_);
lean_dec(v_ctorIdx_1732_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg(lean_object* v_t_1737_, lean_object* v_dense_1738_){
_start:
{
lean_object* v___x_1739_; 
v___x_1739_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1737_, v_dense_1738_);
return v___x_1739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg___boxed(lean_object* v_t_1740_, lean_object* v_dense_1741_){
_start:
{
lean_object* v_res_1742_; 
v_res_1742_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg(v_t_1740_, v_dense_1741_);
lean_dec_ref(v_t_1740_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim(lean_object* v_motive_1743_, lean_object* v_t_1744_, lean_object* v_h_1745_, lean_object* v_dense_1746_){
_start:
{
lean_object* v___x_1747_; 
v___x_1747_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1744_, v_dense_1746_);
return v___x_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___boxed(lean_object* v_motive_1748_, lean_object* v_t_1749_, lean_object* v_h_1750_, lean_object* v_dense_1751_){
_start:
{
lean_object* v_res_1752_; 
v_res_1752_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim(v_motive_1748_, v_t_1749_, v_h_1750_, v_dense_1751_);
lean_dec_ref(v_t_1749_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg(lean_object* v_t_1753_, lean_object* v_sparse_1754_){
_start:
{
lean_object* v___x_1755_; 
v___x_1755_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1753_, v_sparse_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg___boxed(lean_object* v_t_1756_, lean_object* v_sparse_1757_){
_start:
{
lean_object* v_res_1758_; 
v_res_1758_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg(v_t_1756_, v_sparse_1757_);
lean_dec_ref(v_t_1756_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim(lean_object* v_motive_1759_, lean_object* v_t_1760_, lean_object* v_h_1761_, lean_object* v_sparse_1762_){
_start:
{
lean_object* v___x_1763_; 
v___x_1763_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1760_, v_sparse_1762_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___boxed(lean_object* v_motive_1764_, lean_object* v_t_1765_, lean_object* v_h_1766_, lean_object* v_sparse_1767_){
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim(v_motive_1764_, v_t_1765_, v_h_1766_, v_sparse_1767_);
lean_dec_ref(v_t_1765_);
return v_res_1768_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand(lean_object* v_x_1769_){
_start:
{
uint8_t v_hardNestedFirstOperand_1770_; 
v_hardNestedFirstOperand_1770_ = lean_ctor_get_uint8(v_x_1769_, 0);
return v_hardNestedFirstOperand_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand___boxed(lean_object* v_x_1771_){
_start:
{
uint8_t v_res_1772_; lean_object* v_r_1773_; 
v_res_1772_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand(v_x_1771_);
lean_dec_ref(v_x_1771_);
v_r_1773_ = lean_box(v_res_1772_);
return v_r_1773_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator(lean_object* v_x_1774_){
_start:
{
uint8_t v_trailingOperator_1775_; 
v_trailingOperator_1775_ = lean_ctor_get_uint8(v_x_1774_, 1);
return v_trailingOperator_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator___boxed(lean_object* v_x_1776_){
_start:
{
uint8_t v_res_1777_; lean_object* v_r_1778_; 
v_res_1777_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator(v_x_1776_);
lean_dec_ref(v_x_1776_);
v_r_1778_ = lean_box(v_res_1777_);
return v_r_1778_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing(lean_object* v_x_1779_){
_start:
{
uint8_t v_spacing_1780_; 
v_spacing_1780_ = lean_ctor_get_uint8(v_x_1779_, 2);
return v_spacing_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing___boxed(lean_object* v_x_1781_){
_start:
{
uint8_t v_res_1782_; lean_object* v_r_1783_; 
v_res_1782_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing(v_x_1781_);
lean_dec_ref(v_x_1781_);
v_r_1783_ = lean_box(v_res_1782_);
return v_r_1783_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(lean_object* v_x_1784_){
_start:
{
if (lean_ptr_tag(v_x_1784_) == 0)
{
uint8_t v___x_1785_; 
v___x_1785_ = 0;
return v___x_1785_;
}
else
{
uint8_t v_trailingOperator_1786_; 
v_trailingOperator_1786_ = lean_ctor_get_uint8(v_x_1784_, 1);
if (v_trailingOperator_1786_ == 0)
{
uint8_t v_alignedOperators_1787_; 
v_alignedOperators_1787_ = lean_ctor_get_uint8(v_x_1784_, 3);
return v_alignedOperators_1787_;
}
else
{
uint8_t v___x_1788_; 
v___x_1788_ = 0;
return v___x_1788_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators___boxed(lean_object* v_x_1789_){
_start:
{
uint8_t v_res_1790_; lean_object* v_r_1791_; 
v_res_1790_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(v_x_1789_);
lean_dec_ref(v_x_1789_);
v_r_1791_ = lean_box(v_res_1790_);
return v_r_1791_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(lean_object* v_x_1792_){
_start:
{
if (lean_ptr_tag(v_x_1792_) == 0)
{
uint8_t v___x_1793_; 
v___x_1793_ = 0;
return v___x_1793_;
}
else
{
uint8_t v_trailingOperator_1794_; 
v_trailingOperator_1794_ = lean_ctor_get_uint8(v_x_1792_, 1);
if (v_trailingOperator_1794_ == 0)
{
uint8_t v_separateFinalOperand_1795_; 
v_separateFinalOperand_1795_ = lean_ctor_get_uint8(v_x_1792_, 4);
return v_separateFinalOperand_1795_;
}
else
{
uint8_t v___x_1796_; 
v___x_1796_ = 0;
return v___x_1796_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand___boxed(lean_object* v_x_1797_){
_start:
{
uint8_t v_res_1798_; lean_object* v_r_1799_; 
v_res_1798_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(v_x_1797_);
lean_dec_ref(v_x_1797_);
v_r_1799_ = lean_box(v_res_1798_);
return v_r_1799_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(lean_object* v_x_1800_){
_start:
{
if (lean_ptr_tag(v_x_1800_) == 0)
{
uint8_t v_respectPseudoAlignment_1801_; 
v_respectPseudoAlignment_1801_ = lean_ctor_get_uint8(v_x_1800_, 3);
return v_respectPseudoAlignment_1801_;
}
else
{
uint8_t v___x_1802_; 
v___x_1802_ = 1;
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment___boxed(lean_object* v_x_1803_){
_start:
{
uint8_t v_res_1804_; lean_object* v_r_1805_; 
v_res_1804_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(v_x_1803_);
lean_dec_ref(v_x_1803_);
v_r_1805_ = lean_box(v_res_1804_);
return v_r_1805_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_permitDenseLayout(lean_object* v_doc_1806_, uint8_t v_respectPseudoAlignment_1807_){
_start:
{
lean_object* v_pseudoAligned_x3f_1812_; 
lean_inc_ref(v_doc_1806_);
v_pseudoAligned_x3f_1812_ = l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(v_doc_1806_);
if (v_respectPseudoAlignment_1807_ == 0)
{
if (!lean_is_scalar(v_pseudoAligned_x3f_1812_))
{
lean_object* v_val_1813_; uint8_t v___x_1814_; 
v_val_1813_ = lean_ctor_get(v_pseudoAligned_x3f_1812_, 0);
lean_inc(v_val_1813_);
lean_dec_ref_known(v_pseudoAligned_x3f_1812_, 1);
v___x_1814_ = lean_unbox(v_val_1813_);
lean_dec(v_val_1813_);
if (v___x_1814_ == 0)
{
goto v___jp_1808_;
}
else
{
lean_dec_ref(v_doc_1806_);
return v_respectPseudoAlignment_1807_;
}
}
else
{
goto v___jp_1808_;
}
}
else
{
if (!lean_is_scalar(v_pseudoAligned_x3f_1812_))
{
uint8_t v___x_1818_; 
lean_dec_ref_known(v_pseudoAligned_x3f_1812_, 1);
lean_dec_ref(v_doc_1806_);
v___x_1818_ = 0;
return v___x_1818_;
}
else
{
lean_object* v_doc_1815_; uint8_t v___x_1816_; 
v_doc_1815_ = lean_ctor_get(v_doc_1806_, 0);
lean_inc(v_doc_1815_);
lean_dec_ref(v_doc_1806_);
v___x_1816_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_1815_);
if (v___x_1816_ == 0)
{
return v_respectPseudoAlignment_1807_;
}
else
{
uint8_t v___x_1817_; 
v___x_1817_ = 0;
return v___x_1817_;
}
}
}
v___jp_1808_:
{
lean_object* v_doc_1809_; uint8_t v___x_1810_; 
v_doc_1809_ = lean_ctor_get(v_doc_1806_, 0);
lean_inc(v_doc_1809_);
lean_dec_ref(v_doc_1806_);
v___x_1810_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_1809_);
if (v___x_1810_ == 0)
{
uint8_t v___x_1811_; 
v___x_1811_ = 1;
return v___x_1811_;
}
else
{
return v_respectPseudoAlignment_1807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_permitDenseLayout___boxed(lean_object* v_doc_1819_, lean_object* v_respectPseudoAlignment_1820_){
_start:
{
uint8_t v_respectPseudoAlignment_boxed_1821_; uint8_t v_res_1822_; lean_object* v_r_1823_; 
v_respectPseudoAlignment_boxed_1821_ = lean_unbox(v_respectPseudoAlignment_1820_);
v_res_1822_ = l_Lean_Fmt_Layouts_permitDenseLayout(v_doc_1819_, v_respectPseudoAlignment_boxed_1821_);
v_r_1823_ = lean_box(v_res_1822_);
return v_r_1823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(lean_object* v_wrap_1824_, lean_object* v_d_1825_){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v_doc_1828_; 
v___x_1826_ = l_Lean_Fmt_TaggedDoc_untagged(v_d_1825_);
v___x_1827_ = lean_apply_1(v_wrap_1824_, v___x_1826_);
v_doc_1828_ = lean_ctor_get(v___x_1827_, 0);
lean_inc(v_doc_1828_);
lean_dec_ref(v___x_1827_);
return v_doc_1828_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_1829_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1830_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0);
v___x_1831_ = lean_unsigned_to_nat(2u);
v___x_1832_ = lean_mk_empty_array_with_capacity(v___x_1831_);
v___x_1833_ = lean_array_push(v___x_1832_, v___x_1830_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(lean_object* v_wrap_1834_, lean_object* v___y_1835_, lean_object* v_as_1836_, size_t v_sz_1837_, size_t v_i_1838_, lean_object* v_b_1839_){
_start:
{
uint8_t v___x_1840_; 
v___x_1840_ = lean_usize_dec_lt(v_i_1838_, v_sz_1837_);
if (v___x_1840_ == 0)
{
lean_dec(v___y_1835_);
lean_dec_ref(v_wrap_1834_);
return v_b_1839_;
}
else
{
lean_object* v_fst_1841_; lean_object* v_snd_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1879_; 
v_fst_1841_ = lean_ctor_get(v_b_1839_, 0);
v_snd_1842_ = lean_ctor_get(v_b_1839_, 1);
v_isSharedCheck_1879_ = !lean_is_exclusive(v_b_1839_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1844_ = v_b_1839_;
v_isShared_1845_ = v_isSharedCheck_1879_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_snd_1842_);
lean_inc(v_fst_1841_);
lean_dec(v_b_1839_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1879_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
lean_object* v_a_1846_; lean_object* v_doc_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
v_a_1846_ = lean_array_uget_borrowed(v_as_1836_, v_i_1838_);
v_doc_1847_ = lean_ctor_get(v_a_1846_, 0);
v___x_1848_ = lean_unsigned_to_nat(2u);
v___x_1849_ = lean_mk_empty_array_with_capacity(v___x_1848_);
v___x_1850_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1);
v___x_1851_ = lean_array_push(v___x_1850_, v_snd_1842_);
v___x_1852_ = l_Lean_Fmt_Doc_join___redArg(v___x_1851_);
lean_inc_ref_n(v_wrap_1834_, 2);
v___x_1853_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(v_wrap_1834_, v___x_1852_);
lean_inc_n(v_doc_1847_, 2);
v___x_1854_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_doc_1847_);
lean_inc(v___y_1835_);
lean_inc_ref_n(v___x_1849_, 4);
v___x_1855_ = lean_array_push(v___x_1849_, v___y_1835_);
v___x_1856_ = lean_array_push(v___x_1855_, v_fst_1841_);
v___x_1857_ = l_Lean_Fmt_Doc_join___redArg(v___x_1856_);
v___x_1858_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(v_wrap_1834_, v___x_1857_);
v___x_1859_ = lean_array_push(v___x_1849_, v___x_1854_);
lean_inc_ref(v___x_1859_);
v___x_1860_ = lean_array_push(v___x_1859_, v___x_1858_);
v___x_1861_ = l_Lean_Fmt_Doc_join___redArg(v___x_1860_);
lean_inc(v___x_1853_);
v___x_1862_ = lean_array_push(v___x_1859_, v___x_1853_);
v___x_1863_ = l_Lean_Fmt_Doc_join___redArg(v___x_1862_);
v___x_1864_ = lean_array_push(v___x_1849_, v___x_1861_);
v___x_1865_ = lean_array_push(v___x_1864_, v___x_1863_);
v___x_1866_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_1865_);
v___x_1867_ = lean_array_push(v___x_1849_, v_doc_1847_);
v___x_1868_ = lean_array_push(v___x_1867_, v___x_1853_);
v___x_1869_ = l_Lean_Fmt_Doc_join___redArg(v___x_1868_);
lean_inc(v___x_1866_);
v___x_1870_ = lean_array_push(v___x_1849_, v___x_1866_);
v___x_1871_ = lean_array_push(v___x_1870_, v___x_1869_);
v___x_1872_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_1871_);
if (v_isShared_1845_ == 0)
{
lean_ctor_set(v___x_1844_, 1, v___x_1872_);
lean_ctor_set(v___x_1844_, 0, v___x_1866_);
v___x_1874_ = v___x_1844_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v___x_1866_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v___x_1872_);
v___x_1874_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
size_t v___x_1875_; size_t v___x_1876_; 
v___x_1875_ = ((size_t)1ULL);
v___x_1876_ = lean_usize_add(v_i_1838_, v___x_1875_);
v_i_1838_ = v___x_1876_;
v_b_1839_ = v___x_1874_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___boxed(lean_object* v_wrap_1880_, lean_object* v___y_1881_, lean_object* v_as_1882_, lean_object* v_sz_1883_, lean_object* v_i_1884_, lean_object* v_b_1885_){
_start:
{
size_t v_sz_boxed_1886_; size_t v_i_boxed_1887_; lean_object* v_res_1888_; 
v_sz_boxed_1886_ = lean_unbox_usize(v_sz_1883_);
lean_dec(v_sz_1883_);
v_i_boxed_1887_ = lean_unbox_usize(v_i_1884_);
lean_dec(v_i_1884_);
v_res_1888_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(v_wrap_1880_, v___y_1881_, v_as_1882_, v_sz_boxed_1886_, v_i_boxed_1887_, v_b_1885_);
lean_dec_ref(v_as_1882_);
return v_res_1888_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0(void){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = l_Lean_Fmt_Doc_empty___redArg();
return v___x_1889_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2(void){
_start:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1891_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__1));
v___x_1892_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_1891_);
return v___x_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(lean_object* v_format_1893_, lean_object* v_docs_1894_, lean_object* v_wrap_1895_){
_start:
{
lean_object* v___x_1896_; lean_object* v___y_1898_; uint8_t v___y_1920_; lean_object* v___x_1923_; lean_object* v___x_1924_; uint8_t v___x_1925_; 
v___x_1896_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1923_ = lean_array_get_size(v_docs_1894_);
v___x_1924_ = lean_unsigned_to_nat(1u);
v___x_1925_ = lean_nat_dec_eq(v___x_1923_, v___x_1924_);
if (v___x_1925_ == 0)
{
uint8_t v_spacing_1926_; 
v_spacing_1926_ = lean_ctor_get_uint8(v_format_1893_, 2);
v___y_1920_ = v_spacing_1926_;
goto v___jp_1919_;
}
else
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
lean_dec_ref(v_wrap_1895_);
v___x_1927_ = lean_unsigned_to_nat(0u);
v___x_1928_ = lean_array_get(v___x_1896_, v_docs_1894_, v___x_1927_);
lean_dec_ref(v_docs_1894_);
return v___x_1928_;
}
v___jp_1897_:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v_doc_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1917_; 
v___x_1899_ = lean_array_get_size(v_docs_1894_);
v___x_1900_ = lean_unsigned_to_nat(1u);
v___x_1901_ = lean_nat_sub(v___x_1899_, v___x_1900_);
v___x_1902_ = lean_array_get(v___x_1896_, v_docs_1894_, v___x_1901_);
lean_dec(v___x_1901_);
v_doc_1903_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1917_ == 0)
{
lean_object* v_unused_1918_; 
v_unused_1918_ = lean_ctor_get(v___x_1902_, 1);
lean_dec(v_unused_1918_);
v___x_1905_ = v___x_1902_;
v_isShared_1906_ = v_isSharedCheck_1917_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_doc_1903_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1917_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1910_; 
v___x_1907_ = lean_array_pop(v_docs_1894_);
v___x_1908_ = l_Array_reverse___redArg(v___x_1907_);
lean_inc(v_doc_1903_);
if (v_isShared_1906_ == 0)
{
lean_ctor_set(v___x_1905_, 1, v_doc_1903_);
v___x_1910_ = v___x_1905_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v_doc_1903_);
lean_ctor_set(v_reuseFailAlloc_1916_, 1, v_doc_1903_);
v___x_1910_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
size_t v_sz_1911_; size_t v___x_1912_; lean_object* v___x_1913_; lean_object* v_snd_1914_; lean_object* v___x_1915_; 
v_sz_1911_ = lean_array_size(v___x_1908_);
v___x_1912_ = ((size_t)0ULL);
lean_inc(v___y_1898_);
v___x_1913_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(v_wrap_1895_, v___y_1898_, v___x_1908_, v_sz_1911_, v___x_1912_, v___x_1910_);
lean_dec_ref(v___x_1908_);
v_snd_1914_ = lean_ctor_get(v___x_1913_, 1);
lean_inc(v_snd_1914_);
lean_dec_ref(v___x_1913_);
v___x_1915_ = l_Lean_Fmt_TaggedDoc_untagged(v_snd_1914_);
return v___x_1915_;
}
}
}
v___jp_1919_:
{
if (v___y_1920_ == 0)
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0);
v___y_1898_ = v___x_1921_;
goto v___jp_1897_;
}
else
{
lean_object* v___x_1922_; 
v___x_1922_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2);
v___y_1898_ = v___x_1922_;
goto v___jp_1897_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___boxed(lean_object* v_format_1929_, lean_object* v_docs_1930_, lean_object* v_wrap_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(v_format_1929_, v_docs_1930_, v_wrap_1931_);
lean_dec_ref(v_format_1929_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(lean_object* v_format_1933_, lean_object* v_docs_1934_){
_start:
{
uint8_t v___y_1936_; uint8_t v_spacing_1939_; 
v_spacing_1939_ = lean_ctor_get_uint8(v_format_1933_, 2);
v___y_1936_ = v_spacing_1939_;
goto v___jp_1935_;
v___jp_1935_:
{
if (v___y_1936_ == 0)
{
lean_object* v___x_1937_; 
v___x_1937_ = l_Lean_Fmt_Layouts_atomic(v_docs_1934_);
return v___x_1937_;
}
else
{
lean_object* v___x_1938_; 
v___x_1938_ = l_Lean_Fmt_Layouts_spacedAtomic(v_docs_1934_);
return v___x_1938_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat___boxed(lean_object* v_format_1940_, lean_object* v_docs_1941_){
_start:
{
lean_object* v_res_1942_; 
v_res_1942_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_1940_, v_docs_1941_);
lean_dec_ref(v_docs_1941_);
lean_dec_ref(v_format_1940_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(lean_object* v_msg_1943_){
_start:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1944_ = l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default;
v___x_1945_ = lean_panic_fn_borrowed(v___x_1944_, v_msg_1943_);
return v___x_1945_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(uint8_t v_a_1946_, lean_object* v_as_1947_, size_t v_i_1948_, size_t v_stop_1949_){
_start:
{
uint8_t v___x_1950_; 
v___x_1950_ = lean_usize_dec_eq(v_i_1948_, v_stop_1949_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1951_; uint8_t v___x_1952_; uint8_t v___x_1953_; 
v___x_1951_ = lean_array_uget_borrowed(v_as_1947_, v_i_1948_);
v___x_1952_ = lean_unbox(v___x_1951_);
v___x_1953_ = l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq(v_a_1946_, v___x_1952_);
if (v___x_1953_ == 0)
{
size_t v___x_1954_; size_t v___x_1955_; 
v___x_1954_ = ((size_t)1ULL);
v___x_1955_ = lean_usize_add(v_i_1948_, v___x_1954_);
v_i_1948_ = v___x_1955_;
goto _start;
}
else
{
return v___x_1953_;
}
}
else
{
uint8_t v___x_1957_; 
v___x_1957_ = 0;
return v___x_1957_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0___boxed(lean_object* v_a_1958_, lean_object* v_as_1959_, lean_object* v_i_1960_, lean_object* v_stop_1961_){
_start:
{
uint8_t v_a_boxed_1962_; size_t v_i_boxed_1963_; size_t v_stop_boxed_1964_; uint8_t v_res_1965_; lean_object* v_r_1966_; 
v_a_boxed_1962_ = lean_unbox(v_a_1958_);
v_i_boxed_1963_ = lean_unbox_usize(v_i_1960_);
lean_dec(v_i_1960_);
v_stop_boxed_1964_ = lean_unbox_usize(v_stop_1961_);
lean_dec(v_stop_1961_);
v_res_1965_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(v_a_boxed_1962_, v_as_1959_, v_i_boxed_1963_, v_stop_boxed_1964_);
lean_dec_ref(v_as_1959_);
v_r_1966_ = lean_box(v_res_1965_);
return v_r_1966_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(lean_object* v_as_1967_, uint8_t v_a_1968_){
_start:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; uint8_t v___x_1971_; 
v___x_1969_ = lean_unsigned_to_nat(0u);
v___x_1970_ = lean_array_get_size(v_as_1967_);
v___x_1971_ = lean_nat_dec_lt(v___x_1969_, v___x_1970_);
if (v___x_1971_ == 0)
{
return v___x_1971_;
}
else
{
size_t v___x_1972_; size_t v___x_1973_; uint8_t v___x_1974_; 
v___x_1972_ = ((size_t)0ULL);
v___x_1973_ = lean_usize_of_nat(v___x_1970_);
v___x_1974_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(v_a_1968_, v_as_1967_, v___x_1972_, v___x_1973_);
return v___x_1974_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0___boxed(lean_object* v_as_1975_, lean_object* v_a_1976_){
_start:
{
uint8_t v_a_boxed_1977_; uint8_t v_res_1978_; lean_object* v_r_1979_; 
v_a_boxed_1977_ = lean_unbox(v_a_1976_);
v_res_1978_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(v_as_1975_, v_a_boxed_1977_);
lean_dec_ref(v_as_1975_);
v_r_1979_ = lean_box(v_res_1978_);
return v_r_1979_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4(void){
_start:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1984_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__3));
v___x_1985_ = lean_unsigned_to_nat(14u);
v___x_1986_ = lean_unsigned_to_nat(22u);
v___x_1987_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__2));
v___x_1988_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__1));
v___x_1989_ = l_mkPanicMessageWithDecl(v___x_1988_, v___x_1987_, v___x_1986_, v___x_1985_, v___x_1984_);
return v___x_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(lean_object* v_format_1990_, lean_object* v_doc_1991_, lean_object* v_lastOperand_1992_, uint8_t v_isTailless_1993_, lean_object* v_combinedChain_1994_, lean_object* v_eligibleKinds_1995_){
_start:
{
lean_object* v___y_1997_; uint8_t v___y_1998_; lean_object* v___y_1999_; uint8_t v___y_2006_; lean_object* v___y_2007_; uint8_t v___y_2026_; uint8_t v_trailingOperator_2039_; 
v_trailingOperator_2039_ = lean_ctor_get_uint8(v_format_1990_, 1);
v___y_2026_ = v_trailingOperator_2039_;
goto v___jp_2025_;
v___jp_1996_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2000_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_2001_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(v_format_1990_, v___y_1999_, v___x_2000_);
v___x_2002_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v___y_1997_, v___y_1998_);
lean_dec_ref(v___y_1997_);
v___x_2003_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_doc_1991_, v___x_2001_, v___x_2002_);
lean_dec(v___x_2002_);
v___x_2004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2003_);
return v___x_2004_;
}
v___jp_2005_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; uint8_t v___x_2013_; 
lean_inc_ref(v_combinedChain_1994_);
v___x_2008_ = lean_array_pop(v_combinedChain_1994_);
v___x_2009_ = lean_array_get_size(v_combinedChain_1994_);
lean_dec_ref(v_combinedChain_1994_);
v___x_2010_ = lean_unsigned_to_nat(2u);
v___x_2011_ = lean_nat_sub(v___x_2009_, v___x_2010_);
v___x_2012_ = lean_array_get_size(v___x_2008_);
v___x_2013_ = lean_nat_dec_lt(v___x_2011_, v___x_2012_);
if (v___x_2013_ == 0)
{
lean_dec(v___x_2011_);
v___y_1997_ = v___y_2007_;
v___y_1998_ = v___y_2006_;
v___y_1999_ = v___x_2008_;
goto v___jp_1996_;
}
else
{
lean_object* v_stickyVariant_2014_; lean_object* v_xs_2015_; lean_object* v_v_2016_; lean_object* v___x_2017_; lean_object* v_xs_x27_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; 
v_stickyVariant_2014_ = lean_ctor_get(v___y_2007_, 0);
v_xs_2015_ = lean_ensure_exclusive_array(v___x_2008_);
v_v_2016_ = lean_array_fget_borrowed(v_xs_2015_, v___x_2011_);
v___x_2017_ = lean_box(0);
v_xs_x27_2018_ = lean_array_fset_exclusive_no_dec(v_xs_2015_, v___x_2011_, v___x_2017_);
v___x_2019_ = l_Lean_Fmt_TaggedDoc_flattened(v_v_2016_);
v___x_2020_ = lean_mk_empty_array_with_capacity(v___x_2010_);
v___x_2021_ = lean_array_push(v___x_2020_, v___x_2019_);
lean_inc_ref(v_stickyVariant_2014_);
v___x_2022_ = lean_array_push(v___x_2021_, v_stickyVariant_2014_);
v___x_2023_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_1990_, v___x_2022_);
lean_dec_ref(v___x_2022_);
v___x_2024_ = lean_array_fset(v_xs_x27_2018_, v___x_2011_, v___x_2023_);
lean_dec(v___x_2011_);
v___y_1997_ = v___y_2007_;
v___y_1998_ = v___y_2006_;
v___y_1999_ = v___x_2024_;
goto v___jp_1996_;
}
}
v___jp_2025_:
{
if (v___y_2026_ == 0)
{
lean_object* v___x_2027_; 
lean_dec_ref(v_combinedChain_1994_);
lean_dec_ref(v_lastOperand_1992_);
lean_dec_ref(v_doc_1991_);
v___x_2027_ = lean_box(0);
return v___x_2027_;
}
else
{
if (v_isTailless_1993_ == 0)
{
lean_object* v___x_2028_; 
lean_inc_ref(v_lastOperand_1992_);
v___x_2028_ = l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(v_lastOperand_1992_);
if (!lean_is_scalar(v___x_2028_))
{
lean_object* v_val_2030_; uint8_t v___x_2031_; uint8_t v___x_2032_; 
v_val_2030_ = lean_ctor_get(v___x_2028_, 0);
lean_inc(v_val_2030_);
lean_dec_ref_known(v___x_2028_, 1);
v___x_2031_ = lean_unbox(v_val_2030_);
lean_dec(v_val_2030_);
v___x_2032_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(v_eligibleKinds_1995_, v___x_2031_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; 
lean_dec_ref(v_combinedChain_1994_);
lean_dec_ref(v_lastOperand_1992_);
lean_dec_ref(v_doc_1991_);
v___x_2033_ = lean_box(0);
return v___x_2033_;
}
else
{
lean_object* v___x_2034_; 
v___x_2034_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_lastOperand_1992_);
if (!lean_is_scalar(v___x_2034_))
{
lean_object* v_val_2037_; 
v_val_2037_ = lean_ctor_get(v___x_2034_, 0);
lean_inc(v_val_2037_);
lean_dec_ref_known(v___x_2034_, 1);
v___y_2006_ = v___x_2032_;
v___y_2007_ = v_val_2037_;
goto v___jp_2005_;
}
else
{
lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2035_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4);
v___x_2036_ = l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(v___x_2035_);
v___y_2006_ = v___x_2032_;
v___y_2007_ = v___x_2036_;
goto v___jp_2005_;
}
}
}
else
{
lean_object* v___x_2029_; 
lean_dec_ref(v_combinedChain_1994_);
lean_dec_ref(v_lastOperand_1992_);
lean_dec_ref(v_doc_1991_);
v___x_2029_ = lean_box(0);
return v___x_2029_;
}
}
else
{
lean_object* v___x_2038_; 
lean_dec_ref(v_combinedChain_1994_);
lean_dec_ref(v_lastOperand_1992_);
lean_dec_ref(v_doc_1991_);
v___x_2038_ = lean_box(0);
return v___x_2038_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___boxed(lean_object* v_format_2040_, lean_object* v_doc_2041_, lean_object* v_lastOperand_2042_, lean_object* v_isTailless_2043_, lean_object* v_combinedChain_2044_, lean_object* v_eligibleKinds_2045_){
_start:
{
uint8_t v_isTailless_boxed_2046_; lean_object* v_res_2047_; 
v_isTailless_boxed_2046_ = lean_unbox(v_isTailless_2043_);
v_res_2047_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(v_format_2040_, v_doc_2041_, v_lastOperand_2042_, v_isTailless_boxed_2046_, v_combinedChain_2044_, v_eligibleKinds_2045_);
lean_dec_ref(v_eligibleKinds_2045_);
lean_dec_ref(v_format_2040_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(lean_object* v_format_2048_, lean_object* v_doc_2049_, lean_object* v_lastOperand_2050_, uint8_t v_isTailless_2051_, lean_object* v_combinedChain_2052_){
_start:
{
if (lean_ptr_tag(v_format_2048_) == 0)
{
if (v_isTailless_2051_ == 0)
{
uint8_t v_trailingOperator_2053_; lean_object* v___x_2054_; 
v_trailingOperator_2053_ = lean_ctor_get_uint8(v_format_2048_, 1);
v___x_2054_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
if (v_trailingOperator_2053_ == 0)
{
lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; 
v___x_2073_ = lean_array_get_size(v_combinedChain_2052_);
v___x_2074_ = lean_unsigned_to_nat(2u);
v___x_2075_ = lean_nat_dec_eq(v___x_2073_, v___x_2074_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2076_; 
lean_dec_ref(v_combinedChain_2052_);
lean_dec_ref(v_lastOperand_2050_);
lean_dec_ref(v_doc_2049_);
v___x_2076_ = lean_box(0);
return v___x_2076_;
}
else
{
goto v___jp_2055_;
}
}
else
{
goto v___jp_2055_;
}
v___jp_2055_:
{
uint8_t v___x_2056_; uint8_t v___x_2057_; 
v___x_2056_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(v_format_2048_);
v___x_2057_ = l_Lean_Fmt_Layouts_permitDenseLayout(v_lastOperand_2050_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2058_; 
lean_dec_ref(v_combinedChain_2052_);
lean_dec_ref(v_doc_2049_);
v___x_2058_ = lean_box(0);
return v___x_2058_;
}
else
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
lean_inc_ref(v_combinedChain_2052_);
v___x_2059_ = lean_array_pop(v_combinedChain_2052_);
v___x_2060_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2048_, v___x_2059_);
lean_dec_ref(v___x_2059_);
v___x_2061_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_2060_);
v___x_2062_ = lean_array_get_size(v_combinedChain_2052_);
v___x_2063_ = lean_unsigned_to_nat(1u);
v___x_2064_ = lean_nat_sub(v___x_2062_, v___x_2063_);
v___x_2065_ = lean_array_get(v___x_2054_, v_combinedChain_2052_, v___x_2064_);
lean_dec(v___x_2064_);
lean_dec_ref(v_combinedChain_2052_);
v___x_2066_ = lean_unsigned_to_nat(2u);
v___x_2067_ = lean_mk_empty_array_with_capacity(v___x_2066_);
v___x_2068_ = lean_array_push(v___x_2067_, v___x_2061_);
v___x_2069_ = lean_array_push(v___x_2068_, v___x_2065_);
v___x_2070_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2048_, v___x_2069_);
lean_dec_ref(v___x_2069_);
v___x_2071_ = l_Lean_Fmt_TaggedDoc_fallbackOnHeight(v_doc_2049_, v___x_2070_);
v___x_2072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2071_);
return v___x_2072_;
}
}
}
else
{
lean_object* v___x_2077_; 
lean_dec_ref(v_combinedChain_2052_);
lean_dec_ref(v_lastOperand_2050_);
lean_dec_ref(v_doc_2049_);
v___x_2077_ = lean_box(0);
return v___x_2077_;
}
}
else
{
lean_object* v___x_2078_; 
lean_dec_ref(v_combinedChain_2052_);
lean_dec_ref(v_lastOperand_2050_);
lean_dec_ref(v_doc_2049_);
v___x_2078_ = lean_box(0);
return v___x_2078_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f___boxed(lean_object* v_format_2079_, lean_object* v_doc_2080_, lean_object* v_lastOperand_2081_, lean_object* v_isTailless_2082_, lean_object* v_combinedChain_2083_){
_start:
{
uint8_t v_isTailless_boxed_2084_; lean_object* v_res_2085_; 
v_isTailless_boxed_2084_ = lean_unbox(v_isTailless_2082_);
v_res_2085_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(v_format_2079_, v_doc_2080_, v_lastOperand_2081_, v_isTailless_boxed_2084_, v_combinedChain_2083_);
lean_dec_ref(v_format_2079_);
return v_res_2085_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(lean_object* v_snd_2086_, lean_object* v___x_2087_, lean_object* v_____r_2088_, lean_object* v_normalized_2089_){
_start:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2090_ = lean_nat_add(v_snd_2086_, v___x_2087_);
v___x_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2091_, 0, v_normalized_2089_);
lean_ctor_set(v___x_2091_, 1, v___x_2090_);
v___x_2092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0___boxed(lean_object* v_snd_2093_, lean_object* v___x_2094_, lean_object* v_____r_2095_, lean_object* v_normalized_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2093_, v___x_2094_, v_____r_2095_, v_normalized_2096_);
lean_dec(v___x_2094_);
lean_dec(v_snd_2093_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(lean_object* v___x_2098_, lean_object* v_chain_2099_, lean_object* v_a_2100_){
_start:
{
lean_object* v___y_2102_; lean_object* v_fst_2106_; lean_object* v_snd_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2134_; 
v_fst_2106_ = lean_ctor_get(v_a_2100_, 0);
v_snd_2107_ = lean_ctor_get(v_a_2100_, 1);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_a_2100_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2109_ = v_a_2100_;
v_isShared_2110_ = v_isSharedCheck_2134_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_snd_2107_);
lean_inc(v_fst_2106_);
lean_dec(v_a_2100_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2134_;
goto v_resetjp_2108_;
}
v___jp_2101_:
{
if (lean_ptr_tag(v___y_2102_) == 0)
{
lean_object* v_a_2103_; 
v_a_2103_ = lean_ctor_get(v___y_2102_, 0);
lean_inc(v_a_2103_);
lean_dec_ref_known(v___y_2102_, 1);
return v_a_2103_;
}
else
{
lean_object* v_a_2104_; 
v_a_2104_ = lean_ctor_get(v___y_2102_, 0);
lean_inc(v_a_2104_);
lean_dec_ref_known(v___y_2102_, 1);
v_a_2100_ = v_a_2104_;
goto _start;
}
}
v_resetjp_2108_:
{
uint8_t v___x_2111_; 
v___x_2111_ = lean_nat_dec_lt(v_snd_2107_, v___x_2098_);
if (v___x_2111_ == 0)
{
lean_object* v___x_2113_; 
if (v_isShared_2110_ == 0)
{
v___x_2113_ = v___x_2109_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_fst_2106_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_snd_2107_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
return v___x_2113_;
}
}
else
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; uint8_t v___x_2120_; 
v___x_2115_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2116_ = lean_array_get_borrowed(v___x_2115_, v_chain_2099_, v_snd_2107_);
v___x_2117_ = lean_unsigned_to_nat(1u);
v___x_2118_ = lean_nat_add(v_snd_2107_, v___x_2117_);
v___x_2119_ = lean_array_get_size(v_chain_2099_);
v___x_2120_ = lean_nat_dec_lt(v___x_2118_, v___x_2119_);
if (v___x_2120_ == 0)
{
lean_object* v___x_2121_; lean_object* v___x_2123_; 
lean_dec(v___x_2118_);
lean_inc(v___x_2116_);
v___x_2121_ = lean_array_push(v_fst_2106_, v___x_2116_);
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 0, v___x_2121_);
v___x_2123_ = v___x_2109_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_snd_2107_);
v___x_2123_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
return v___x_2123_;
}
}
else
{
lean_object* v___x_2125_; lean_object* v___x_2126_; uint8_t v___x_2127_; 
lean_del_object(v___x_2109_);
v___x_2125_ = lean_unsigned_to_nat(2u);
v___x_2126_ = lean_array_fget_borrowed(v_chain_2099_, v___x_2118_);
lean_dec(v___x_2118_);
v___x_2127_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_2126_);
if (v___x_2127_ == 0)
{
lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; 
lean_inc(v___x_2116_);
v___x_2128_ = lean_array_push(v_fst_2106_, v___x_2116_);
lean_inc(v___x_2126_);
v___x_2129_ = lean_array_push(v___x_2128_, v___x_2126_);
v___x_2130_ = lean_box(0);
v___x_2131_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2107_, v___x_2125_, v___x_2130_, v___x_2129_);
lean_dec(v_snd_2107_);
v___y_2102_ = v___x_2131_;
goto v___jp_2101_;
}
else
{
lean_object* v___x_2132_; lean_object* v___x_2133_; 
v___x_2132_ = lean_box(0);
v___x_2133_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2107_, v___x_2125_, v___x_2132_, v_fst_2106_);
lean_dec(v_snd_2107_);
v___y_2102_ = v___x_2133_;
goto v___jp_2101_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg___boxed(lean_object* v___x_2135_, lean_object* v_chain_2136_, lean_object* v_a_2137_){
_start:
{
lean_object* v_res_2138_; 
v_res_2138_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(v___x_2135_, v_chain_2136_, v_a_2137_);
lean_dec_ref(v_chain_2136_);
lean_dec(v___x_2135_);
return v_res_2138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(lean_object* v___x_2139_, lean_object* v_chain_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v___y_2143_; lean_object* v_fst_2147_; lean_object* v_snd_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2175_; 
v_fst_2147_ = lean_ctor_get(v_a_2141_, 0);
v_snd_2148_ = lean_ctor_get(v_a_2141_, 1);
v_isSharedCheck_2175_ = !lean_is_exclusive(v_a_2141_);
if (v_isSharedCheck_2175_ == 0)
{
v___x_2150_ = v_a_2141_;
v_isShared_2151_ = v_isSharedCheck_2175_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_snd_2148_);
lean_inc(v_fst_2147_);
lean_dec(v_a_2141_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2175_;
goto v_resetjp_2149_;
}
v___jp_2142_:
{
if (lean_ptr_tag(v___y_2143_) == 0)
{
lean_object* v_a_2144_; 
v_a_2144_ = lean_ctor_get(v___y_2143_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v___y_2143_, 1);
return v_a_2144_;
}
else
{
lean_object* v_a_2145_; 
v_a_2145_ = lean_ctor_get(v___y_2143_, 0);
lean_inc(v_a_2145_);
lean_dec_ref_known(v___y_2143_, 1);
v_a_2141_ = v_a_2145_;
goto _start;
}
}
v_resetjp_2149_:
{
uint8_t v___x_2152_; 
v___x_2152_ = lean_nat_dec_lt(v_snd_2148_, v___x_2139_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2154_; 
if (v_isShared_2151_ == 0)
{
v___x_2154_ = v___x_2150_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v_fst_2147_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v_snd_2148_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
return v___x_2154_;
}
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; uint8_t v___x_2161_; 
v___x_2156_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2157_ = lean_array_get_borrowed(v___x_2156_, v_chain_2140_, v_snd_2148_);
v___x_2158_ = lean_unsigned_to_nat(1u);
v___x_2159_ = lean_nat_add(v_snd_2148_, v___x_2158_);
v___x_2160_ = lean_array_get_size(v_chain_2140_);
v___x_2161_ = lean_nat_dec_lt(v___x_2159_, v___x_2160_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; lean_object* v___x_2164_; 
lean_dec(v___x_2159_);
lean_inc(v___x_2157_);
v___x_2162_ = lean_array_push(v_fst_2147_, v___x_2157_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 0, v___x_2162_);
v___x_2164_ = v___x_2150_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v___x_2162_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v_snd_2148_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
else
{
lean_object* v___x_2166_; uint8_t v___x_2167_; 
lean_del_object(v___x_2150_);
v___x_2166_ = lean_unsigned_to_nat(2u);
v___x_2167_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_2157_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2168_ = lean_array_fget_borrowed(v_chain_2140_, v___x_2159_);
lean_dec(v___x_2159_);
lean_inc(v___x_2157_);
v___x_2169_ = lean_array_push(v_fst_2147_, v___x_2157_);
lean_inc(v___x_2168_);
v___x_2170_ = lean_array_push(v___x_2169_, v___x_2168_);
v___x_2171_ = lean_box(0);
v___x_2172_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2148_, v___x_2166_, v___x_2171_, v___x_2170_);
lean_dec(v_snd_2148_);
v___y_2143_ = v___x_2172_;
goto v___jp_2142_;
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
lean_dec(v___x_2159_);
v___x_2173_ = lean_box(0);
v___x_2174_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2148_, v___x_2166_, v___x_2173_, v_fst_2147_);
lean_dec(v_snd_2148_);
v___y_2143_ = v___x_2174_;
goto v___jp_2142_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___boxed(lean_object* v___x_2176_, lean_object* v_chain_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v_res_2179_; 
v_res_2179_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(v___x_2176_, v_chain_2177_, v_a_2178_);
lean_dec_ref(v_chain_2177_);
lean_dec(v___x_2176_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(lean_object* v_format_2188_, lean_object* v_chain_2189_){
_start:
{
uint8_t v___y_2191_; lean_object* v___y_2192_; uint8_t v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; uint8_t v___y_2212_; lean_object* v___y_2213_; uint8_t v___y_2214_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___f_2232_; lean_object* v___x_2233_; lean_object* v_chainSizeBeforeSuffixTrim_2234_; lean_object* v_chain_2235_; lean_object* v_chainSizeBeforePrefixTrim_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; uint8_t v___y_2242_; lean_object* v___y_2243_; uint8_t v___y_2244_; lean_object* v___y_2245_; uint8_t v___y_2246_; uint8_t v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; uint8_t v___y_2261_; uint8_t v___y_2266_; uint8_t v___x_2276_; 
v___f_2232_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__0));
v___x_2233_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_chainSizeBeforeSuffixTrim_2234_ = lean_array_get_size(v_chain_2189_);
v_chain_2235_ = l_Array_popWhile___redArg(v___f_2232_, v_chain_2189_);
v_chainSizeBeforePrefixTrim_2236_ = lean_array_get_size(v_chain_2235_);
v___x_2237_ = lean_nat_sub(v_chainSizeBeforeSuffixTrim_2234_, v_chainSizeBeforePrefixTrim_2236_);
v___x_2238_ = lean_unsigned_to_nat(2u);
v___x_2239_ = lean_nat_mod(v___x_2237_, v___x_2238_);
lean_dec(v___x_2237_);
v___x_2240_ = lean_unsigned_to_nat(0u);
v___x_2276_ = lean_nat_dec_eq(v___x_2239_, v___x_2240_);
lean_dec(v___x_2239_);
if (v___x_2276_ == 0)
{
uint8_t v___x_2277_; 
v___x_2277_ = 1;
v___y_2266_ = v___x_2277_;
goto v___jp_2265_;
}
else
{
uint8_t v___x_2278_; 
v___x_2278_ = 0;
v___y_2266_ = v___x_2278_;
goto v___jp_2265_;
}
v___jp_2190_:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v_fst_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2209_; 
v___x_2197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___y_2194_);
lean_ctor_set(v___x_2197_, 1, v___y_2196_);
v___x_2198_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(v___y_2195_, v___y_2192_, v___x_2197_);
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2195_);
v_fst_2199_ = lean_ctor_get(v___x_2198_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2209_ == 0)
{
lean_object* v_unused_2210_; 
v_unused_2210_ = lean_ctor_get(v___x_2198_, 1);
lean_dec(v_unused_2210_);
v___x_2201_ = v___x_2198_;
v_isShared_2202_ = v_isSharedCheck_2209_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_fst_2199_);
lean_dec(v___x_2198_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2209_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2206_; 
v___x_2203_ = lean_box(v___y_2193_);
v___x_2204_ = lean_box(v___y_2191_);
if (v_isShared_2202_ == 0)
{
lean_ctor_set(v___x_2201_, 1, v___x_2204_);
lean_ctor_set(v___x_2201_, 0, v___x_2203_);
v___x_2206_ = v___x_2201_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2203_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v___x_2204_);
v___x_2206_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2207_, 0, v_fst_2199_);
lean_ctor_set(v___x_2207_, 1, v___x_2206_);
return v___x_2207_;
}
}
}
v___jp_2211_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v_fst_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2230_; 
v___x_2218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2218_, 0, v___y_2215_);
lean_ctor_set(v___x_2218_, 1, v___y_2217_);
v___x_2219_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(v___y_2216_, v___y_2213_, v___x_2218_);
lean_dec_ref(v___y_2213_);
lean_dec(v___y_2216_);
v_fst_2220_ = lean_ctor_get(v___x_2219_, 0);
v_isSharedCheck_2230_ = !lean_is_exclusive(v___x_2219_);
if (v_isSharedCheck_2230_ == 0)
{
lean_object* v_unused_2231_; 
v_unused_2231_ = lean_ctor_get(v___x_2219_, 1);
lean_dec(v_unused_2231_);
v___x_2222_ = v___x_2219_;
v_isShared_2223_ = v_isSharedCheck_2230_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_fst_2220_);
lean_dec(v___x_2219_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2230_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2227_; 
v___x_2224_ = lean_box(v___y_2214_);
v___x_2225_ = lean_box(v___y_2212_);
if (v_isShared_2223_ == 0)
{
lean_ctor_set(v___x_2222_, 1, v___x_2225_);
lean_ctor_set(v___x_2222_, 0, v___x_2224_);
v___x_2227_ = v___x_2222_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v___x_2224_);
lean_ctor_set(v_reuseFailAlloc_2229_, 1, v___x_2225_);
v___x_2227_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
lean_object* v___x_2228_; 
v___x_2228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2228_, 0, v_fst_2220_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
return v___x_2228_;
}
}
}
v___jp_2241_:
{
if (v___y_2246_ == 0)
{
if (v___y_2244_ == 0)
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2247_ = lean_array_get_borrowed(v___x_2233_, v___y_2243_, v___x_2240_);
v___x_2248_ = lean_unsigned_to_nat(1u);
v___x_2249_ = lean_mk_empty_array_with_capacity(v___x_2248_);
lean_inc(v___x_2247_);
v___x_2250_ = lean_array_push(v___x_2249_, v___x_2247_);
v___y_2212_ = v___y_2242_;
v___y_2213_ = v___y_2243_;
v___y_2214_ = v___y_2244_;
v___y_2215_ = v___x_2250_;
v___y_2216_ = v___y_2245_;
v___y_2217_ = v___x_2248_;
goto v___jp_2211_;
}
else
{
lean_object* v___x_2251_; 
v___x_2251_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2212_ = v___y_2242_;
v___y_2213_ = v___y_2243_;
v___y_2214_ = v___y_2244_;
v___y_2215_ = v___x_2251_;
v___y_2216_ = v___y_2245_;
v___y_2217_ = v___x_2240_;
goto v___jp_2211_;
}
}
else
{
if (v___y_2244_ == 0)
{
lean_object* v___x_2252_; 
v___x_2252_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2191_ = v___y_2242_;
v___y_2192_ = v___y_2243_;
v___y_2193_ = v___y_2244_;
v___y_2194_ = v___x_2252_;
v___y_2195_ = v___y_2245_;
v___y_2196_ = v___x_2240_;
goto v___jp_2190_;
}
else
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2253_ = lean_array_get_borrowed(v___x_2233_, v___y_2243_, v___x_2240_);
v___x_2254_ = lean_unsigned_to_nat(1u);
v___x_2255_ = lean_mk_empty_array_with_capacity(v___x_2254_);
lean_inc(v___x_2253_);
v___x_2256_ = lean_array_push(v___x_2255_, v___x_2253_);
v___y_2191_ = v___y_2242_;
v___y_2192_ = v___y_2243_;
v___y_2193_ = v___y_2244_;
v___y_2194_ = v___x_2256_;
v___y_2195_ = v___y_2245_;
v___y_2196_ = v___x_2254_;
goto v___jp_2190_;
}
}
}
v___jp_2257_:
{
uint8_t v___x_2262_; 
v___x_2262_ = lean_nat_dec_eq(v___y_2260_, v___x_2240_);
if (v___x_2262_ == 0)
{
uint8_t v_trailingOperator_2263_; 
v_trailingOperator_2263_ = lean_ctor_get_uint8(v_format_2188_, 1);
v___y_2242_ = v___y_2258_;
v___y_2243_ = v___y_2259_;
v___y_2244_ = v___y_2261_;
v___y_2245_ = v___y_2260_;
v___y_2246_ = v_trailingOperator_2263_;
goto v___jp_2241_;
}
else
{
lean_object* v___x_2264_; 
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
v___x_2264_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__2));
return v___x_2264_;
}
}
v___jp_2265_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v_chain_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; uint8_t v___x_2273_; 
v___x_2267_ = l_Array_reverse___redArg(v_chain_2235_);
v___x_2268_ = l_Array_popWhile___redArg(v___f_2232_, v___x_2267_);
v_chain_2269_ = l_Array_reverse___redArg(v___x_2268_);
v___x_2270_ = lean_array_get_size(v_chain_2269_);
v___x_2271_ = lean_nat_sub(v_chainSizeBeforePrefixTrim_2236_, v___x_2270_);
v___x_2272_ = lean_nat_mod(v___x_2271_, v___x_2238_);
lean_dec(v___x_2271_);
v___x_2273_ = lean_nat_dec_eq(v___x_2272_, v___x_2240_);
lean_dec(v___x_2272_);
if (v___x_2273_ == 0)
{
uint8_t v___x_2274_; 
v___x_2274_ = 1;
v___y_2258_ = v___y_2266_;
v___y_2259_ = v_chain_2269_;
v___y_2260_ = v___x_2270_;
v___y_2261_ = v___x_2274_;
goto v___jp_2257_;
}
else
{
uint8_t v___x_2275_; 
v___x_2275_ = 0;
v___y_2258_ = v___y_2266_;
v___y_2259_ = v_chain_2269_;
v___y_2260_ = v___x_2270_;
v___y_2261_ = v___x_2275_;
goto v___jp_2257_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___boxed(lean_object* v_format_2279_, lean_object* v_chain_2280_){
_start:
{
lean_object* v_res_2281_; 
v_res_2281_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(v_format_2279_, v_chain_2280_);
lean_dec_ref(v_format_2279_);
return v_res_2281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0(lean_object* v___x_2282_, lean_object* v_chain_2283_, lean_object* v_inst_2284_, lean_object* v_a_2285_){
_start:
{
lean_object* v___x_2286_; 
v___x_2286_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(v___x_2282_, v_chain_2283_, v_a_2285_);
return v___x_2286_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___boxed(lean_object* v___x_2287_, lean_object* v_chain_2288_, lean_object* v_inst_2289_, lean_object* v_a_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0(v___x_2287_, v_chain_2288_, v_inst_2289_, v_a_2290_);
lean_dec_ref(v_chain_2288_);
lean_dec(v___x_2287_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1(lean_object* v___x_2292_, lean_object* v_chain_2293_, lean_object* v_inst_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v___x_2296_; 
v___x_2296_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(v___x_2292_, v_chain_2293_, v_a_2295_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___boxed(lean_object* v___x_2297_, lean_object* v_chain_2298_, lean_object* v_inst_2299_, lean_object* v_a_2300_){
_start:
{
lean_object* v_res_2301_; 
v_res_2301_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1(v___x_2297_, v_chain_2298_, v_inst_2299_, v_a_2300_);
lean_dec_ref(v_chain_2298_);
lean_dec(v___x_2297_);
return v_res_2301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(lean_object* v_chain_2302_, lean_object* v_format_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v_fst_2305_; lean_object* v_snd_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2336_; 
v_fst_2305_ = lean_ctor_get(v_a_2304_, 0);
v_snd_2306_ = lean_ctor_get(v_a_2304_, 1);
v_isSharedCheck_2336_ = !lean_is_exclusive(v_a_2304_);
if (v_isSharedCheck_2336_ == 0)
{
v___x_2308_ = v_a_2304_;
v_isShared_2309_ = v_isSharedCheck_2336_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_snd_2306_);
lean_inc(v_fst_2305_);
lean_dec(v_a_2304_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2336_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2310_ = lean_array_get_size(v_chain_2302_);
v___x_2311_ = lean_nat_dec_lt(v_snd_2306_, v___x_2310_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2313_; 
if (v_isShared_2309_ == 0)
{
v___x_2313_ = v___x_2308_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v_fst_2305_);
lean_ctor_set(v_reuseFailAlloc_2314_, 1, v_snd_2306_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
else
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___y_2318_; lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; 
v___x_2315_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2316_ = lean_array_get_borrowed(v___x_2315_, v_chain_2302_, v_snd_2306_);
v___x_2331_ = lean_unsigned_to_nat(1u);
v___x_2332_ = lean_nat_add(v_snd_2306_, v___x_2331_);
v___x_2333_ = lean_nat_dec_lt(v___x_2332_, v___x_2310_);
if (v___x_2333_ == 0)
{
lean_object* v___x_2334_; 
lean_dec(v___x_2332_);
v___x_2334_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_2318_ = v___x_2334_;
goto v___jp_2317_;
}
else
{
lean_object* v___x_2335_; 
v___x_2335_ = lean_array_fget_borrowed(v_chain_2302_, v___x_2332_);
lean_dec(v___x_2332_);
lean_inc(v___x_2335_);
v___y_2318_ = v___x_2335_;
goto v___jp_2317_;
}
v___jp_2317_:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2328_; 
v___x_2319_ = l_Lean_Fmt_TaggedDoc_nested(v___y_2318_);
v___x_2320_ = lean_unsigned_to_nat(2u);
v___x_2321_ = lean_mk_empty_array_with_capacity(v___x_2320_);
lean_inc(v___x_2316_);
v___x_2322_ = lean_array_push(v___x_2321_, v___x_2316_);
v___x_2323_ = lean_array_push(v___x_2322_, v___x_2319_);
v___x_2324_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2303_, v___x_2323_);
lean_dec_ref(v___x_2323_);
v___x_2325_ = lean_array_push(v_fst_2305_, v___x_2324_);
v___x_2326_ = lean_nat_add(v_snd_2306_, v___x_2320_);
lean_dec(v_snd_2306_);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 1, v___x_2326_);
lean_ctor_set(v___x_2308_, 0, v___x_2325_);
v___x_2328_ = v___x_2308_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2330_; 
v_reuseFailAlloc_2330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2330_, 0, v___x_2325_);
lean_ctor_set(v_reuseFailAlloc_2330_, 1, v___x_2326_);
v___x_2328_ = v_reuseFailAlloc_2330_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
v_a_2304_ = v___x_2328_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg___boxed(lean_object* v_chain_2337_, lean_object* v_format_2338_, lean_object* v_a_2339_){
_start:
{
lean_object* v_res_2340_; 
v_res_2340_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(v_chain_2337_, v_format_2338_, v_a_2339_);
lean_dec_ref(v_format_2338_);
lean_dec_ref(v_chain_2337_);
return v_res_2340_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(lean_object* v_chain_2341_, lean_object* v_format_2342_, lean_object* v_a_2343_){
_start:
{
lean_object* v_fst_2344_; lean_object* v_snd_2345_; lean_object* v___x_2347_; uint8_t v_isShared_2348_; uint8_t v_isSharedCheck_2375_; 
v_fst_2344_ = lean_ctor_get(v_a_2343_, 0);
v_snd_2345_ = lean_ctor_get(v_a_2343_, 1);
v_isSharedCheck_2375_ = !lean_is_exclusive(v_a_2343_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2347_ = v_a_2343_;
v_isShared_2348_ = v_isSharedCheck_2375_;
goto v_resetjp_2346_;
}
else
{
lean_inc(v_snd_2345_);
lean_inc(v_fst_2344_);
lean_dec(v_a_2343_);
v___x_2347_ = lean_box(0);
v_isShared_2348_ = v_isSharedCheck_2375_;
goto v_resetjp_2346_;
}
v_resetjp_2346_:
{
lean_object* v___x_2349_; uint8_t v___x_2350_; 
v___x_2349_ = lean_array_get_size(v_chain_2341_);
v___x_2350_ = lean_nat_dec_lt(v_snd_2345_, v___x_2349_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2352_; 
if (v_isShared_2348_ == 0)
{
v___x_2352_ = v___x_2347_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v_fst_2344_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_snd_2345_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
else
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___y_2357_; lean_object* v___x_2370_; lean_object* v___x_2371_; uint8_t v___x_2372_; 
v___x_2354_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2355_ = lean_array_get_borrowed(v___x_2354_, v_chain_2341_, v_snd_2345_);
v___x_2370_ = lean_unsigned_to_nat(1u);
v___x_2371_ = lean_nat_add(v_snd_2345_, v___x_2370_);
v___x_2372_ = lean_nat_dec_lt(v___x_2371_, v___x_2349_);
if (v___x_2372_ == 0)
{
lean_object* v___x_2373_; 
lean_dec(v___x_2371_);
v___x_2373_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_2357_ = v___x_2373_;
goto v___jp_2356_;
}
else
{
lean_object* v___x_2374_; 
v___x_2374_ = lean_array_fget_borrowed(v_chain_2341_, v___x_2371_);
lean_dec(v___x_2371_);
lean_inc(v___x_2374_);
v___y_2357_ = v___x_2374_;
goto v___jp_2356_;
}
v___jp_2356_:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2367_; 
lean_inc(v___x_2355_);
v___x_2358_ = l_Lean_Fmt_TaggedDoc_nested(v___x_2355_);
v___x_2359_ = lean_unsigned_to_nat(2u);
v___x_2360_ = lean_mk_empty_array_with_capacity(v___x_2359_);
v___x_2361_ = lean_array_push(v___x_2360_, v___x_2358_);
v___x_2362_ = lean_array_push(v___x_2361_, v___y_2357_);
v___x_2363_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2342_, v___x_2362_);
lean_dec_ref(v___x_2362_);
v___x_2364_ = lean_array_push(v_fst_2344_, v___x_2363_);
v___x_2365_ = lean_nat_add(v_snd_2345_, v___x_2359_);
lean_dec(v_snd_2345_);
if (v_isShared_2348_ == 0)
{
lean_ctor_set(v___x_2347_, 1, v___x_2365_);
lean_ctor_set(v___x_2347_, 0, v___x_2364_);
v___x_2367_ = v___x_2347_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2364_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v___x_2365_);
v___x_2367_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
v_a_2343_ = v___x_2367_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg___boxed(lean_object* v_chain_2376_, lean_object* v_format_2377_, lean_object* v_a_2378_){
_start:
{
lean_object* v_res_2379_; 
v_res_2379_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(v_chain_2376_, v_format_2377_, v_a_2378_);
lean_dec_ref(v_format_2377_);
lean_dec_ref(v_chain_2376_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(lean_object* v_format_2380_, lean_object* v_chain_2381_, uint8_t v_isHeadless_2382_){
_start:
{
lean_object* v___y_2384_; lean_object* v___y_2385_; lean_object* v___y_2390_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2400_; lean_object* v___x_2403_; uint8_t v___y_2405_; uint8_t v_trailingOperator_2418_; 
v___x_2403_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_trailingOperator_2418_ = lean_ctor_get_uint8(v_format_2380_, 1);
v___y_2405_ = v_trailingOperator_2418_;
goto v___jp_2404_;
v___jp_2383_:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v_fst_2388_; 
v___x_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2386_, 0, v___y_2384_);
lean_ctor_set(v___x_2386_, 1, v___y_2385_);
v___x_2387_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(v_chain_2381_, v_format_2380_, v___x_2386_);
v_fst_2388_ = lean_ctor_get(v___x_2387_, 0);
lean_inc(v_fst_2388_);
lean_dec_ref(v___x_2387_);
return v_fst_2388_;
}
v___jp_2389_:
{
if (v_isHeadless_2382_ == 0)
{
lean_object* v___x_2391_; 
v___x_2391_ = lean_unsigned_to_nat(0u);
v___y_2384_ = v___y_2390_;
v___y_2385_ = v___x_2391_;
goto v___jp_2383_;
}
else
{
lean_object* v___x_2392_; 
v___x_2392_ = lean_unsigned_to_nat(1u);
v___y_2384_ = v___y_2390_;
v___y_2385_ = v___x_2392_;
goto v___jp_2383_;
}
}
v___jp_2393_:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v_fst_2398_; 
v___x_2396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2396_, 0, v___y_2394_);
lean_ctor_set(v___x_2396_, 1, v___y_2395_);
v___x_2397_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(v_chain_2381_, v_format_2380_, v___x_2396_);
v_fst_2398_ = lean_ctor_get(v___x_2397_, 0);
lean_inc(v_fst_2398_);
lean_dec_ref(v___x_2397_);
return v_fst_2398_;
}
v___jp_2399_:
{
if (v_isHeadless_2382_ == 0)
{
lean_object* v___x_2401_; 
v___x_2401_ = lean_unsigned_to_nat(1u);
v___y_2394_ = v___y_2400_;
v___y_2395_ = v___x_2401_;
goto v___jp_2393_;
}
else
{
lean_object* v___x_2402_; 
v___x_2402_ = lean_unsigned_to_nat(0u);
v___y_2394_ = v___y_2400_;
v___y_2395_ = v___x_2402_;
goto v___jp_2393_;
}
}
v___jp_2404_:
{
if (v___y_2405_ == 0)
{
if (v_isHeadless_2382_ == 0)
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2406_ = lean_unsigned_to_nat(0u);
v___x_2407_ = lean_array_get_borrowed(v___x_2403_, v_chain_2381_, v___x_2406_);
v___x_2408_ = lean_unsigned_to_nat(1u);
v___x_2409_ = lean_mk_empty_array_with_capacity(v___x_2408_);
lean_inc(v___x_2407_);
v___x_2410_ = lean_array_push(v___x_2409_, v___x_2407_);
v___y_2400_ = v___x_2410_;
goto v___jp_2399_;
}
else
{
lean_object* v___x_2411_; 
v___x_2411_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2400_ = v___x_2411_;
goto v___jp_2399_;
}
}
else
{
if (v_isHeadless_2382_ == 0)
{
lean_object* v___x_2412_; 
v___x_2412_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2390_ = v___x_2412_;
goto v___jp_2389_;
}
else
{
lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2413_ = lean_unsigned_to_nat(0u);
v___x_2414_ = lean_array_get_borrowed(v___x_2403_, v_chain_2381_, v___x_2413_);
v___x_2415_ = lean_unsigned_to_nat(1u);
v___x_2416_ = lean_mk_empty_array_with_capacity(v___x_2415_);
lean_inc(v___x_2414_);
v___x_2417_ = lean_array_push(v___x_2416_, v___x_2414_);
v___y_2390_ = v___x_2417_;
goto v___jp_2389_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain___boxed(lean_object* v_format_2419_, lean_object* v_chain_2420_, lean_object* v_isHeadless_2421_){
_start:
{
uint8_t v_isHeadless_boxed_2422_; lean_object* v_res_2423_; 
v_isHeadless_boxed_2422_ = lean_unbox(v_isHeadless_2421_);
v_res_2423_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(v_format_2419_, v_chain_2420_, v_isHeadless_boxed_2422_);
lean_dec_ref(v_chain_2420_);
lean_dec_ref(v_format_2419_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0(lean_object* v_chain_2424_, lean_object* v_format_2425_, lean_object* v_inst_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v___x_2428_; 
v___x_2428_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(v_chain_2424_, v_format_2425_, v_a_2427_);
return v___x_2428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___boxed(lean_object* v_chain_2429_, lean_object* v_format_2430_, lean_object* v_inst_2431_, lean_object* v_a_2432_){
_start:
{
lean_object* v_res_2433_; 
v_res_2433_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0(v_chain_2429_, v_format_2430_, v_inst_2431_, v_a_2432_);
lean_dec_ref(v_format_2430_);
lean_dec_ref(v_chain_2429_);
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1(lean_object* v_chain_2434_, lean_object* v_format_2435_, lean_object* v_inst_2436_, lean_object* v_a_2437_){
_start:
{
lean_object* v___x_2438_; 
v___x_2438_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(v_chain_2434_, v_format_2435_, v_a_2437_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___boxed(lean_object* v_chain_2439_, lean_object* v_format_2440_, lean_object* v_inst_2441_, lean_object* v_a_2442_){
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1(v_chain_2439_, v_format_2440_, v_inst_2441_, v_a_2442_);
lean_dec_ref(v_format_2440_);
lean_dec_ref(v_chain_2439_);
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(lean_object* v_format_2444_, lean_object* v_docs_2445_){
_start:
{
uint8_t v___y_2447_; uint8_t v___x_2450_; 
v___x_2450_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(v_format_2444_);
if (v___x_2450_ == 0)
{
uint8_t v___x_2451_; 
v___x_2451_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(v_format_2444_);
if (v___x_2451_ == 0)
{
uint8_t v_spacing_2452_; 
v_spacing_2452_ = lean_ctor_get_uint8(v_format_2444_, 2);
v___y_2447_ = v_spacing_2452_;
goto v___jp_2446_;
}
else
{
lean_object* v___x_2453_; uint8_t v___y_2455_; uint8_t v_spacing_2482_; 
v___x_2453_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_spacing_2482_ = lean_ctor_get_uint8(v_format_2444_, 2);
v___y_2455_ = v_spacing_2482_;
goto v___jp_2454_;
v___jp_2454_:
{
if (v___y_2455_ == 0)
{
lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2456_ = lean_unsigned_to_nat(0u);
v___x_2457_ = lean_array_get_size(v_docs_2445_);
v___x_2458_ = lean_unsigned_to_nat(1u);
v___x_2459_ = lean_nat_sub(v___x_2457_, v___x_2458_);
lean_inc(v___x_2459_);
lean_inc_ref(v_docs_2445_);
v___x_2460_ = l_Array_toSubarray___redArg(v_docs_2445_, v___x_2456_, v___x_2459_);
v___x_2461_ = l_Subarray_copy___redArg(v___x_2460_);
v___x_2462_ = l_Lean_Fmt_TaggedDoc_fill(v___x_2461_);
v___x_2463_ = lean_array_get(v___x_2453_, v_docs_2445_, v___x_2459_);
lean_dec(v___x_2459_);
lean_dec_ref(v_docs_2445_);
v___x_2464_ = lean_unsigned_to_nat(2u);
v___x_2465_ = lean_mk_empty_array_with_capacity(v___x_2464_);
v___x_2466_ = lean_array_push(v___x_2465_, v___x_2462_);
v___x_2467_ = lean_array_push(v___x_2466_, v___x_2463_);
v___x_2468_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_2467_, v___y_2455_);
lean_dec_ref(v___x_2467_);
return v___x_2468_;
}
else
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; 
v___x_2469_ = lean_unsigned_to_nat(0u);
v___x_2470_ = lean_array_get_size(v_docs_2445_);
v___x_2471_ = lean_unsigned_to_nat(1u);
v___x_2472_ = lean_nat_sub(v___x_2470_, v___x_2471_);
lean_inc(v___x_2472_);
lean_inc_ref(v_docs_2445_);
v___x_2473_ = l_Array_toSubarray___redArg(v_docs_2445_, v___x_2469_, v___x_2472_);
v___x_2474_ = l_Subarray_copy___redArg(v___x_2473_);
v___x_2475_ = l_Lean_Fmt_TaggedDoc_fillUsingSpace(v___x_2474_);
v___x_2476_ = lean_array_get(v___x_2453_, v_docs_2445_, v___x_2472_);
lean_dec(v___x_2472_);
lean_dec_ref(v_docs_2445_);
v___x_2477_ = lean_unsigned_to_nat(2u);
v___x_2478_ = lean_mk_empty_array_with_capacity(v___x_2477_);
v___x_2479_ = lean_array_push(v___x_2478_, v___x_2475_);
v___x_2480_ = lean_array_push(v___x_2479_, v___x_2476_);
v___x_2481_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_2480_, v___x_2451_);
lean_dec_ref(v___x_2480_);
return v___x_2481_;
}
}
}
}
else
{
lean_object* v___x_2483_; 
v___x_2483_ = l_Lean_Fmt_Layouts_lines(v_docs_2445_);
lean_dec_ref(v_docs_2445_);
return v___x_2483_;
}
v___jp_2446_:
{
if (v___y_2447_ == 0)
{
lean_object* v___x_2448_; 
v___x_2448_ = l_Lean_Fmt_TaggedDoc_fill(v_docs_2445_);
return v___x_2448_;
}
else
{
lean_object* v___x_2449_; 
v___x_2449_ = l_Lean_Fmt_TaggedDoc_fillUsingSpace(v_docs_2445_);
return v___x_2449_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill___boxed(lean_object* v_format_2484_, lean_object* v_docs_2485_){
_start:
{
lean_object* v_res_2486_; 
v_res_2486_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(v_format_2484_, v_docs_2485_);
lean_dec_ref(v_format_2484_);
return v_res_2486_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0(lean_object* v_columnPos_2487_, lean_object* v_indentation_2488_, lean_object* v_nonCumulativeIndentation_2489_){
_start:
{
lean_object* v___x_2490_; uint8_t v___x_2491_; 
v___x_2490_ = lean_nat_add(v_indentation_2488_, v_nonCumulativeIndentation_2489_);
v___x_2491_ = lean_nat_dec_le(v_columnPos_2487_, v___x_2490_);
lean_dec(v___x_2490_);
return v___x_2491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0___boxed(lean_object* v_columnPos_2492_, lean_object* v_indentation_2493_, lean_object* v_nonCumulativeIndentation_2494_){
_start:
{
uint8_t v_res_2495_; lean_object* v_r_2496_; 
v_res_2495_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0(v_columnPos_2492_, v_indentation_2493_, v_nonCumulativeIndentation_2494_);
lean_dec(v_nonCumulativeIndentation_2494_);
lean_dec(v_indentation_2493_);
lean_dec(v_columnPos_2492_);
v_r_2496_ = lean_box(v_res_2495_);
return v_r_2496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(lean_object* v_format_2513_, lean_object* v_combinedChain_2514_){
_start:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v_firstOperand_2517_; lean_object* v___y_2519_; uint8_t v___y_2539_; uint8_t v_hardNestedFirstOperand_2546_; 
v___x_2515_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2516_ = lean_unsigned_to_nat(0u);
v_firstOperand_2517_ = lean_array_get_borrowed(v___x_2515_, v_combinedChain_2514_, v___x_2516_);
v_hardNestedFirstOperand_2546_ = lean_ctor_get_uint8(v_format_2513_, 0);
v___y_2539_ = v_hardNestedFirstOperand_2546_;
goto v___jp_2538_;
v___jp_2518_:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v_compactFirstOperation_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v_compactedChain_2533_; lean_object* v___x_2534_; 
v___x_2520_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion));
v___x_2521_ = l_Lean_Fmt_TaggedDoc_guarded(v___x_2520_, v___y_2519_);
v___x_2522_ = lean_unsigned_to_nat(2u);
v___x_2523_ = lean_mk_empty_array_with_capacity(v___x_2522_);
lean_inc(v_firstOperand_2517_);
v___x_2524_ = lean_array_push(v___x_2523_, v_firstOperand_2517_);
v___x_2525_ = lean_array_push(v___x_2524_, v___x_2521_);
v_compactFirstOperation_2526_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2513_, v___x_2525_);
lean_dec_ref(v___x_2525_);
v___x_2527_ = lean_unsigned_to_nat(1u);
v___x_2528_ = lean_mk_empty_array_with_capacity(v___x_2527_);
v___x_2529_ = lean_array_push(v___x_2528_, v_compactFirstOperation_2526_);
v___x_2530_ = lean_array_get_size(v_combinedChain_2514_);
v___x_2531_ = l_Array_toSubarray___redArg(v_combinedChain_2514_, v___x_2522_, v___x_2530_);
v___x_2532_ = l_Subarray_copy___redArg(v___x_2531_);
v_compactedChain_2533_ = l_Array_append___redArg(v___x_2529_, v___x_2532_);
lean_dec_ref(v___x_2532_);
v___x_2534_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(v_format_2513_, v_compactedChain_2533_);
return v___x_2534_;
}
v___jp_2535_:
{
lean_object* v___x_2536_; lean_object* v___x_2537_; 
v___x_2536_ = lean_unsigned_to_nat(1u);
v___x_2537_ = lean_array_get_borrowed(v___x_2515_, v_combinedChain_2514_, v___x_2536_);
lean_inc(v___x_2537_);
v___y_2519_ = v___x_2537_;
goto v___jp_2518_;
}
v___jp_2538_:
{
if (v___y_2539_ == 0)
{
goto v___jp_2535_;
}
else
{
lean_object* v___x_2540_; lean_object* v___x_2541_; uint8_t v___x_2542_; 
v___x_2540_ = lean_unsigned_to_nat(2u);
v___x_2541_ = lean_array_get_size(v_combinedChain_2514_);
v___x_2542_ = lean_nat_dec_lt(v___x_2540_, v___x_2541_);
if (v___x_2542_ == 0)
{
goto v___jp_2535_;
}
else
{
lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2543_ = lean_unsigned_to_nat(1u);
v___x_2544_ = lean_array_get_borrowed(v___x_2515_, v_combinedChain_2514_, v___x_2543_);
lean_inc(v___x_2544_);
v___x_2545_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_2544_);
v___y_2519_ = v___x_2545_;
goto v___jp_2518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation___boxed(lean_object* v_format_2547_, lean_object* v_combinedChain_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(v_format_2547_, v_combinedChain_2548_);
lean_dec_ref(v_format_2547_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(lean_object* v_format_2550_, lean_object* v_docs_2551_, lean_object* v_wrap_2552_){
_start:
{
uint8_t v___y_2554_; uint8_t v_spacing_2557_; 
v_spacing_2557_ = lean_ctor_get_uint8(v_format_2550_, 2);
v___y_2554_ = v_spacing_2557_;
goto v___jp_2553_;
v___jp_2553_:
{
if (v___y_2554_ == 0)
{
lean_object* v___x_2555_; 
v___x_2555_ = l_Lean_Fmt_TaggedDoc_fillWrapping(v_docs_2551_, v_wrap_2552_);
return v___x_2555_;
}
else
{
lean_object* v___x_2556_; 
v___x_2556_ = l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping(v_docs_2551_, v_wrap_2552_);
return v___x_2556_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping___boxed(lean_object* v_format_2558_, lean_object* v_docs_2559_, lean_object* v_wrap_2560_){
_start:
{
lean_object* v_res_2561_; 
v_res_2561_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(v_format_2558_, v_docs_2559_, v_wrap_2560_);
lean_dec_ref(v_format_2558_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(lean_object* v___x_2562_, size_t v_sz_2563_, size_t v_i_2564_, lean_object* v_bs_2565_){
_start:
{
uint8_t v___x_2566_; 
v___x_2566_ = lean_usize_dec_lt(v_i_2564_, v_sz_2563_);
if (v___x_2566_ == 0)
{
return v_bs_2565_;
}
else
{
lean_object* v___x_2567_; lean_object* v_v_2568_; lean_object* v___x_2569_; lean_object* v_bs_x27_2570_; lean_object* v___y_2572_; lean_object* v___x_2577_; lean_object* v___x_2578_; uint8_t v___x_2579_; 
v___x_2567_ = lean_unsigned_to_nat(1u);
v_v_2568_ = lean_array_uget(v_bs_2565_, v_i_2564_);
v___x_2569_ = lean_unsigned_to_nat(0u);
v_bs_x27_2570_ = lean_array_uset(v_bs_2565_, v_i_2564_, v___x_2569_);
v___x_2577_ = lean_usize_to_nat(v_i_2564_);
v___x_2578_ = lean_nat_sub(v___x_2562_, v___x_2567_);
v___x_2579_ = lean_nat_dec_lt(v___x_2577_, v___x_2578_);
lean_dec(v___x_2578_);
lean_dec(v___x_2577_);
if (v___x_2579_ == 0)
{
v___y_2572_ = v_v_2568_;
goto v___jp_2571_;
}
else
{
lean_object* v___x_2580_; 
v___x_2580_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_2568_);
v___y_2572_ = v___x_2580_;
goto v___jp_2571_;
}
v___jp_2571_:
{
size_t v___x_2573_; size_t v___x_2574_; lean_object* v___x_2575_; 
v___x_2573_ = ((size_t)1ULL);
v___x_2574_ = lean_usize_add(v_i_2564_, v___x_2573_);
v___x_2575_ = lean_array_uset(v_bs_x27_2570_, v_i_2564_, v___y_2572_);
v_i_2564_ = v___x_2574_;
v_bs_2565_ = v___x_2575_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg___boxed(lean_object* v___x_2581_, lean_object* v_sz_2582_, lean_object* v_i_2583_, lean_object* v_bs_2584_){
_start:
{
size_t v_sz_boxed_2585_; size_t v_i_boxed_2586_; lean_object* v_res_2587_; 
v_sz_boxed_2585_ = lean_unbox_usize(v_sz_2582_);
lean_dec(v_sz_2582_);
v_i_boxed_2586_ = lean_unbox_usize(v_i_2583_);
lean_dec(v_i_2583_);
v_res_2587_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(v___x_2581_, v_sz_boxed_2585_, v_i_boxed_2586_, v_bs_2584_);
lean_dec(v___x_2581_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object* v_chain_2601_, lean_object* v_format_2602_){
_start:
{
lean_object* v___x_2603_; lean_object* v_snd_2604_; lean_object* v_fst_2605_; lean_object* v_fst_2606_; lean_object* v_snd_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; uint8_t v___x_2610_; 
v___x_2603_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(v_format_2602_, v_chain_2601_);
v_snd_2604_ = lean_ctor_get(v___x_2603_, 1);
lean_inc(v_snd_2604_);
v_fst_2605_ = lean_ctor_get(v___x_2603_, 0);
lean_inc(v_fst_2605_);
lean_dec_ref(v___x_2603_);
v_fst_2606_ = lean_ctor_get(v_snd_2604_, 0);
lean_inc(v_fst_2606_);
v_snd_2607_ = lean_ctor_get(v_snd_2604_, 1);
lean_inc(v_snd_2607_);
lean_dec(v_snd_2604_);
v___x_2608_ = lean_array_get_size(v_fst_2605_);
v___x_2609_ = lean_unsigned_to_nat(0u);
v___x_2610_ = lean_nat_dec_eq(v___x_2608_, v___x_2609_);
if (v___x_2610_ == 0)
{
lean_object* v___x_2611_; uint8_t v___y_2613_; lean_object* v_doc_2614_; uint8_t v___x_2621_; lean_object* v_combinedChain_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___y_2626_; uint8_t v___y_2627_; lean_object* v_doc_2628_; lean_object* v___y_2643_; uint8_t v___y_2644_; lean_object* v___y_2645_; uint8_t v___x_2653_; lean_object* v___y_2655_; uint8_t v___y_2656_; lean_object* v_combinedChain_2662_; uint8_t v___y_2665_; uint8_t v___y_2672_; uint8_t v___y_2673_; uint8_t v___y_2682_; 
v___x_2611_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2621_ = lean_unbox(v_fst_2606_);
v_combinedChain_2622_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(v_format_2602_, v_fst_2605_, v___x_2621_);
v___x_2623_ = lean_array_get_size(v_combinedChain_2622_);
v___x_2624_ = lean_unsigned_to_nat(1u);
v___x_2653_ = lean_nat_dec_eq(v___x_2623_, v___x_2624_);
if (v___x_2653_ == 0)
{
uint8_t v_trailingOperator_2684_; 
v_trailingOperator_2684_ = lean_ctor_get_uint8(v_format_2602_, 1);
v___y_2682_ = v_trailingOperator_2684_;
goto v___jp_2681_;
}
else
{
lean_object* v___x_2685_; 
lean_dec(v_snd_2607_);
lean_dec(v_fst_2606_);
lean_dec(v_fst_2605_);
v___x_2685_ = lean_array_get(v___x_2611_, v_combinedChain_2622_, v___x_2609_);
lean_dec_ref(v_combinedChain_2622_);
return v___x_2685_;
}
v___jp_2612_:
{
if (v___y_2613_ == 0)
{
lean_object* v___x_2615_; 
lean_dec(v_fst_2605_);
v___x_2615_ = l_Lean_Fmt_TaggedDoc_nested(v_doc_2614_);
return v___x_2615_;
}
else
{
lean_object* v___x_2616_; lean_object* v_doc_2617_; uint8_t v___x_2618_; lean_object* v_doc_2619_; lean_object* v___x_2620_; 
v___x_2616_ = lean_array_get(v___x_2611_, v_fst_2605_, v___x_2609_);
lean_dec(v_fst_2605_);
v_doc_2617_ = lean_ctor_get(v___x_2616_, 0);
lean_inc(v_doc_2617_);
lean_dec(v___x_2616_);
v___x_2618_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_2617_);
v_doc_2619_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_2614_, v___x_2618_);
v___x_2620_ = l_Lean_Fmt_TaggedDoc_nested(v_doc_2619_);
return v___x_2620_;
}
}
v___jp_2625_:
{
lean_object* v___x_2629_; lean_object* v_lastOperand_2630_; lean_object* v___x_2631_; uint8_t v___x_2632_; lean_object* v___x_2633_; 
v___x_2629_ = lean_nat_sub(v___x_2608_, v___x_2624_);
v_lastOperand_2630_ = lean_array_get_borrowed(v___x_2611_, v_fst_2605_, v___x_2629_);
lean_dec(v___x_2629_);
v___x_2631_ = ((lean_object*)(l_Lean_Fmt_Layouts_infixOperator___closed__0));
v___x_2632_ = lean_unbox(v_snd_2607_);
lean_inc_ref(v___y_2626_);
lean_inc(v_lastOperand_2630_);
lean_inc_ref(v_doc_2628_);
v___x_2633_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(v_format_2602_, v_doc_2628_, v_lastOperand_2630_, v___x_2632_, v___y_2626_, v___x_2631_);
if (lean_obj_tag(v___x_2633_) == 1)
{
lean_object* v_val_2634_; 
lean_dec_ref(v_doc_2628_);
lean_dec_ref(v___y_2626_);
lean_dec(v_snd_2607_);
v_val_2634_ = lean_ctor_get(v___x_2633_, 0);
lean_inc(v_val_2634_);
lean_dec_ref_known(v___x_2633_, 1);
v___y_2613_ = v___y_2627_;
v_doc_2614_ = v_val_2634_;
goto v___jp_2612_;
}
else
{
uint8_t v___x_2635_; lean_object* v___x_2636_; 
lean_dec(v___x_2633_);
v___x_2635_ = lean_unbox(v_snd_2607_);
lean_inc_ref(v___y_2626_);
lean_inc(v_lastOperand_2630_);
lean_inc_ref(v_doc_2628_);
v___x_2636_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(v_format_2602_, v_doc_2628_, v_lastOperand_2630_, v___x_2635_, v___y_2626_);
if (lean_obj_tag(v___x_2636_) == 1)
{
lean_object* v_val_2637_; 
lean_dec_ref(v_doc_2628_);
lean_dec_ref(v___y_2626_);
lean_dec(v_snd_2607_);
v_val_2637_ = lean_ctor_get(v___x_2636_, 0);
lean_inc(v_val_2637_);
lean_dec_ref_known(v___x_2636_, 1);
v___y_2613_ = v___y_2627_;
v_doc_2614_ = v_val_2637_;
goto v___jp_2612_;
}
else
{
lean_object* v___x_2638_; uint8_t v___x_2639_; lean_object* v___x_2640_; 
lean_dec(v___x_2636_);
v___x_2638_ = ((lean_object*)(l_Lean_Fmt_Layouts_infixOperator___closed__1));
v___x_2639_ = lean_unbox(v_snd_2607_);
lean_dec(v_snd_2607_);
lean_inc(v_lastOperand_2630_);
lean_inc_ref(v_doc_2628_);
v___x_2640_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(v_format_2602_, v_doc_2628_, v_lastOperand_2630_, v___x_2639_, v___y_2626_, v___x_2638_);
if (lean_obj_tag(v___x_2640_) == 1)
{
lean_object* v_val_2641_; 
lean_dec_ref(v_doc_2628_);
v_val_2641_ = lean_ctor_get(v___x_2640_, 0);
lean_inc(v_val_2641_);
lean_dec_ref_known(v___x_2640_, 1);
v___y_2613_ = v___y_2627_;
v_doc_2614_ = v_val_2641_;
goto v___jp_2612_;
}
else
{
lean_dec(v___x_2640_);
v___y_2613_ = v___y_2627_;
v_doc_2614_ = v_doc_2628_;
goto v___jp_2612_;
}
}
}
}
v___jp_2642_:
{
uint8_t v___x_2646_; 
v___x_2646_ = lean_unbox(v_fst_2606_);
lean_dec(v_fst_2606_);
if (v___x_2646_ == 0)
{
if (v___y_2644_ == 0)
{
v___y_2626_ = v___y_2643_;
v___y_2627_ = v___y_2644_;
v_doc_2628_ = v___y_2645_;
goto v___jp_2625_;
}
else
{
lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v_doc_2652_; 
lean_inc_ref(v___y_2643_);
v___x_2647_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(v_format_2602_, v___y_2643_);
v___x_2648_ = lean_unsigned_to_nat(2u);
v___x_2649_ = lean_mk_empty_array_with_capacity(v___x_2648_);
v___x_2650_ = lean_array_push(v___x_2649_, v___x_2647_);
v___x_2651_ = lean_array_push(v___x_2650_, v___y_2645_);
v_doc_2652_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_2651_);
v___y_2626_ = v___y_2643_;
v___y_2627_ = v___y_2644_;
v_doc_2628_ = v_doc_2652_;
goto v___jp_2625_;
}
}
else
{
v___y_2626_ = v___y_2643_;
v___y_2627_ = v___y_2644_;
v_doc_2628_ = v___y_2645_;
goto v___jp_2625_;
}
}
v___jp_2654_:
{
if (v___y_2656_ == 0)
{
uint8_t v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = 1;
lean_inc_ref(v___y_2655_);
v___x_2658_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(v_format_2602_, v___y_2655_);
v___y_2643_ = v___y_2655_;
v___y_2644_ = v___x_2657_;
v___y_2645_ = v___x_2658_;
goto v___jp_2642_;
}
else
{
lean_object* v___x_2659_; lean_object* v___x_2660_; 
v___x_2659_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
lean_inc_ref(v___y_2655_);
v___x_2660_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(v_format_2602_, v___y_2655_, v___x_2659_);
v___y_2643_ = v___y_2655_;
v___y_2644_ = v___x_2653_;
v___y_2645_ = v___x_2660_;
goto v___jp_2642_;
}
}
v___jp_2661_:
{
uint8_t v_trailingOperator_2663_; 
v_trailingOperator_2663_ = lean_ctor_get_uint8(v_format_2602_, 1);
v___y_2655_ = v_combinedChain_2662_;
v___y_2656_ = v_trailingOperator_2663_;
goto v___jp_2654_;
}
v___jp_2664_:
{
if (v___y_2665_ == 0)
{
v_combinedChain_2662_ = v_combinedChain_2622_;
goto v___jp_2661_;
}
else
{
size_t v_sz_2666_; size_t v___x_2667_; lean_object* v_combinedChain_2668_; 
v_sz_2666_ = lean_array_size(v_combinedChain_2622_);
v___x_2667_ = ((size_t)0ULL);
v_combinedChain_2668_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(v___x_2623_, v_sz_2666_, v___x_2667_, v_combinedChain_2622_);
v_combinedChain_2662_ = v_combinedChain_2668_;
goto v___jp_2661_;
}
}
v___jp_2669_:
{
uint8_t v_hardNestedFirstOperand_2670_; 
v_hardNestedFirstOperand_2670_ = lean_ctor_get_uint8(v_format_2602_, 0);
v___y_2665_ = v_hardNestedFirstOperand_2670_;
goto v___jp_2664_;
}
v___jp_2671_:
{
if (v___y_2673_ == 0)
{
if (v___y_2672_ == 0)
{
v_combinedChain_2662_ = v_combinedChain_2622_;
goto v___jp_2661_;
}
else
{
goto v___jp_2669_;
}
}
else
{
uint8_t v___x_2674_; 
v___x_2674_ = lean_nat_dec_lt(v___x_2609_, v___x_2623_);
if (v___x_2674_ == 0)
{
v_combinedChain_2662_ = v_combinedChain_2622_;
goto v___jp_2661_;
}
else
{
lean_object* v_xs_2675_; lean_object* v_v_2676_; lean_object* v___x_2677_; lean_object* v_xs_x27_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
v_xs_2675_ = lean_ensure_exclusive_array(v_combinedChain_2622_);
v_v_2676_ = lean_array_fget_borrowed(v_xs_2675_, v___x_2609_);
v___x_2677_ = lean_box(0);
v_xs_x27_2678_ = lean_array_fset_exclusive_no_dec(v_xs_2675_, v___x_2609_, v___x_2677_);
v___x_2679_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_2676_);
v___x_2680_ = lean_array_fset(v_xs_x27_2678_, v___x_2609_, v___x_2679_);
v_combinedChain_2662_ = v___x_2680_;
goto v___jp_2661_;
}
}
}
v___jp_2681_:
{
if (v___y_2682_ == 0)
{
uint8_t v_hardNestedFirstOperand_2683_; 
v_hardNestedFirstOperand_2683_ = lean_ctor_get_uint8(v_format_2602_, 0);
v___y_2672_ = v___y_2682_;
v___y_2673_ = v_hardNestedFirstOperand_2683_;
goto v___jp_2671_;
}
else
{
goto v___jp_2669_;
}
}
}
else
{
lean_object* v___x_2686_; 
lean_dec(v_snd_2607_);
lean_dec(v_fst_2606_);
lean_dec(v_fst_2605_);
v___x_2686_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_infixOperator___boxed(lean_object* v_chain_2687_, lean_object* v_format_2688_){
_start:
{
lean_object* v_res_2689_; 
v_res_2689_ = l_Lean_Fmt_Layouts_infixOperator(v_chain_2687_, v_format_2688_);
lean_dec_ref(v_format_2688_);
return v_res_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0(lean_object* v___x_2690_, lean_object* v_as_2691_, size_t v_sz_2692_, size_t v_i_2693_, lean_object* v_bs_2694_){
_start:
{
lean_object* v___x_2695_; 
v___x_2695_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(v___x_2690_, v_sz_2692_, v_i_2693_, v_bs_2694_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___boxed(lean_object* v___x_2696_, lean_object* v_as_2697_, lean_object* v_sz_2698_, lean_object* v_i_2699_, lean_object* v_bs_2700_){
_start:
{
size_t v_sz_boxed_2701_; size_t v_i_boxed_2702_; lean_object* v_res_2703_; 
v_sz_boxed_2701_ = lean_unbox_usize(v_sz_2698_);
lean_dec(v_sz_2698_);
v_i_boxed_2702_ = lean_unbox_usize(v_i_2699_);
lean_dec(v_i_2699_);
v_res_2703_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0(v___x_2696_, v_as_2697_, v_sz_boxed_2701_, v_i_boxed_2702_, v_bs_2700_);
lean_dec_ref(v_as_2697_);
lean_dec(v___x_2696_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object* v_lhs_2704_, lean_object* v_typeAscriptionTk_2705_, lean_object* v_rhs_2706_, lean_object* v_format_2707_){
_start:
{
lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2708_ = lean_unsigned_to_nat(3u);
v___x_2709_ = lean_mk_empty_array_with_capacity(v___x_2708_);
v___x_2710_ = lean_array_push(v___x_2709_, v_lhs_2704_);
v___x_2711_ = lean_array_push(v___x_2710_, v_typeAscriptionTk_2705_);
v___x_2712_ = lean_array_push(v___x_2711_, v_rhs_2706_);
v___x_2713_ = l_Lean_Fmt_Layouts_infixOperator(v___x_2712_, v_format_2707_);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_typeAscription___boxed(lean_object* v_lhs_2714_, lean_object* v_typeAscriptionTk_2715_, lean_object* v_rhs_2716_, lean_object* v_format_2717_){
_start:
{
lean_object* v_res_2718_; 
v_res_2718_ = l_Lean_Fmt_Layouts_typeAscription(v_lhs_2714_, v_typeAscriptionTk_2715_, v_rhs_2716_, v_format_2717_);
lean_dec_ref(v_format_2717_);
return v_res_2718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl(lean_object* v_x_2719_){
_start:
{
lean_object* v___x_2720_; 
v___x_2720_ = lean_obj_tag_nat(v_x_2719_);
return v___x_2720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl___boxed(lean_object* v_x_2721_){
_start:
{
lean_object* v_res_2722_; 
v_res_2722_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl(v_x_2721_);
lean_dec_ref(v_x_2721_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(lean_object* v_t_2723_, lean_object* v_k_2724_){
_start:
{
if (lean_ptr_tag(v_t_2723_) == 0)
{
uint8_t v_spacing_2725_; uint8_t v_alwaysPropagateStickiness_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v_spacing_2725_ = lean_ctor_get_uint8(v_t_2723_, 0);
v_alwaysPropagateStickiness_2726_ = lean_ctor_get_uint8(v_t_2723_, 1);
lean_dec_ref_known(v_t_2723_, 0);
v___x_2727_ = lean_box(v_spacing_2725_);
v___x_2728_ = lean_box(v_alwaysPropagateStickiness_2726_);
v___x_2729_ = lean_apply_2(v_k_2724_, v___x_2727_, v___x_2728_);
return v___x_2729_;
}
else
{
lean_object* v_sep_2730_; uint8_t v_unindentedRb_2731_; uint8_t v_stickynessKind_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; 
v_sep_2730_ = lean_ctor_get(v_t_2723_, 0);
lean_inc_ref(v_sep_2730_);
v_unindentedRb_2731_ = lean_ctor_get_uint8(v_t_2723_, sizeof(void*)*1);
v_stickynessKind_2732_ = lean_ctor_get_uint8(v_t_2723_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_t_2723_, 1);
v___x_2733_ = lean_box(v_unindentedRb_2731_);
v___x_2734_ = lean_box(v_stickynessKind_2732_);
v___x_2735_ = lean_apply_3(v_k_2724_, v_sep_2730_, v___x_2733_, v___x_2734_);
return v___x_2735_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim(lean_object* v_motive_2736_, lean_object* v_ctorIdx_2737_, lean_object* v_t_2738_, lean_object* v_h_2739_, lean_object* v_k_2740_){
_start:
{
lean_object* v___x_2741_; 
v___x_2741_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2738_, v_k_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___boxed(lean_object* v_motive_2742_, lean_object* v_ctorIdx_2743_, lean_object* v_t_2744_, lean_object* v_h_2745_, lean_object* v_k_2746_){
_start:
{
lean_object* v_res_2747_; 
v_res_2747_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim(v_motive_2742_, v_ctorIdx_2743_, v_t_2744_, v_h_2745_, v_k_2746_);
lean_dec(v_ctorIdx_2743_);
return v_res_2747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_dense_elim___redArg(lean_object* v_t_2748_, lean_object* v_dense_2749_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2748_, v_dense_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_dense_elim(lean_object* v_motive_2751_, lean_object* v_t_2752_, lean_object* v_h_2753_, lean_object* v_dense_2754_){
_start:
{
lean_object* v___x_2755_; 
v___x_2755_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2752_, v_dense_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_sparse_elim___redArg(lean_object* v_t_2756_, lean_object* v_sparse_2757_){
_start:
{
lean_object* v___x_2758_; 
v___x_2758_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2756_, v_sparse_2757_);
return v___x_2758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_sparse_elim(lean_object* v_motive_2759_, lean_object* v_t_2760_, lean_object* v_h_2761_, lean_object* v_sparse_2762_){
_start:
{
lean_object* v___x_2763_; 
v___x_2763_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2760_, v_sparse_2762_);
return v___x_2763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed___lam__0(lean_object* v_lb_2764_, lean_object* v_rb_2765_, uint8_t v_isBodyAligned_2766_, lean_object* v_bodyPseudoAligned_x3f_2767_, uint8_t v___x_2768_, lean_object* v_body_2769_){
_start:
{
lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v_doc_2776_; 
v___x_2770_ = l_Lean_Fmt_TaggedDoc_nested(v_body_2769_);
v___x_2771_ = lean_unsigned_to_nat(3u);
v___x_2772_ = lean_mk_empty_array_with_capacity(v___x_2771_);
v___x_2773_ = lean_array_push(v___x_2772_, v_lb_2764_);
v___x_2774_ = lean_array_push(v___x_2773_, v___x_2770_);
v___x_2775_ = lean_array_push(v___x_2774_, v_rb_2765_);
v_doc_2776_ = l_Lean_Fmt_Layouts_atomic(v___x_2775_);
lean_dec_ref(v___x_2775_);
if (v_isBodyAligned_2766_ == 0)
{
if (lean_obj_tag(v_bodyPseudoAligned_x3f_2767_) == 1)
{
lean_object* v_val_2777_; uint8_t v___x_2778_; lean_object* v_doc_2779_; lean_object* v___x_2780_; 
v_val_2777_ = lean_ctor_get(v_bodyPseudoAligned_x3f_2767_, 0);
v___x_2778_ = lean_unbox(v_val_2777_);
v_doc_2779_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_2776_, v___x_2778_);
v___x_2780_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_2779_, v___x_2768_);
return v___x_2780_;
}
else
{
lean_object* v___x_2781_; 
v___x_2781_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_2776_, v___x_2768_);
return v___x_2781_;
}
}
else
{
lean_object* v_doc_2782_; lean_object* v___x_2783_; 
v_doc_2782_ = l_Lean_Fmt_TaggedDoc_aligned(v_doc_2776_);
v___x_2783_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_2782_, v___x_2768_);
return v___x_2783_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed___lam__0___boxed(lean_object* v_lb_2784_, lean_object* v_rb_2785_, lean_object* v_isBodyAligned_2786_, lean_object* v_bodyPseudoAligned_x3f_2787_, lean_object* v___x_2788_, lean_object* v_body_2789_){
_start:
{
uint8_t v_isBodyAligned_boxed_2790_; uint8_t v___x_509__boxed_2791_; lean_object* v_res_2792_; 
v_isBodyAligned_boxed_2790_ = lean_unbox(v_isBodyAligned_2786_);
v___x_509__boxed_2791_ = lean_unbox(v___x_2788_);
v_res_2792_ = l_Lean_Fmt_Layouts_bracketed___lam__0(v_lb_2784_, v_rb_2785_, v_isBodyAligned_boxed_2790_, v_bodyPseudoAligned_x3f_2787_, v___x_509__boxed_2791_, v_body_2789_);
lean_dec(v_bodyPseudoAligned_x3f_2787_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object* v_lb_2796_, lean_object* v_body_2797_, lean_object* v_rb_2798_, lean_object* v_format_2799_){
_start:
{
uint8_t v___x_2800_; 
v___x_2800_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_body_2797_);
if (v___x_2800_ == 0)
{
lean_object* v_doc_2801_; uint8_t v___x_2802_; 
v_doc_2801_ = lean_ctor_get(v_body_2797_, 0);
v___x_2802_ = 1;
if (lean_ptr_tag(v_format_2799_) == 0)
{
uint8_t v_spacing_2803_; 
v_spacing_2803_ = lean_ctor_get_uint8(v_format_2799_, 0);
if (v_spacing_2803_ == 0)
{
uint8_t v_alwaysPropagateStickiness_2804_; uint8_t v_isBodyAligned_2805_; lean_object* v_bodyPseudoAligned_x3f_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v_f_2809_; 
v_alwaysPropagateStickiness_2804_ = lean_ctor_get_uint8(v_format_2799_, 1);
lean_dec_ref_known(v_format_2799_, 0);
lean_inc(v_doc_2801_);
v_isBodyAligned_2805_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_2801_);
lean_inc_ref(v_body_2797_);
v_bodyPseudoAligned_x3f_2806_ = l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(v_body_2797_);
v___x_2807_ = lean_box(v_isBodyAligned_2805_);
v___x_2808_ = lean_box(v___x_2802_);
lean_inc(v_bodyPseudoAligned_x3f_2806_);
lean_inc_ref(v_rb_2798_);
lean_inc_ref(v_lb_2796_);
v_f_2809_ = lean_alloc_closure((void*)(l_Lean_Fmt_Layouts_bracketed___lam__0___boxed), 6, 5);
lean_closure_set(v_f_2809_, 0, v_lb_2796_);
lean_closure_set(v_f_2809_, 1, v_rb_2798_);
lean_closure_set(v_f_2809_, 2, v___x_2807_);
lean_closure_set(v_f_2809_, 3, v_bodyPseudoAligned_x3f_2806_);
lean_closure_set(v_f_2809_, 4, v___x_2808_);
if (v_alwaysPropagateStickiness_2804_ == 0)
{
uint8_t v___x_2813_; 
lean_inc_ref(v_body_2797_);
v___x_2813_ = l_Lean_Fmt_TaggedDoc_isBracketed(v_body_2797_);
if (v___x_2813_ == 0)
{
lean_object* v___x_2814_; 
lean_dec_ref(v_f_2809_);
v___x_2814_ = l_Lean_Fmt_Layouts_bracketed___lam__0(v_lb_2796_, v_rb_2798_, v_isBodyAligned_2805_, v_bodyPseudoAligned_x3f_2806_, v___x_2802_, v_body_2797_);
lean_dec(v_bodyPseudoAligned_x3f_2806_);
return v___x_2814_;
}
else
{
lean_dec(v_bodyPseudoAligned_x3f_2806_);
lean_dec_ref(v_rb_2798_);
lean_dec_ref(v_lb_2796_);
goto v___jp_2810_;
}
}
else
{
lean_dec(v_bodyPseudoAligned_x3f_2806_);
lean_dec_ref(v_rb_2798_);
lean_dec_ref(v_lb_2796_);
goto v___jp_2810_;
}
v___jp_2810_:
{
lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2811_ = ((lean_object*)(l_Lean_Fmt_Layouts_bracketed___closed__0));
v___x_2812_ = l_Lean_Fmt_TaggedDoc_propagateStickyness(v_body_2797_, v_f_2809_, v___x_2811_);
return v___x_2812_;
}
}
else
{
lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
lean_dec_ref_known(v_format_2799_, 0);
v___x_2815_ = l_Lean_Fmt_TaggedDoc_nested(v_body_2797_);
v___x_2816_ = lean_unsigned_to_nat(3u);
v___x_2817_ = lean_mk_empty_array_with_capacity(v___x_2816_);
v___x_2818_ = lean_array_push(v___x_2817_, v_lb_2796_);
v___x_2819_ = lean_array_push(v___x_2818_, v___x_2815_);
v___x_2820_ = lean_array_push(v___x_2819_, v_rb_2798_);
v___x_2821_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_2820_);
lean_dec_ref(v___x_2820_);
return v___x_2821_;
}
}
else
{
lean_object* v_sep_2822_; uint8_t v_unindentedRb_2823_; uint8_t v_stickynessKind_2824_; lean_object* v_sparse_2826_; lean_object* v___y_2837_; lean_object* v___y_2840_; lean_object* v___y_2852_; lean_object* v___y_2864_; lean_object* v_body_2876_; uint8_t v___x_2877_; 
v_sep_2822_ = lean_ctor_get(v_format_2799_, 0);
lean_inc_ref(v_sep_2822_);
v_unindentedRb_2823_ = lean_ctor_get_uint8(v_format_2799_, sizeof(void*)*1);
v_stickynessKind_2824_ = lean_ctor_get_uint8(v_format_2799_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_format_2799_, 1);
v_body_2876_ = l_Lean_Fmt_TaggedDoc_aligned(v_body_2797_);
v___x_2877_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_sep_2822_);
if (v___x_2877_ == 0)
{
uint8_t v___x_2878_; 
v___x_2878_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_body_2876_);
if (v___x_2878_ == 0)
{
lean_object* v_doc_2879_; lean_object* v_doc_2880_; uint8_t v___x_2881_; 
v_doc_2879_ = lean_ctor_get(v_sep_2822_, 0);
v_doc_2880_ = lean_ctor_get(v_body_2876_, 0);
lean_inc(v_doc_2880_);
lean_dec_ref(v_body_2876_);
v___x_2881_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2879_);
if (v___x_2881_ == 0)
{
uint8_t v___x_2882_; 
v___x_2882_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2880_);
if (v___x_2882_ == 0)
{
lean_object* v___x_2883_; lean_object* v___x_2884_; 
lean_inc(v_doc_2879_);
v___x_2883_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2879_, v_doc_2880_);
v___x_2884_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2883_);
v___y_2864_ = v___x_2884_;
goto v___jp_2863_;
}
else
{
lean_object* v___x_2885_; 
lean_dec(v_doc_2880_);
lean_inc(v_doc_2879_);
v___x_2885_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2879_);
v___y_2864_ = v___x_2885_;
goto v___jp_2863_;
}
}
else
{
lean_object* v___x_2886_; 
v___x_2886_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2880_);
v___y_2864_ = v___x_2886_;
goto v___jp_2863_;
}
}
else
{
lean_dec_ref(v_body_2876_);
lean_inc_ref(v_sep_2822_);
v___y_2864_ = v_sep_2822_;
goto v___jp_2863_;
}
}
else
{
v___y_2864_ = v_body_2876_;
goto v___jp_2863_;
}
v___jp_2825_:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v_stickyVariant_2833_; lean_object* v_nonStickyVariant_2834_; lean_object* v___x_2835_; 
lean_inc_ref(v_sparse_2826_);
v___x_2827_ = l_Lean_Fmt_TaggedDoc_aligned(v_sparse_2826_);
v___x_2828_ = lean_unsigned_to_nat(2u);
v___x_2829_ = lean_mk_empty_array_with_capacity(v___x_2828_);
v___x_2830_ = lean_array_push(v___x_2829_, v_sparse_2826_);
v___x_2831_ = lean_array_push(v___x_2830_, v___x_2827_);
v___x_2832_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_2831_);
v_stickyVariant_2833_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_2832_, v___x_2802_);
lean_inc_ref(v_stickyVariant_2833_);
v_nonStickyVariant_2834_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_stickyVariant_2833_);
v___x_2835_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyVariant_2834_, v_stickyVariant_2833_, v_stickynessKind_2824_);
return v___x_2835_;
}
v___jp_2836_:
{
if (v_unindentedRb_2823_ == 0)
{
v_sparse_2826_ = v___y_2837_;
goto v___jp_2825_;
}
else
{
lean_object* v_sparse_2838_; 
v_sparse_2838_ = l_Lean_Fmt_TaggedDoc_unindented(v___y_2837_, v___x_2802_);
v_sparse_2826_ = v_sparse_2838_;
goto v___jp_2825_;
}
}
v___jp_2839_:
{
uint8_t v___x_2841_; 
v___x_2841_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_2840_);
if (v___x_2841_ == 0)
{
uint8_t v___x_2842_; 
v___x_2842_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_rb_2798_);
if (v___x_2842_ == 0)
{
lean_object* v_doc_2843_; lean_object* v_doc_2844_; uint8_t v___x_2845_; 
v_doc_2843_ = lean_ctor_get(v___y_2840_, 0);
lean_inc(v_doc_2843_);
lean_dec_ref(v___y_2840_);
v_doc_2844_ = lean_ctor_get(v_rb_2798_, 0);
lean_inc(v_doc_2844_);
lean_dec_ref(v_rb_2798_);
v___x_2845_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2843_);
if (v___x_2845_ == 0)
{
uint8_t v___x_2846_; 
v___x_2846_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2844_);
if (v___x_2846_ == 0)
{
lean_object* v___x_2847_; lean_object* v___x_2848_; 
v___x_2847_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2843_, v_doc_2844_);
v___x_2848_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2847_);
v___y_2837_ = v___x_2848_;
goto v___jp_2836_;
}
else
{
lean_object* v___x_2849_; 
lean_dec(v_doc_2844_);
v___x_2849_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2843_);
v___y_2837_ = v___x_2849_;
goto v___jp_2836_;
}
}
else
{
lean_object* v___x_2850_; 
lean_dec(v_doc_2843_);
v___x_2850_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2844_);
v___y_2837_ = v___x_2850_;
goto v___jp_2836_;
}
}
else
{
lean_dec_ref(v_rb_2798_);
v___y_2837_ = v___y_2840_;
goto v___jp_2836_;
}
}
else
{
lean_dec_ref(v___y_2840_);
v___y_2837_ = v_rb_2798_;
goto v___jp_2836_;
}
}
v___jp_2851_:
{
uint8_t v___x_2853_; 
v___x_2853_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_2852_);
if (v___x_2853_ == 0)
{
uint8_t v___x_2854_; 
v___x_2854_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_sep_2822_);
if (v___x_2854_ == 0)
{
lean_object* v_doc_2855_; lean_object* v_doc_2856_; uint8_t v___x_2857_; 
v_doc_2855_ = lean_ctor_get(v___y_2852_, 0);
lean_inc(v_doc_2855_);
lean_dec_ref(v___y_2852_);
v_doc_2856_ = lean_ctor_get(v_sep_2822_, 0);
lean_inc(v_doc_2856_);
lean_dec_ref(v_sep_2822_);
v___x_2857_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2855_);
if (v___x_2857_ == 0)
{
uint8_t v___x_2858_; 
v___x_2858_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2856_);
if (v___x_2858_ == 0)
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2859_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2855_, v_doc_2856_);
v___x_2860_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2859_);
v___y_2840_ = v___x_2860_;
goto v___jp_2839_;
}
else
{
lean_object* v___x_2861_; 
lean_dec(v_doc_2856_);
v___x_2861_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2855_);
v___y_2840_ = v___x_2861_;
goto v___jp_2839_;
}
}
else
{
lean_object* v___x_2862_; 
lean_dec(v_doc_2855_);
v___x_2862_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2856_);
v___y_2840_ = v___x_2862_;
goto v___jp_2839_;
}
}
else
{
lean_dec_ref(v_sep_2822_);
v___y_2840_ = v___y_2852_;
goto v___jp_2839_;
}
}
else
{
lean_dec_ref(v___y_2852_);
v___y_2840_ = v_sep_2822_;
goto v___jp_2839_;
}
}
v___jp_2863_:
{
lean_object* v___x_2865_; uint8_t v___x_2866_; 
v___x_2865_ = l_Lean_Fmt_TaggedDoc_hardNested(v___y_2864_);
v___x_2866_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_lb_2796_);
if (v___x_2866_ == 0)
{
uint8_t v___x_2867_; 
v___x_2867_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_2865_);
if (v___x_2867_ == 0)
{
lean_object* v_doc_2868_; lean_object* v_doc_2869_; uint8_t v___x_2870_; 
v_doc_2868_ = lean_ctor_get(v_lb_2796_, 0);
lean_inc(v_doc_2868_);
lean_dec_ref(v_lb_2796_);
v_doc_2869_ = lean_ctor_get(v___x_2865_, 0);
lean_inc(v_doc_2869_);
lean_dec_ref(v___x_2865_);
v___x_2870_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2868_);
if (v___x_2870_ == 0)
{
uint8_t v___x_2871_; 
v___x_2871_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2869_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; lean_object* v___x_2873_; 
v___x_2872_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2868_, v_doc_2869_);
v___x_2873_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2872_);
v___y_2852_ = v___x_2873_;
goto v___jp_2851_;
}
else
{
lean_object* v___x_2874_; 
lean_dec(v_doc_2869_);
v___x_2874_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2868_);
v___y_2852_ = v___x_2874_;
goto v___jp_2851_;
}
}
else
{
lean_object* v___x_2875_; 
lean_dec(v_doc_2868_);
v___x_2875_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2869_);
v___y_2852_ = v___x_2875_;
goto v___jp_2851_;
}
}
else
{
lean_dec_ref(v___x_2865_);
v___y_2852_ = v_lb_2796_;
goto v___jp_2851_;
}
}
else
{
lean_dec_ref(v_lb_2796_);
v___y_2852_ = v___x_2865_;
goto v___jp_2851_;
}
}
}
}
else
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; 
lean_dec_ref(v_format_2799_);
lean_dec_ref(v_body_2797_);
v___x_2887_ = lean_unsigned_to_nat(2u);
v___x_2888_ = lean_mk_empty_array_with_capacity(v___x_2887_);
v___x_2889_ = lean_array_push(v___x_2888_, v_lb_2796_);
v___x_2890_ = lean_array_push(v___x_2889_, v_rb_2798_);
v___x_2891_ = l_Lean_Fmt_Layouts_atomic(v___x_2890_);
lean_dec_ref(v___x_2890_);
return v___x_2891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_parens(lean_object* v_lbTk_2895_, lean_object* v_body_2896_, lean_object* v_rbTk_2897_){
_start:
{
lean_object* v___x_2898_; lean_object* v___x_2899_; 
v___x_2898_ = ((lean_object*)(l_Lean_Fmt_Layouts_parens___closed__0));
v___x_2899_ = l_Lean_Fmt_Layouts_bracketed(v_lbTk_2895_, v_body_2896_, v_rbTk_2897_, v___x_2898_);
return v___x_2899_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0(void){
_start:
{
uint8_t v___x_2900_; uint8_t v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; 
v___x_2900_ = 1;
v___x_2901_ = 1;
v___x_2902_ = l_Lean_Fmt_TaggedDoc_break;
v___x_2903_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
lean_ctor_set_uint8(v___x_2903_, sizeof(void*)*1, v___x_2901_);
lean_ctor_set_uint8(v___x_2903_, sizeof(void*)*1 + 1, v___x_2900_);
return v___x_2903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_parenthesizedSeq(lean_object* v_lbTk_2904_, lean_object* v_seq_2905_, lean_object* v_rbTk_2906_){
_start:
{
lean_object* v___x_2907_; lean_object* v___x_2908_; 
v___x_2907_ = lean_obj_once(&l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0, &l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0);
v___x_2908_ = l_Lean_Fmt_Layouts_bracketed(v_lbTk_2904_, v_seq_2905_, v_rbTk_2906_, v___x_2907_);
return v___x_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(uint8_t v_isComplex_2909_, lean_object* v_subAlts_2910_){
_start:
{
if (v_isComplex_2909_ == 0)
{
uint8_t v___x_2911_; lean_object* v___x_2912_; 
v___x_2911_ = 1;
v___x_2912_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_subAlts_2910_, v___x_2911_);
return v___x_2912_;
}
else
{
lean_object* v___x_2913_; 
v___x_2913_ = l_Lean_Fmt_Layouts_lines(v_subAlts_2910_);
return v___x_2913_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts___boxed(lean_object* v_isComplex_2914_, lean_object* v_subAlts_2915_){
_start:
{
uint8_t v_isComplex_boxed_2916_; lean_object* v_res_2917_; 
v_isComplex_boxed_2916_ = lean_unbox(v_isComplex_2914_);
v_res_2917_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(v_isComplex_boxed_2916_, v_subAlts_2915_);
lean_dec_ref(v_subAlts_2915_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(size_t v_sz_2918_, size_t v_i_2919_, lean_object* v_bs_2920_){
_start:
{
uint8_t v___x_2921_; 
v___x_2921_ = lean_usize_dec_lt(v_i_2919_, v_sz_2918_);
if (v___x_2921_ == 0)
{
return v_bs_2920_;
}
else
{
lean_object* v_v_2922_; lean_object* v___x_2923_; lean_object* v_bs_x27_2924_; lean_object* v___x_2925_; size_t v___x_2926_; size_t v___x_2927_; lean_object* v___x_2928_; 
v_v_2922_ = lean_array_uget(v_bs_2920_, v_i_2919_);
v___x_2923_ = lean_unsigned_to_nat(0u);
v_bs_x27_2924_ = lean_array_uset(v_bs_2920_, v_i_2919_, v___x_2923_);
v___x_2925_ = l_Lean_Fmt_TaggedDoc_nested(v_v_2922_);
v___x_2926_ = ((size_t)1ULL);
v___x_2927_ = lean_usize_add(v_i_2919_, v___x_2926_);
v___x_2928_ = lean_array_uset(v_bs_x27_2924_, v_i_2919_, v___x_2925_);
v_i_2919_ = v___x_2927_;
v_bs_2920_ = v___x_2928_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0___boxed(lean_object* v_sz_2930_, lean_object* v_i_2931_, lean_object* v_bs_2932_){
_start:
{
size_t v_sz_boxed_2933_; size_t v_i_boxed_2934_; lean_object* v_res_2935_; 
v_sz_boxed_2933_ = lean_unbox_usize(v_sz_2930_);
lean_dec(v_sz_2930_);
v_i_boxed_2934_ = lean_unbox_usize(v_i_2931_);
lean_dec(v_i_2931_);
v_res_2935_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(v_sz_boxed_2933_, v_i_boxed_2934_, v_bs_2932_);
return v_res_2935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alt(lean_object* v_subAlts_2936_, lean_object* v_arrowTk_2937_, lean_object* v_rhs_2938_, uint8_t v_isComplex_2939_){
_start:
{
uint8_t v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; uint8_t v___y_2983_; uint8_t v___x_2998_; 
v___x_2998_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_arrowTk_2937_);
if (v___x_2998_ == 0)
{
v___y_2983_ = v___x_2998_;
goto v___jp_2982_;
}
else
{
uint8_t v___x_2999_; 
v___x_2999_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_rhs_2938_);
if (v___x_2999_ == 0)
{
v___y_2983_ = v___x_2999_;
goto v___jp_2982_;
}
else
{
lean_object* v_subAlts_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
lean_dec_ref(v_rhs_2938_);
lean_dec_ref(v_arrowTk_2937_);
v_subAlts_3000_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(v_isComplex_2939_, v_subAlts_2936_);
lean_dec_ref(v_subAlts_2936_);
lean_inc_ref(v_subAlts_3000_);
v___x_3001_ = l_Lean_Fmt_TaggedDoc_flattened(v_subAlts_3000_);
v___x_3002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3001_);
lean_ctor_set(v___x_3002_, 1, v_subAlts_3000_);
return v___x_3002_;
}
}
v___jp_2940_:
{
lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v_lhs_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v_nonStickyDoc_2959_; lean_object* v_flat_2960_; lean_object* v___x_2961_; 
v___x_2944_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(v_isComplex_2939_, v___y_2943_);
lean_dec_ref(v___y_2943_);
v___x_2945_ = lean_unsigned_to_nat(2u);
v___x_2946_ = lean_mk_empty_array_with_capacity(v___x_2945_);
lean_inc_ref_n(v___x_2946_, 2);
v___x_2947_ = lean_array_push(v___x_2946_, v___x_2944_);
v___x_2948_ = lean_array_push(v___x_2947_, v_arrowTk_2937_);
v_lhs_2949_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_2948_);
lean_dec_ref(v___x_2948_);
v___x_2950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2950_, 0, v_lhs_2949_);
v___x_2951_ = l_Lean_Fmt_TaggedDoc_nl;
lean_inc_ref(v___y_2942_);
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2951_);
lean_ctor_set(v___x_2952_, 1, v___y_2942_);
lean_inc_ref(v___x_2950_);
v___x_2953_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_2950_, v___x_2952_);
v___x_2954_ = lean_box(0);
lean_inc_ref(v_rhs_2938_);
v___x_2955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2955_, 0, v_rhs_2938_);
v___x_2956_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2954_);
lean_ctor_set(v___x_2956_, 1, v___x_2955_);
lean_ctor_set(v___x_2956_, 2, v___x_2954_);
v___x_2957_ = lean_array_push(v___x_2946_, v___x_2953_);
v___x_2958_ = lean_array_push(v___x_2957_, v___x_2956_);
v_nonStickyDoc_2959_ = l_Lean_Fmt_TaggedDoc_combine(v___x_2958_);
lean_dec_ref(v___x_2958_);
lean_inc_ref(v_nonStickyDoc_2959_);
v_flat_2960_ = l_Lean_Fmt_TaggedDoc_flattened(v_nonStickyDoc_2959_);
v___x_2961_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_rhs_2938_);
if (lean_obj_tag(v___x_2961_) == 1)
{
lean_object* v_val_2962_; lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_2980_; 
v_val_2962_ = lean_ctor_get(v___x_2961_, 0);
v_isSharedCheck_2980_ = !lean_is_exclusive(v___x_2961_);
if (v_isSharedCheck_2980_ == 0)
{
v___x_2964_ = v___x_2961_;
v_isShared_2965_ = v_isSharedCheck_2980_;
goto v_resetjp_2963_;
}
else
{
lean_inc(v_val_2962_);
lean_dec(v___x_2961_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_2980_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v_stickyVariant_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2971_; 
v_stickyVariant_2966_ = lean_ctor_get(v_val_2962_, 0);
v___x_2967_ = l_Lean_Fmt_TaggedDoc_space;
lean_inc_ref(v___y_2942_);
v___x_2968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2968_, 0, v___x_2967_);
lean_ctor_set(v___x_2968_, 1, v___y_2942_);
v___x_2969_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_2950_, v___x_2968_);
lean_inc_ref(v_stickyVariant_2966_);
if (v_isShared_2965_ == 0)
{
lean_ctor_set(v___x_2964_, 0, v_stickyVariant_2966_);
v___x_2971_ = v___x_2964_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_stickyVariant_2966_);
v___x_2971_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v_stickyDoc_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v___x_2972_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2972_, 0, v___x_2954_);
lean_ctor_set(v___x_2972_, 1, v___x_2971_);
lean_ctor_set(v___x_2972_, 2, v___x_2954_);
v___x_2973_ = lean_array_push(v___x_2946_, v___x_2969_);
v___x_2974_ = lean_array_push(v___x_2973_, v___x_2972_);
v_stickyDoc_2975_ = l_Lean_Fmt_TaggedDoc_combine(v___x_2974_);
lean_dec_ref(v___x_2974_);
v___x_2976_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v_val_2962_, v___y_2941_);
lean_dec(v_val_2962_);
v___x_2977_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_nonStickyDoc_2959_, v_stickyDoc_2975_, v___x_2976_);
lean_dec(v___x_2976_);
v___x_2978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2978_, 0, v_flat_2960_);
lean_ctor_set(v___x_2978_, 1, v___x_2977_);
return v___x_2978_;
}
}
}
else
{
lean_object* v___x_2981_; 
lean_dec(v___x_2961_);
lean_dec_ref_known(v___x_2950_, 1);
lean_dec_ref(v___x_2946_);
v___x_2981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2981_, 0, v_flat_2960_);
lean_ctor_set(v___x_2981_, 1, v_nonStickyDoc_2959_);
return v___x_2981_;
}
}
v___jp_2982_:
{
lean_object* v___x_2984_; size_t v_sz_2985_; size_t v___x_2986_; lean_object* v_subAlts_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; uint8_t v___x_2991_; 
v___x_2984_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v_sz_2985_ = lean_array_size(v_subAlts_2936_);
v___x_2986_ = ((size_t)0ULL);
v_subAlts_2987_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(v_sz_2985_, v___x_2986_, v_subAlts_2936_);
v___x_2988_ = lean_array_get_size(v_subAlts_2987_);
v___x_2989_ = lean_unsigned_to_nat(1u);
v___x_2990_ = lean_nat_sub(v___x_2988_, v___x_2989_);
v___x_2991_ = lean_nat_dec_lt(v___x_2990_, v___x_2988_);
if (v___x_2991_ == 0)
{
lean_dec(v___x_2990_);
v___y_2941_ = v___y_2983_;
v___y_2942_ = v___x_2984_;
v___y_2943_ = v_subAlts_2987_;
goto v___jp_2940_;
}
else
{
lean_object* v_xs_2992_; lean_object* v_v_2993_; lean_object* v___x_2994_; lean_object* v_xs_x27_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v_xs_2992_ = lean_ensure_exclusive_array(v_subAlts_2987_);
v_v_2993_ = lean_array_fget_borrowed(v_xs_2992_, v___x_2990_);
v___x_2994_ = lean_box(0);
v_xs_x27_2995_ = lean_array_fset_exclusive_no_dec(v_xs_2992_, v___x_2990_, v___x_2994_);
v___x_2996_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_2993_);
v___x_2997_ = lean_array_fset(v_xs_x27_2995_, v___x_2990_, v___x_2996_);
lean_dec(v___x_2990_);
v___y_2941_ = v___y_2983_;
v___y_2942_ = v___x_2984_;
v___y_2943_ = v___x_2997_;
goto v___jp_2940_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alt___boxed(lean_object* v_subAlts_3003_, lean_object* v_arrowTk_3004_, lean_object* v_rhs_3005_, lean_object* v_isComplex_3006_){
_start:
{
uint8_t v_isComplex_boxed_3007_; lean_object* v_res_3008_; 
v_isComplex_boxed_3007_ = lean_unbox(v_isComplex_3006_);
v_res_3008_ = l_Lean_Fmt_Layouts_alt(v_subAlts_3003_, v_arrowTk_3004_, v_rhs_3005_, v_isComplex_boxed_3007_);
return v_res_3008_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(size_t v_sz_3009_, size_t v_i_3010_, lean_object* v_bs_3011_){
_start:
{
uint8_t v___x_3012_; 
v___x_3012_ = lean_usize_dec_lt(v_i_3010_, v_sz_3009_);
if (v___x_3012_ == 0)
{
return v_bs_3011_;
}
else
{
lean_object* v_v_3013_; lean_object* v_nonFlat_3014_; lean_object* v___x_3015_; lean_object* v_bs_x27_3016_; size_t v___x_3017_; size_t v___x_3018_; lean_object* v___x_3019_; 
v_v_3013_ = lean_array_uget_borrowed(v_bs_3011_, v_i_3010_);
v_nonFlat_3014_ = lean_ctor_get(v_v_3013_, 1);
lean_inc_ref(v_nonFlat_3014_);
v___x_3015_ = lean_unsigned_to_nat(0u);
v_bs_x27_3016_ = lean_array_uset(v_bs_3011_, v_i_3010_, v___x_3015_);
v___x_3017_ = ((size_t)1ULL);
v___x_3018_ = lean_usize_add(v_i_3010_, v___x_3017_);
v___x_3019_ = lean_array_uset(v_bs_x27_3016_, v_i_3010_, v_nonFlat_3014_);
v_i_3010_ = v___x_3018_;
v_bs_3011_ = v___x_3019_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0___boxed(lean_object* v_sz_3021_, lean_object* v_i_3022_, lean_object* v_bs_3023_){
_start:
{
size_t v_sz_boxed_3024_; size_t v_i_boxed_3025_; lean_object* v_res_3026_; 
v_sz_boxed_3024_ = lean_unbox_usize(v_sz_3021_);
lean_dec(v_sz_3021_);
v_i_boxed_3025_ = lean_unbox_usize(v_i_3022_);
lean_dec(v_i_3022_);
v_res_3026_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(v_sz_boxed_3024_, v_i_boxed_3025_, v_bs_3023_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(lean_object* v_as_3027_, size_t v_sz_3028_, size_t v_i_3029_, lean_object* v_b_3030_){
_start:
{
uint8_t v___x_3031_; 
v___x_3031_ = lean_usize_dec_lt(v_i_3029_, v_sz_3028_);
if (v___x_3031_ == 0)
{
return v_b_3030_;
}
else
{
lean_object* v_snd_3032_; lean_object* v_fst_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3078_; 
v_snd_3032_ = lean_ctor_get(v_b_3030_, 1);
v_fst_3033_ = lean_ctor_get(v_b_3030_, 0);
v_isSharedCheck_3078_ = !lean_is_exclusive(v_b_3030_);
if (v_isSharedCheck_3078_ == 0)
{
v___x_3035_ = v_b_3030_;
v_isShared_3036_ = v_isSharedCheck_3078_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_snd_3032_);
lean_inc(v_fst_3033_);
lean_dec(v_b_3030_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3078_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v_fst_3037_; lean_object* v_snd_3038_; lean_object* v___x_3040_; uint8_t v_isShared_3041_; uint8_t v_isSharedCheck_3077_; 
v_fst_3037_ = lean_ctor_get(v_snd_3032_, 0);
v_snd_3038_ = lean_ctor_get(v_snd_3032_, 1);
v_isSharedCheck_3077_ = !lean_is_exclusive(v_snd_3032_);
if (v_isSharedCheck_3077_ == 0)
{
v___x_3040_ = v_snd_3032_;
v_isShared_3041_ = v_isSharedCheck_3077_;
goto v_resetjp_3039_;
}
else
{
lean_inc(v_snd_3038_);
lean_inc(v_fst_3037_);
lean_dec(v_snd_3032_);
v___x_3040_ = lean_box(0);
v_isShared_3041_ = v_isSharedCheck_3077_;
goto v_resetjp_3039_;
}
v_resetjp_3039_:
{
lean_object* v_a_3042_; lean_object* v___y_3044_; 
v_a_3042_ = lean_array_uget_borrowed(v_as_3027_, v_i_3029_);
if (!lean_is_scalar(v_fst_3037_))
{
lean_object* v_val_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; 
v_val_3071_ = lean_ctor_get(v_fst_3037_, 0);
lean_inc(v_val_3071_);
lean_dec_ref_known(v_fst_3037_, 1);
v___x_3072_ = lean_unsigned_to_nat(2u);
v___x_3073_ = lean_mk_empty_array_with_capacity(v___x_3072_);
v___x_3074_ = lean_array_push(v___x_3073_, v_val_3071_);
lean_inc(v_fst_3033_);
v___x_3075_ = lean_array_push(v___x_3074_, v_fst_3033_);
v___x_3076_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3075_);
v___y_3044_ = v___x_3076_;
goto v___jp_3043_;
}
else
{
lean_object* v_flatSuffix_3070_; 
v_flatSuffix_3070_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_3044_ = v_flatSuffix_3070_;
goto v___jp_3043_;
}
v___jp_3043_:
{
lean_object* v_flat_3045_; lean_object* v_nonFlat_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3062_; 
v_flat_3045_ = lean_ctor_get(v_a_3042_, 0);
v_nonFlat_3046_ = lean_ctor_get(v_a_3042_, 1);
v___x_3047_ = lean_unsigned_to_nat(2u);
v___x_3048_ = lean_mk_empty_array_with_capacity(v___x_3047_);
lean_inc_ref(v_nonFlat_3046_);
lean_inc_ref_n(v___x_3048_, 2);
v___x_3049_ = lean_array_push(v___x_3048_, v_nonFlat_3046_);
v___x_3050_ = lean_array_push(v___x_3049_, v___y_3044_);
v___x_3051_ = l_Lean_Fmt_Layouts_lines(v___x_3050_);
lean_dec_ref(v___x_3050_);
lean_inc_ref(v_flat_3045_);
v___x_3052_ = lean_array_push(v___x_3048_, v_flat_3045_);
lean_inc_ref(v___x_3052_);
v___x_3053_ = lean_array_push(v___x_3052_, v_snd_3038_);
v___x_3054_ = l_Lean_Fmt_Layouts_lines(v___x_3053_);
lean_dec_ref(v___x_3053_);
v___x_3055_ = lean_array_push(v___x_3048_, v___x_3054_);
lean_inc_ref(v___x_3051_);
v___x_3056_ = lean_array_push(v___x_3055_, v___x_3051_);
v___x_3057_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3056_);
v___x_3058_ = lean_array_push(v___x_3052_, v_fst_3033_);
v___x_3059_ = l_Lean_Fmt_Layouts_lines(v___x_3058_);
lean_dec_ref(v___x_3058_);
v___x_3060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3051_);
if (v_isShared_3041_ == 0)
{
lean_ctor_set(v___x_3040_, 1, v___x_3057_);
lean_ctor_set(v___x_3040_, 0, v___x_3060_);
v___x_3062_ = v___x_3040_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v___x_3060_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v___x_3057_);
v___x_3062_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
lean_object* v___x_3064_; 
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 1, v___x_3062_);
lean_ctor_set(v___x_3035_, 0, v___x_3059_);
v___x_3064_ = v___x_3035_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3068_; 
v_reuseFailAlloc_3068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3068_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3068_, 1, v___x_3062_);
v___x_3064_ = v_reuseFailAlloc_3068_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
size_t v___x_3065_; size_t v___x_3066_; 
v___x_3065_ = ((size_t)1ULL);
v___x_3066_ = lean_usize_add(v_i_3029_, v___x_3065_);
v_i_3029_ = v___x_3066_;
v_b_3030_ = v___x_3064_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1___boxed(lean_object* v_as_3079_, lean_object* v_sz_3080_, lean_object* v_i_3081_, lean_object* v_b_3082_){
_start:
{
size_t v_sz_boxed_3083_; size_t v_i_boxed_3084_; lean_object* v_res_3085_; 
v_sz_boxed_3083_ = lean_unbox_usize(v_sz_3080_);
lean_dec(v_sz_3080_);
v_i_boxed_3084_ = lean_unbox_usize(v_i_3081_);
lean_dec(v_i_3081_);
v_res_3085_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(v_as_3079_, v_sz_boxed_3083_, v_i_boxed_3084_, v_b_3082_);
lean_dec_ref(v_as_3079_);
return v_res_3085_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_alts___closed__0(void){
_start:
{
lean_object* v_flatSuffix_3086_; lean_object* v_middle_x3f_3087_; lean_object* v___x_3088_; 
v_flatSuffix_3086_ = l_Lean_Fmt_TaggedDoc_empty;
v_middle_x3f_3087_ = lean_box(0);
v___x_3088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3088_, 0, v_middle_x3f_3087_);
lean_ctor_set(v___x_3088_, 1, v_flatSuffix_3086_);
return v___x_3088_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_alts___closed__1(void){
_start:
{
lean_object* v___x_3089_; lean_object* v_flatSuffix_3090_; lean_object* v___x_3091_; 
v___x_3089_ = lean_obj_once(&l_Lean_Fmt_Layouts_alts___closed__0, &l_Lean_Fmt_Layouts_alts___closed__0_once, _init_l_Lean_Fmt_Layouts_alts___closed__0);
v_flatSuffix_3090_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_3091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3091_, 0, v_flatSuffix_3090_);
lean_ctor_set(v___x_3091_, 1, v___x_3089_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alts(lean_object* v_alts_3092_, uint8_t v_allowFlattenedAlts_3093_){
_start:
{
if (v_allowFlattenedAlts_3093_ == 0)
{
size_t v_sz_3094_; size_t v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
v_sz_3094_ = lean_array_size(v_alts_3092_);
v___x_3095_ = ((size_t)0ULL);
v___x_3096_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(v_sz_3094_, v___x_3095_, v_alts_3092_);
v___x_3097_ = l_Lean_Fmt_Layouts_lines(v___x_3096_);
lean_dec_ref(v___x_3096_);
v___x_3098_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_3097_);
return v___x_3098_;
}
else
{
lean_object* v___x_3099_; lean_object* v___x_3100_; size_t v_sz_3101_; size_t v___x_3102_; lean_object* v___x_3103_; lean_object* v_snd_3104_; lean_object* v_snd_3105_; lean_object* v___x_3106_; 
v___x_3099_ = l_Array_reverse___redArg(v_alts_3092_);
v___x_3100_ = lean_obj_once(&l_Lean_Fmt_Layouts_alts___closed__1, &l_Lean_Fmt_Layouts_alts___closed__1_once, _init_l_Lean_Fmt_Layouts_alts___closed__1);
v_sz_3101_ = lean_array_size(v___x_3099_);
v___x_3102_ = ((size_t)0ULL);
v___x_3103_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(v___x_3099_, v_sz_3101_, v___x_3102_, v___x_3100_);
lean_dec_ref(v___x_3099_);
v_snd_3104_ = lean_ctor_get(v___x_3103_, 1);
lean_inc(v_snd_3104_);
lean_dec_ref(v___x_3103_);
v_snd_3105_ = lean_ctor_get(v_snd_3104_, 1);
lean_inc(v_snd_3105_);
lean_dec(v_snd_3104_);
v___x_3106_ = l_Lean_Fmt_TaggedDoc_withPosition(v_snd_3105_);
return v___x_3106_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alts___boxed(lean_object* v_alts_3107_, lean_object* v_allowFlattenedAlts_3108_){
_start:
{
uint8_t v_allowFlattenedAlts_boxed_3109_; lean_object* v_res_3110_; 
v_allowFlattenedAlts_boxed_3109_ = lean_unbox(v_allowFlattenedAlts_3108_);
v_res_3110_ = l_Lean_Fmt_Layouts_alts(v_alts_3107_, v_allowFlattenedAlts_boxed_3109_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl(uint8_t v_x_3111_){
_start:
{
lean_object* v___x_3112_; lean_object* v___x_3113_; 
v___x_3112_ = lean_box(v_x_3111_);
v___x_3113_ = lean_obj_tag_nat(v___x_3112_);
lean_dec(v___x_3112_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl___boxed(lean_object* v_x_3114_){
_start:
{
uint8_t v_x_4__boxed_3115_; lean_object* v_res_3116_; 
v_x_4__boxed_3115_ = lean_unbox(v_x_3114_);
v_res_3116_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl(v_x_4__boxed_3115_);
return v_res_3116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg(lean_object* v_k_3117_){
_start:
{
lean_inc(v_k_3117_);
return v_k_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg___boxed(lean_object* v_k_3118_){
_start:
{
lean_object* v_res_3119_; 
v_res_3119_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg(v_k_3118_);
lean_dec(v_k_3118_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim(lean_object* v_motive_3120_, lean_object* v_ctorIdx_3121_, uint8_t v_t_3122_, lean_object* v_h_3123_, lean_object* v_k_3124_){
_start:
{
lean_inc(v_k_3124_);
return v_k_3124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___boxed(lean_object* v_motive_3125_, lean_object* v_ctorIdx_3126_, lean_object* v_t_3127_, lean_object* v_h_3128_, lean_object* v_k_3129_){
_start:
{
uint8_t v_t_boxed_3130_; lean_object* v_res_3131_; 
v_t_boxed_3130_ = lean_unbox(v_t_3127_);
v_res_3131_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim(v_motive_3125_, v_ctorIdx_3126_, v_t_boxed_3130_, v_h_3128_, v_k_3129_);
lean_dec(v_k_3129_);
lean_dec(v_ctorIdx_3126_);
return v_res_3131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg(lean_object* v_sticky_3132_){
_start:
{
lean_inc(v_sticky_3132_);
return v_sticky_3132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3133_){
_start:
{
lean_object* v_res_3134_; 
v_res_3134_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg(v_sticky_3133_);
lean_dec(v_sticky_3133_);
return v_res_3134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim(lean_object* v_motive_3135_, uint8_t v_t_3136_, lean_object* v_h_3137_, lean_object* v_sticky_3138_){
_start:
{
lean_inc(v_sticky_3138_);
return v_sticky_3138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___boxed(lean_object* v_motive_3139_, lean_object* v_t_3140_, lean_object* v_h_3141_, lean_object* v_sticky_3142_){
_start:
{
uint8_t v_t_boxed_3143_; lean_object* v_res_3144_; 
v_t_boxed_3143_ = lean_unbox(v_t_3140_);
v_res_3144_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim(v_motive_3139_, v_t_boxed_3143_, v_h_3141_, v_sticky_3142_);
lean_dec(v_sticky_3142_);
return v_res_3144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3145_){
_start:
{
lean_inc(v_nonSticky_3145_);
return v_nonSticky_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3146_){
_start:
{
lean_object* v_res_3147_; 
v_res_3147_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg(v_nonSticky_3146_);
lean_dec(v_nonSticky_3146_);
return v_res_3147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim(lean_object* v_motive_3148_, uint8_t v_t_3149_, lean_object* v_h_3150_, lean_object* v_nonSticky_3151_){
_start:
{
lean_inc(v_nonSticky_3151_);
return v_nonSticky_3151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___boxed(lean_object* v_motive_3152_, lean_object* v_t_3153_, lean_object* v_h_3154_, lean_object* v_nonSticky_3155_){
_start:
{
uint8_t v_t_boxed_3156_; lean_object* v_res_3157_; 
v_t_boxed_3156_ = lean_unbox(v_t_3153_);
v_res_3157_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim(v_motive_3152_, v_t_boxed_3156_, v_h_3154_, v_nonSticky_3155_);
lean_dec(v_nonSticky_3155_);
return v_res_3157_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0(void){
_start:
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3158_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_3159_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_3160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3159_);
lean_ctor_set(v___x_3160_, 1, v___x_3158_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object* v_keywordTk_3161_, lean_object* v_seq_3162_, uint8_t v_format_3163_){
_start:
{
lean_object* v___x_3164_; uint8_t v___x_3165_; lean_object* v_doc_3166_; 
v___x_3164_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3165_ = 1;
v_doc_3166_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_keywordTk_3161_, v___x_3164_, v_seq_3162_, v___x_3165_);
if (v_format_3163_ == 0)
{
lean_object* v___x_3167_; uint8_t v___x_3168_; lean_object* v___x_3169_; 
lean_inc_ref(v_doc_3166_);
v___x_3167_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_doc_3166_);
v___x_3168_ = 1;
v___x_3169_ = l_Lean_Fmt_TaggedDoc_sticky(v___x_3167_, v_doc_3166_, v___x_3168_);
return v___x_3169_;
}
else
{
lean_object* v___x_3170_; 
v___x_3170_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_doc_3166_);
return v___x_3170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq___boxed(lean_object* v_keywordTk_3171_, lean_object* v_seq_3172_, lean_object* v_format_3173_){
_start:
{
uint8_t v_format_boxed_3174_; lean_object* v_res_3175_; 
v_format_boxed_3174_ = lean_unbox(v_format_3173_);
v_res_3175_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_keywordTk_3171_, v_seq_3172_, v_format_boxed_3174_);
return v_res_3175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl(uint8_t v_x_3176_){
_start:
{
lean_object* v___x_3177_; lean_object* v___x_3178_; 
v___x_3177_ = lean_box(v_x_3176_);
v___x_3178_ = lean_obj_tag_nat(v___x_3177_);
lean_dec(v___x_3177_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl___boxed(lean_object* v_x_3179_){
_start:
{
uint8_t v_x_4__boxed_3180_; lean_object* v_res_3181_; 
v_x_4__boxed_3180_ = lean_unbox(v_x_3179_);
v_res_3181_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl(v_x_4__boxed_3180_);
return v_res_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg(lean_object* v_k_3182_){
_start:
{
lean_inc(v_k_3182_);
return v_k_3182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg___boxed(lean_object* v_k_3183_){
_start:
{
lean_object* v_res_3184_; 
v_res_3184_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg(v_k_3183_);
lean_dec(v_k_3183_);
return v_res_3184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim(lean_object* v_motive_3185_, lean_object* v_ctorIdx_3186_, uint8_t v_t_3187_, lean_object* v_h_3188_, lean_object* v_k_3189_){
_start:
{
lean_inc(v_k_3189_);
return v_k_3189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___boxed(lean_object* v_motive_3190_, lean_object* v_ctorIdx_3191_, lean_object* v_t_3192_, lean_object* v_h_3193_, lean_object* v_k_3194_){
_start:
{
uint8_t v_t_boxed_3195_; lean_object* v_res_3196_; 
v_t_boxed_3195_ = lean_unbox(v_t_3192_);
v_res_3196_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim(v_motive_3190_, v_ctorIdx_3191_, v_t_boxed_3195_, v_h_3193_, v_k_3194_);
lean_dec(v_k_3194_);
lean_dec(v_ctorIdx_3191_);
return v_res_3196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg(lean_object* v_sticky_3197_){
_start:
{
lean_inc(v_sticky_3197_);
return v_sticky_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3198_){
_start:
{
lean_object* v_res_3199_; 
v_res_3199_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg(v_sticky_3198_);
lean_dec(v_sticky_3198_);
return v_res_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim(lean_object* v_motive_3200_, uint8_t v_t_3201_, lean_object* v_h_3202_, lean_object* v_sticky_3203_){
_start:
{
lean_inc(v_sticky_3203_);
return v_sticky_3203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___boxed(lean_object* v_motive_3204_, lean_object* v_t_3205_, lean_object* v_h_3206_, lean_object* v_sticky_3207_){
_start:
{
uint8_t v_t_boxed_3208_; lean_object* v_res_3209_; 
v_t_boxed_3208_ = lean_unbox(v_t_3205_);
v_res_3209_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim(v_motive_3204_, v_t_boxed_3208_, v_h_3206_, v_sticky_3207_);
lean_dec(v_sticky_3207_);
return v_res_3209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3210_){
_start:
{
lean_inc(v_nonSticky_3210_);
return v_nonSticky_3210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg(v_nonSticky_3211_);
lean_dec(v_nonSticky_3211_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim(lean_object* v_motive_3213_, uint8_t v_t_3214_, lean_object* v_h_3215_, lean_object* v_nonSticky_3216_){
_start:
{
lean_inc(v_nonSticky_3216_);
return v_nonSticky_3216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___boxed(lean_object* v_motive_3217_, lean_object* v_t_3218_, lean_object* v_h_3219_, lean_object* v_nonSticky_3220_){
_start:
{
uint8_t v_t_boxed_3221_; lean_object* v_res_3222_; 
v_t_boxed_3221_ = lean_unbox(v_t_3218_);
v_res_3222_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim(v_motive_3217_, v_t_boxed_3221_, v_h_3219_, v_nonSticky_3220_);
lean_dec(v_nonSticky_3220_);
return v_res_3222_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0(void){
_start:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3223_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_3224_ = l_Lean_Fmt_TaggedDoc_space;
v___x_3225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3224_);
lean_ctor_set(v___x_3225_, 1, v___x_3223_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object* v_keyword_3226_, lean_object* v_term_3227_, uint8_t v_format_3228_){
_start:
{
uint8_t v___x_3229_; 
v___x_3229_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_term_3227_);
if (v___x_3229_ == 0)
{
uint8_t v___x_3230_; lean_object* v___y_3232_; uint8_t v___x_3264_; 
v___x_3230_ = 1;
lean_inc_ref(v_term_3227_);
v___x_3264_ = l_Lean_Fmt_Layouts_permitDenseLayout(v_term_3227_, v___x_3229_);
if (v___x_3264_ == 0)
{
lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; 
lean_inc_ref(v_keyword_3226_);
v___x_3265_ = l_Lean_Fmt_TaggedDoc_hardNested(v_keyword_3226_);
v___x_3266_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
lean_inc_ref(v_term_3227_);
v___x_3267_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3265_, v___x_3266_, v_term_3227_, v___x_3230_);
v___x_3268_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3267_);
v___y_3232_ = v___x_3268_;
goto v___jp_3231_;
}
else
{
lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; 
lean_inc_ref(v_keyword_3226_);
v___x_3269_ = l_Lean_Fmt_TaggedDoc_hardNested(v_keyword_3226_);
v___x_3270_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0);
lean_inc_ref(v_term_3227_);
v___x_3271_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3269_, v___x_3270_, v_term_3227_, v___x_3230_);
v___y_3232_ = v___x_3271_;
goto v___jp_3231_;
}
v___jp_3231_:
{
if (v_format_3228_ == 0)
{
lean_object* v___x_3233_; 
lean_inc_ref(v_term_3227_);
v___x_3233_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_term_3227_);
if (lean_obj_tag(v___x_3233_) == 1)
{
lean_object* v_val_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3258_; 
v_val_3234_ = lean_ctor_get(v___x_3233_, 0);
v_isSharedCheck_3258_ = !lean_is_exclusive(v___x_3233_);
if (v_isSharedCheck_3258_ == 0)
{
v___x_3236_ = v___x_3233_;
v_isShared_3237_ = v_isSharedCheck_3258_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_val_3234_);
lean_dec(v___x_3233_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3258_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
uint8_t v_kind_3238_; 
v_kind_3238_ = lean_ctor_get_uint8(v_val_3234_, sizeof(void*)*1);
lean_dec(v_val_3234_);
if (v_kind_3238_ == 1)
{
lean_object* v___x_3239_; lean_object* v___x_3241_; 
v___x_3239_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3226_);
if (v_isShared_3237_ == 0)
{
lean_ctor_set(v___x_3236_, 0, v___x_3239_);
v___x_3241_ = v___x_3236_;
goto v_reusejp_3240_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v___x_3239_);
v___x_3241_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3240_;
}
v_reusejp_3240_:
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
v___x_3242_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3243_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3241_, v___x_3242_);
v___x_3244_ = lean_box(0);
v___x_3245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3245_, 0, v_term_3227_);
v___x_3246_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3246_, 0, v___x_3244_);
lean_ctor_set(v___x_3246_, 1, v___x_3245_);
lean_ctor_set(v___x_3246_, 2, v___x_3244_);
v___x_3247_ = lean_unsigned_to_nat(2u);
v___x_3248_ = lean_mk_empty_array_with_capacity(v___x_3247_);
v___x_3249_ = lean_array_push(v___x_3248_, v___x_3243_);
v___x_3250_ = lean_array_push(v___x_3249_, v___x_3246_);
v___x_3251_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3250_);
lean_dec_ref(v___x_3250_);
v___x_3252_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_3232_, v___x_3251_, v_kind_3238_);
return v___x_3252_;
}
}
else
{
lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; 
lean_del_object(v___x_3236_);
v___x_3254_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3226_);
v___x_3255_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3256_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3254_, v___x_3255_, v_term_3227_, v___x_3230_);
v___x_3257_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_3232_, v___x_3256_, v_kind_3238_);
return v___x_3257_;
}
}
}
else
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; uint8_t v___x_3262_; lean_object* v___x_3263_; 
lean_dec(v___x_3233_);
v___x_3259_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3226_);
v___x_3260_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3261_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3259_, v___x_3260_, v_term_3227_, v___x_3230_);
v___x_3262_ = 0;
v___x_3263_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_3232_, v___x_3261_, v___x_3262_);
return v___x_3263_;
}
}
else
{
lean_dec_ref(v_term_3227_);
lean_dec_ref(v_keyword_3226_);
return v___y_3232_;
}
}
}
else
{
uint8_t v___x_3272_; 
lean_dec_ref(v_term_3227_);
v___x_3272_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_keyword_3226_);
if (v___x_3272_ == 0)
{
if (v_format_3228_ == 0)
{
lean_object* v___x_3273_; uint8_t v___x_3274_; lean_object* v___x_3275_; 
lean_inc_ref(v_keyword_3226_);
v___x_3273_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3226_);
v___x_3274_ = 0;
v___x_3275_ = l_Lean_Fmt_TaggedDoc_sticky(v_keyword_3226_, v___x_3273_, v___x_3274_);
return v___x_3275_;
}
else
{
return v_keyword_3226_;
}
}
else
{
lean_object* v___x_3276_; 
lean_dec_ref(v_keyword_3226_);
v___x_3276_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_3276_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm___boxed(lean_object* v_keyword_3277_, lean_object* v_term_3278_, lean_object* v_format_3279_){
_start:
{
uint8_t v_format_boxed_3280_; lean_object* v_res_3281_; 
v_format_boxed_3280_ = lean_unbox(v_format_3279_);
v_res_3281_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_keyword_3277_, v_term_3278_, v_format_boxed_3280_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl(uint8_t v_x_3282_){
_start:
{
lean_object* v___x_3283_; lean_object* v___x_3284_; 
v___x_3283_ = lean_box(v_x_3282_);
v___x_3284_ = lean_obj_tag_nat(v___x_3283_);
lean_dec(v___x_3283_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl___boxed(lean_object* v_x_3285_){
_start:
{
uint8_t v_x_4__boxed_3286_; lean_object* v_res_3287_; 
v_x_4__boxed_3286_ = lean_unbox(v_x_3285_);
v_res_3287_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl(v_x_4__boxed_3286_);
return v_res_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg(lean_object* v_k_3288_){
_start:
{
lean_inc(v_k_3288_);
return v_k_3288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg___boxed(lean_object* v_k_3289_){
_start:
{
lean_object* v_res_3290_; 
v_res_3290_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg(v_k_3289_);
lean_dec(v_k_3289_);
return v_res_3290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim(lean_object* v_motive_3291_, lean_object* v_ctorIdx_3292_, uint8_t v_t_3293_, lean_object* v_h_3294_, lean_object* v_k_3295_){
_start:
{
lean_inc(v_k_3295_);
return v_k_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___boxed(lean_object* v_motive_3296_, lean_object* v_ctorIdx_3297_, lean_object* v_t_3298_, lean_object* v_h_3299_, lean_object* v_k_3300_){
_start:
{
uint8_t v_t_boxed_3301_; lean_object* v_res_3302_; 
v_t_boxed_3301_ = lean_unbox(v_t_3298_);
v_res_3302_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim(v_motive_3296_, v_ctorIdx_3297_, v_t_boxed_3301_, v_h_3299_, v_k_3300_);
lean_dec(v_k_3300_);
lean_dec(v_ctorIdx_3297_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg(lean_object* v_sticky_3303_){
_start:
{
lean_inc(v_sticky_3303_);
return v_sticky_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3304_){
_start:
{
lean_object* v_res_3305_; 
v_res_3305_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg(v_sticky_3304_);
lean_dec(v_sticky_3304_);
return v_res_3305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim(lean_object* v_motive_3306_, uint8_t v_t_3307_, lean_object* v_h_3308_, lean_object* v_sticky_3309_){
_start:
{
lean_inc(v_sticky_3309_);
return v_sticky_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___boxed(lean_object* v_motive_3310_, lean_object* v_t_3311_, lean_object* v_h_3312_, lean_object* v_sticky_3313_){
_start:
{
uint8_t v_t_boxed_3314_; lean_object* v_res_3315_; 
v_t_boxed_3314_ = lean_unbox(v_t_3311_);
v_res_3315_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim(v_motive_3310_, v_t_boxed_3314_, v_h_3312_, v_sticky_3313_);
lean_dec(v_sticky_3313_);
return v_res_3315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3316_){
_start:
{
lean_inc(v_nonSticky_3316_);
return v_nonSticky_3316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3317_){
_start:
{
lean_object* v_res_3318_; 
v_res_3318_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg(v_nonSticky_3317_);
lean_dec(v_nonSticky_3317_);
return v_res_3318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim(lean_object* v_motive_3319_, uint8_t v_t_3320_, lean_object* v_h_3321_, lean_object* v_nonSticky_3322_){
_start:
{
lean_inc(v_nonSticky_3322_);
return v_nonSticky_3322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___boxed(lean_object* v_motive_3323_, lean_object* v_t_3324_, lean_object* v_h_3325_, lean_object* v_nonSticky_3326_){
_start:
{
uint8_t v_t_boxed_3327_; lean_object* v_res_3328_; 
v_t_boxed_3327_ = lean_unbox(v_t_3324_);
v_res_3328_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim(v_motive_3323_, v_t_boxed_3327_, v_h_3325_, v_nonSticky_3326_);
lean_dec(v_nonSticky_3326_);
return v_res_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts(lean_object* v_keyword_3329_, lean_object* v_alts_3330_, uint8_t v_format_3331_){
_start:
{
uint8_t v___x_3332_; lean_object* v_alts_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v_nonStickyDoc_3338_; 
v___x_3332_ = 1;
v_alts_3333_ = l_Lean_Fmt_Layouts_alts(v_alts_3330_, v___x_3332_);
v___x_3334_ = lean_unsigned_to_nat(2u);
v___x_3335_ = lean_mk_empty_array_with_capacity(v___x_3334_);
lean_inc_ref(v_keyword_3329_);
lean_inc_ref(v___x_3335_);
v___x_3336_ = lean_array_push(v___x_3335_, v_keyword_3329_);
lean_inc_ref(v_alts_3333_);
v___x_3337_ = lean_array_push(v___x_3336_, v_alts_3333_);
v_nonStickyDoc_3338_ = l_Lean_Fmt_Layouts_lines(v___x_3337_);
lean_dec_ref(v___x_3337_);
if (v_format_3331_ == 0)
{
lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v_stickyDoc_3342_; uint8_t v___x_3343_; lean_object* v___x_3344_; 
v___x_3339_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3329_);
v___x_3340_ = lean_array_push(v___x_3335_, v___x_3339_);
v___x_3341_ = lean_array_push(v___x_3340_, v_alts_3333_);
v_stickyDoc_3342_ = l_Lean_Fmt_Layouts_lines(v___x_3341_);
lean_dec_ref(v___x_3341_);
v___x_3343_ = 0;
v___x_3344_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyDoc_3338_, v_stickyDoc_3342_, v___x_3343_);
return v___x_3344_;
}
else
{
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_alts_3333_);
lean_dec_ref(v_keyword_3329_);
return v_nonStickyDoc_3338_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts___boxed(lean_object* v_keyword_3345_, lean_object* v_alts_3346_, lean_object* v_format_3347_){
_start:
{
uint8_t v_format_boxed_3348_; lean_object* v_res_3349_; 
v_format_boxed_3348_ = lean_unbox(v_format_3347_);
v_res_3349_ = l_Lean_Fmt_Layouts_keywordPrefixedAlts(v_keyword_3345_, v_alts_3346_, v_format_boxed_3348_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl(lean_object* v_x_3350_){
_start:
{
lean_object* v___x_3351_; 
v___x_3351_ = lean_obj_tag_nat(v_x_3350_);
return v___x_3351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl___boxed(lean_object* v_x_3352_){
_start:
{
lean_object* v_res_3353_; 
v_res_3353_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl(v_x_3352_);
lean_dec_ref(v_x_3352_);
return v_res_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(lean_object* v_t_3354_, lean_object* v_k_3355_){
_start:
{
lean_object* v_sepArrayFormat_3356_; lean_object* v___x_3357_; 
v_sepArrayFormat_3356_ = lean_ctor_get(v_t_3354_, 0);
lean_inc_ref(v_sepArrayFormat_3356_);
lean_dec_ref(v_t_3354_);
v___x_3357_ = lean_apply_1(v_k_3355_, v_sepArrayFormat_3356_);
return v___x_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim(lean_object* v_motive_3358_, lean_object* v_ctorIdx_3359_, lean_object* v_t_3360_, lean_object* v_h_3361_, lean_object* v_k_3362_){
_start:
{
lean_object* v___x_3363_; 
v___x_3363_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3360_, v_k_3362_);
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___boxed(lean_object* v_motive_3364_, lean_object* v_ctorIdx_3365_, lean_object* v_t_3366_, lean_object* v_h_3367_, lean_object* v_k_3368_){
_start:
{
lean_object* v_res_3369_; 
v_res_3369_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim(v_motive_3364_, v_ctorIdx_3365_, v_t_3366_, v_h_3367_, v_k_3368_);
lean_dec(v_ctorIdx_3365_);
return v_res_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sticky_elim___redArg(lean_object* v_t_3370_, lean_object* v_sticky_3371_){
_start:
{
lean_object* v___x_3372_; 
v___x_3372_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3370_, v_sticky_3371_);
return v___x_3372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sticky_elim(lean_object* v_motive_3373_, lean_object* v_t_3374_, lean_object* v_h_3375_, lean_object* v_sticky_3376_){
_start:
{
lean_object* v___x_3377_; 
v___x_3377_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3374_, v_sticky_3376_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_nonSticky_elim___redArg(lean_object* v_t_3378_, lean_object* v_nonSticky_3379_){
_start:
{
lean_object* v___x_3380_; 
v___x_3380_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3378_, v_nonSticky_3379_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_nonSticky_elim(lean_object* v_motive_3381_, lean_object* v_t_3382_, lean_object* v_h_3383_, lean_object* v_nonSticky_3384_){
_start:
{
lean_object* v___x_3385_; 
v___x_3385_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3382_, v_nonSticky_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(lean_object* v_x_3386_){
_start:
{
if (lean_ptr_tag(v_x_3386_) == 0)
{
uint8_t v___x_3387_; 
v___x_3387_ = 1;
return v___x_3387_;
}
else
{
uint8_t v___x_3388_; 
v___x_3388_ = 0;
return v___x_3388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky___boxed(lean_object* v_x_3389_){
_start:
{
uint8_t v_res_3390_; lean_object* v_r_3391_; 
v_res_3390_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(v_x_3389_);
lean_dec_ref(v_x_3389_);
v_r_3391_ = lean_box(v_res_3390_);
return v_r_3391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat(lean_object* v_x_3392_){
_start:
{
lean_object* v_sepArrayFormat_3393_; 
v_sepArrayFormat_3393_ = lean_ctor_get(v_x_3392_, 0);
lean_inc_ref(v_sepArrayFormat_3393_);
return v_sepArrayFormat_3393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat___boxed(lean_object* v_x_3394_){
_start:
{
lean_object* v_res_3395_; 
v_res_3395_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat(v_x_3394_);
lean_dec_ref(v_x_3394_);
return v_res_3395_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0(void){
_start:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v___x_3396_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_3397_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_3398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3397_);
lean_ctor_set(v___x_3398_, 1, v___x_3396_);
return v___x_3398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray(lean_object* v_sep_3399_, lean_object* v_keyword_3400_, lean_object* v_sepArray_3401_, lean_object* v_format_3402_){
_start:
{
lean_object* v___y_3404_; lean_object* v___y_3405_; lean_object* v___y_3406_; lean_object* v___x_3441_; lean_object* v___y_3443_; uint8_t v___y_3444_; lean_object* v___y_3449_; uint8_t v___y_3450_; lean_object* v___y_3466_; lean_object* v_sepArrayFormat_3470_; 
v___x_3441_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_sepArrayFormat_3470_ = lean_ctor_get(v_format_3402_, 0);
lean_inc_ref(v_sepArrayFormat_3470_);
v___y_3466_ = v_sepArrayFormat_3470_;
goto v___jp_3465_;
v___jp_3403_:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v_nonStickyDoc_3430_; uint8_t v___x_3431_; 
lean_inc_ref(v_keyword_3400_);
v___x_3407_ = l_Lean_Fmt_TaggedDoc_hardNested(v_keyword_3400_);
v___x_3408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3408_, 0, v___x_3407_);
v___x_3409_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0);
lean_inc_ref(v___x_3408_);
v___x_3410_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3408_, v___x_3409_);
v___x_3411_ = lean_box(0);
lean_inc_ref(v___y_3404_);
lean_inc_ref(v_sep_3399_);
v___x_3412_ = l_Lean_Fmt_Layouts_sepArray(v_sep_3399_, v___y_3406_, v___y_3404_);
lean_dec_ref(v___y_3406_);
v___x_3413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3412_);
v___x_3414_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3411_);
lean_ctor_set(v___x_3414_, 1, v___x_3413_);
lean_ctor_set(v___x_3414_, 2, v___x_3411_);
v___x_3415_ = lean_unsigned_to_nat(2u);
v___x_3416_ = lean_mk_empty_array_with_capacity(v___x_3415_);
lean_inc_ref_n(v___x_3416_, 3);
v___x_3417_ = lean_array_push(v___x_3416_, v___x_3410_);
v___x_3418_ = lean_array_push(v___x_3417_, v___x_3414_);
v___x_3419_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3418_);
lean_dec_ref(v___x_3418_);
v___x_3420_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0);
v___x_3421_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3408_, v___x_3420_);
v___x_3422_ = l_Lean_Fmt_Layouts_sepArray(v_sep_3399_, v___y_3405_, v___y_3404_);
lean_dec_ref(v___y_3405_);
v___x_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3422_);
v___x_3424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3411_);
lean_ctor_set(v___x_3424_, 1, v___x_3423_);
lean_ctor_set(v___x_3424_, 2, v___x_3411_);
v___x_3425_ = lean_array_push(v___x_3416_, v___x_3421_);
lean_inc_ref(v___x_3424_);
v___x_3426_ = lean_array_push(v___x_3425_, v___x_3424_);
v___x_3427_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3426_);
lean_dec_ref(v___x_3426_);
v___x_3428_ = lean_array_push(v___x_3416_, v___x_3419_);
v___x_3429_ = lean_array_push(v___x_3428_, v___x_3427_);
v_nonStickyDoc_3430_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3429_);
v___x_3431_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(v_format_3402_);
lean_dec_ref(v_format_3402_);
if (v___x_3431_ == 0)
{
lean_dec_ref_known(v___x_3424_, 3);
lean_dec_ref(v___x_3416_);
lean_dec_ref(v_keyword_3400_);
return v_nonStickyDoc_3430_;
}
else
{
lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v_stickyDoc_3438_; uint8_t v___x_3439_; lean_object* v___x_3440_; 
v___x_3432_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3400_);
v___x_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3432_);
v___x_3434_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3435_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3433_, v___x_3434_);
v___x_3436_ = lean_array_push(v___x_3416_, v___x_3435_);
v___x_3437_ = lean_array_push(v___x_3436_, v___x_3424_);
v_stickyDoc_3438_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3437_);
lean_dec_ref(v___x_3437_);
v___x_3439_ = 0;
v___x_3440_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyDoc_3430_, v_stickyDoc_3438_, v___x_3439_);
return v___x_3440_;
}
}
v___jp_3442_:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v___x_3445_ = lean_unsigned_to_nat(0u);
v___x_3446_ = lean_array_get(v___x_3441_, v___y_3443_, v___x_3445_);
lean_dec_ref(v___y_3443_);
v___x_3447_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_keyword_3400_, v___x_3446_, v___y_3444_);
return v___x_3447_;
}
v___jp_3448_:
{
lean_object* v_sepArray_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; uint8_t v___x_3454_; 
lean_inc_ref(v_sep_3399_);
v_sepArray_3451_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_3399_, v_sepArray_3401_, v___y_3450_);
v___x_3452_ = lean_array_get_size(v_sepArray_3451_);
v___x_3453_ = lean_unsigned_to_nat(1u);
v___x_3454_ = lean_nat_dec_eq(v___x_3452_, v___x_3453_);
if (v___x_3454_ == 0)
{
lean_object* v___x_3455_; uint8_t v___x_3456_; 
v___x_3455_ = lean_unsigned_to_nat(0u);
v___x_3456_ = lean_nat_dec_lt(v___x_3455_, v___x_3452_);
if (v___x_3456_ == 0)
{
lean_inc_ref(v_sepArray_3451_);
v___y_3404_ = v___y_3449_;
v___y_3405_ = v_sepArray_3451_;
v___y_3406_ = v_sepArray_3451_;
goto v___jp_3403_;
}
else
{
lean_object* v_v_3457_; lean_object* v___x_3458_; lean_object* v_xs_x27_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; 
v_v_3457_ = lean_array_fget_borrowed(v_sepArray_3451_, v___x_3455_);
v___x_3458_ = lean_box(0);
lean_inc_ref(v_sepArray_3451_);
v_xs_x27_3459_ = lean_array_fset(v_sepArray_3451_, v___x_3455_, v___x_3458_);
lean_inc(v_v_3457_);
v___x_3460_ = l_Lean_Fmt_TaggedDoc_flattened(v_v_3457_);
v___x_3461_ = lean_array_fset(v_xs_x27_3459_, v___x_3455_, v___x_3460_);
v___y_3404_ = v___y_3449_;
v___y_3405_ = v_sepArray_3451_;
v___y_3406_ = v___x_3461_;
goto v___jp_3403_;
}
}
else
{
uint8_t v___x_3462_; 
lean_dec_ref(v___y_3449_);
lean_dec_ref(v_sep_3399_);
v___x_3462_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(v_format_3402_);
lean_dec_ref(v_format_3402_);
if (v___x_3462_ == 0)
{
uint8_t v___x_3463_; 
v___x_3463_ = 1;
v___y_3443_ = v_sepArray_3451_;
v___y_3444_ = v___x_3463_;
goto v___jp_3442_;
}
else
{
uint8_t v___x_3464_; 
v___x_3464_ = 0;
v___y_3443_ = v_sepArray_3451_;
v___y_3444_ = v___x_3464_;
goto v___jp_3442_;
}
}
}
v___jp_3465_:
{
switch(lean_ptr_tag(v___y_3466_))
{
case 1:
{
uint8_t v_trailingSep_3467_; 
v_trailingSep_3467_ = lean_ctor_get_uint8(v___y_3466_, sizeof(void*)*1 + 1);
v___y_3449_ = v___y_3466_;
v___y_3450_ = v_trailingSep_3467_;
goto v___jp_3448_;
}
case 3:
{
uint8_t v_trailingSep_3468_; 
v_trailingSep_3468_ = lean_ctor_get_uint8(v___y_3466_, sizeof(void*)*1);
v___y_3449_ = v___y_3466_;
v___y_3450_ = v_trailingSep_3468_;
goto v___jp_3448_;
}
default: 
{
uint8_t v_trailingSep_3469_; 
v_trailingSep_3469_ = lean_ctor_get_uint8(v___y_3466_, sizeof(void*)*2);
v___y_3449_ = v___y_3466_;
v___y_3450_ = v_trailingSep_3469_;
goto v___jp_3448_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray___boxed(lean_object* v_sep_3471_, lean_object* v_keyword_3472_, lean_object* v_sepArray_3473_, lean_object* v_format_3474_){
_start:
{
lean_object* v_res_3475_; 
v_res_3475_ = l_Lean_Fmt_Layouts_keywordPrefixedSepArray(v_sep_3471_, v_keyword_3472_, v_sepArray_3473_, v_format_3474_);
lean_dec_ref(v_sepArray_3473_);
return v_res_3475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl(uint8_t v_x_3476_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; 
v___x_3477_ = lean_box(v_x_3476_);
v___x_3478_ = lean_obj_tag_nat(v___x_3477_);
lean_dec(v___x_3477_);
return v___x_3478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl___boxed(lean_object* v_x_3479_){
_start:
{
uint8_t v_x_4__boxed_3480_; lean_object* v_res_3481_; 
v_x_4__boxed_3480_ = lean_unbox(v_x_3479_);
v_res_3481_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl(v_x_4__boxed_3480_);
return v_res_3481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg(lean_object* v_k_3482_){
_start:
{
lean_inc(v_k_3482_);
return v_k_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg___boxed(lean_object* v_k_3483_){
_start:
{
lean_object* v_res_3484_; 
v_res_3484_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg(v_k_3483_);
lean_dec(v_k_3483_);
return v_res_3484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim(lean_object* v_motive_3485_, lean_object* v_ctorIdx_3486_, uint8_t v_t_3487_, lean_object* v_h_3488_, lean_object* v_k_3489_){
_start:
{
lean_inc(v_k_3489_);
return v_k_3489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___boxed(lean_object* v_motive_3490_, lean_object* v_ctorIdx_3491_, lean_object* v_t_3492_, lean_object* v_h_3493_, lean_object* v_k_3494_){
_start:
{
uint8_t v_t_boxed_3495_; lean_object* v_res_3496_; 
v_t_boxed_3495_ = lean_unbox(v_t_3492_);
v_res_3496_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim(v_motive_3490_, v_ctorIdx_3491_, v_t_boxed_3495_, v_h_3493_, v_k_3494_);
lean_dec(v_k_3494_);
lean_dec(v_ctorIdx_3491_);
return v_res_3496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg(lean_object* v_sticky_3497_){
_start:
{
lean_inc(v_sticky_3497_);
return v_sticky_3497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3498_){
_start:
{
lean_object* v_res_3499_; 
v_res_3499_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg(v_sticky_3498_);
lean_dec(v_sticky_3498_);
return v_res_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim(lean_object* v_motive_3500_, uint8_t v_t_3501_, lean_object* v_h_3502_, lean_object* v_sticky_3503_){
_start:
{
lean_inc(v_sticky_3503_);
return v_sticky_3503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___boxed(lean_object* v_motive_3504_, lean_object* v_t_3505_, lean_object* v_h_3506_, lean_object* v_sticky_3507_){
_start:
{
uint8_t v_t_boxed_3508_; lean_object* v_res_3509_; 
v_t_boxed_3508_ = lean_unbox(v_t_3505_);
v_res_3509_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim(v_motive_3504_, v_t_boxed_3508_, v_h_3506_, v_sticky_3507_);
lean_dec(v_sticky_3507_);
return v_res_3509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3510_){
_start:
{
lean_inc(v_nonSticky_3510_);
return v_nonSticky_3510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg(v_nonSticky_3511_);
lean_dec(v_nonSticky_3511_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim(lean_object* v_motive_3513_, uint8_t v_t_3514_, lean_object* v_h_3515_, lean_object* v_nonSticky_3516_){
_start:
{
lean_inc(v_nonSticky_3516_);
return v_nonSticky_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___boxed(lean_object* v_motive_3517_, lean_object* v_t_3518_, lean_object* v_h_3519_, lean_object* v_nonSticky_3520_){
_start:
{
uint8_t v_t_boxed_3521_; lean_object* v_res_3522_; 
v_t_boxed_3521_ = lean_unbox(v_t_3518_);
v_res_3522_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim(v_motive_3517_, v_t_boxed_3521_, v_h_3519_, v_nonSticky_3520_);
lean_dec(v_nonSticky_3520_);
return v_res_3522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object* v_sep_3527_, lean_object* v_keyword_3528_, lean_object* v_sepArray_3529_, uint8_t v_format_3530_){
_start:
{
if (v_format_3530_ == 0)
{
lean_object* v___x_3531_; lean_object* v___x_3532_; 
v___x_3531_ = ((lean_object*)(l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__0));
v___x_3532_ = l_Lean_Fmt_Layouts_keywordPrefixedSepArray(v_sep_3527_, v_keyword_3528_, v_sepArray_3529_, v___x_3531_);
return v___x_3532_;
}
else
{
lean_object* v___x_3533_; lean_object* v___x_3534_; 
v___x_3533_ = ((lean_object*)(l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__1));
v___x_3534_ = l_Lean_Fmt_Layouts_keywordPrefixedSepArray(v_sep_3527_, v_keyword_3528_, v_sepArray_3529_, v___x_3533_);
return v___x_3534_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill___boxed(lean_object* v_sep_3535_, lean_object* v_keyword_3536_, lean_object* v_sepArray_3537_, lean_object* v_format_3538_){
_start:
{
uint8_t v_format_boxed_3539_; lean_object* v_res_3540_; 
v_format_boxed_3539_ = lean_unbox(v_format_3538_);
v_res_3540_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v_sep_3535_, v_keyword_3536_, v_sepArray_3537_, v_format_boxed_3539_);
lean_dec_ref(v_sepArray_3537_);
return v_res_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap(lean_object* v_format_3541_, lean_object* v_a_3542_){
_start:
{
uint8_t v_nestedRhs_3543_; 
v_nestedRhs_3543_ = lean_ctor_get_uint8(v_format_3541_, 1);
if (v_nestedRhs_3543_ == 0)
{
return v_a_3542_;
}
else
{
lean_object* v___x_3544_; 
v___x_3544_ = l_Lean_Fmt_TaggedDoc_nested(v_a_3542_);
return v___x_3544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed(lean_object* v_format_3545_, lean_object* v_a_3546_){
_start:
{
lean_object* v_res_3547_; 
v_res_3547_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap(v_format_3545_, v_a_3546_);
lean_dec_ref(v_format_3545_);
return v_res_3547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(lean_object* v_format_3548_){
_start:
{
uint8_t v_allowFlattening_3549_; 
v_allowFlattening_3549_ = lean_ctor_get_uint8(v_format_3548_, 0);
if (v_allowFlattening_3549_ == 0)
{
lean_object* v___x_3550_; 
v___x_3550_ = l_Lean_Fmt_TaggedDoc_hardNl;
return v___x_3550_;
}
else
{
lean_object* v___x_3551_; 
v___x_3551_ = l_Lean_Fmt_TaggedDoc_nl;
return v___x_3551_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep___boxed(lean_object* v_format_3552_){
_start:
{
lean_object* v_res_3553_; 
v_res_3553_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(v_format_3552_);
lean_dec_ref(v_format_3552_);
return v_res_3553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(lean_object* v_rhs_3554_, lean_object* v_format_3555_, lean_object* v_lhs_3556_){
_start:
{
uint8_t v_allowFlattening_3557_; 
v_allowFlattening_3557_ = lean_ctor_get_uint8(v_format_3555_, 0);
if (v_allowFlattening_3557_ == 0)
{
lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
v___x_3558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3558_, 0, v_lhs_3556_);
v___x_3559_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(v_format_3555_);
v___x_3560_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed), 2, 1);
lean_closure_set(v___x_3560_, 0, v_format_3555_);
v___x_3561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3561_, 0, v___x_3559_);
lean_ctor_set(v___x_3561_, 1, v___x_3560_);
v___x_3562_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3558_, v___x_3561_);
v___x_3563_ = lean_box(0);
v___x_3564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3564_, 0, v_rhs_3554_);
v___x_3565_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3565_, 0, v___x_3563_);
lean_ctor_set(v___x_3565_, 1, v___x_3564_);
lean_ctor_set(v___x_3565_, 2, v___x_3563_);
v___x_3566_ = lean_unsigned_to_nat(2u);
v___x_3567_ = lean_mk_empty_array_with_capacity(v___x_3566_);
v___x_3568_ = lean_array_push(v___x_3567_, v___x_3562_);
v___x_3569_ = lean_array_push(v___x_3568_, v___x_3565_);
v___x_3570_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3569_);
lean_dec_ref(v___x_3569_);
return v___x_3570_;
}
else
{
lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; 
v___x_3571_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(v_format_3555_);
v___x_3572_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed), 2, 1);
lean_closure_set(v___x_3572_, 0, v_format_3555_);
v___x_3573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3573_, 0, v___x_3571_);
lean_ctor_set(v___x_3573_, 1, v___x_3572_);
v___x_3574_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_3556_, v___x_3573_, v_rhs_3554_, v_allowFlattening_3557_);
return v___x_3574_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object* v_lhs_3575_, lean_object* v_keywordTk_3576_, lean_object* v_rhs_3577_, lean_object* v_format_3578_){
_start:
{
lean_object* v___y_3580_; uint8_t v___x_3583_; 
v___x_3583_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_keywordTk_3576_);
if (v___x_3583_ == 0)
{
lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v_trailingKeywordLhs_3588_; uint8_t v___x_3589_; 
v___x_3584_ = lean_unsigned_to_nat(2u);
v___x_3585_ = lean_mk_empty_array_with_capacity(v___x_3584_);
v___x_3586_ = lean_array_push(v___x_3585_, v_lhs_3575_);
v___x_3587_ = lean_array_push(v___x_3586_, v_keywordTk_3576_);
v_trailingKeywordLhs_3588_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3587_);
lean_dec_ref(v___x_3587_);
v___x_3589_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_rhs_3577_);
if (v___x_3589_ == 0)
{
uint8_t v_nestedRhs_3590_; 
v_nestedRhs_3590_ = lean_ctor_get_uint8(v_format_3578_, 1);
if (v_nestedRhs_3590_ == 0)
{
v___y_3580_ = v_trailingKeywordLhs_3588_;
goto v___jp_3579_;
}
else
{
lean_object* v___x_3591_; 
v___x_3591_ = l_Lean_Fmt_TaggedDoc_hardNested(v_trailingKeywordLhs_3588_);
v___y_3580_ = v___x_3591_;
goto v___jp_3579_;
}
}
else
{
v___y_3580_ = v_trailingKeywordLhs_3588_;
goto v___jp_3579_;
}
}
else
{
lean_object* v___x_3592_; lean_object* v___x_3593_; 
lean_dec_ref(v_keywordTk_3576_);
v___x_3592_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(v_rhs_3577_, v_format_3578_, v_lhs_3575_);
v___x_3593_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3592_);
return v___x_3593_;
}
v___jp_3579_:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; 
v___x_3581_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(v_rhs_3577_, v_format_3578_, v___y_3580_);
v___x_3582_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3581_);
return v___x_3582_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0(lean_object* v___y_3594_){
_start:
{
lean_inc_ref(v___y_3594_);
return v___y_3594_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0___boxed(lean_object* v___y_3595_){
_start:
{
lean_object* v_res_3596_; 
v_res_3596_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0(v___y_3595_);
lean_dec_ref(v___y_3595_);
return v_res_3596_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1(void){
_start:
{
lean_object* v___f_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
v___f_3598_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0));
v___x_3599_ = l_Lean_Fmt_TaggedDoc_space;
v___x_3600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3600_, 0, v___x_3599_);
lean_ctor_set(v___x_3600_, 1, v___f_3598_);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(lean_object* v_terms_3601_){
_start:
{
lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3602_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3603_ = lean_box(0);
v___x_3604_ = l_Lean_Fmt_TaggedDoc_space;
lean_inc_ref(v_terms_3601_);
v___x_3605_ = lean_array_pop(v_terms_3601_);
v___x_3606_ = l_Lean_Fmt_TaggedDoc_joinUsing(v___x_3604_, v___x_3605_);
v___x_3607_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_3606_);
v___x_3608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3608_, 0, v___x_3607_);
v___x_3609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3609_, 0, v___x_3603_);
lean_ctor_set(v___x_3609_, 1, v___x_3608_);
lean_ctor_set(v___x_3609_, 2, v___x_3603_);
v___x_3610_ = lean_array_get_size(v_terms_3601_);
v___x_3611_ = lean_unsigned_to_nat(1u);
v___x_3612_ = lean_nat_sub(v___x_3610_, v___x_3611_);
v___x_3613_ = lean_array_get(v___x_3602_, v_terms_3601_, v___x_3612_);
lean_dec(v___x_3612_);
lean_dec_ref(v_terms_3601_);
v___x_3614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3614_, 0, v___x_3613_);
v___x_3615_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1);
v___x_3616_ = l_Lean_Fmt_TaggedDoc_Component_withSepBefore(v___x_3614_, v___x_3615_);
v___x_3617_ = lean_unsigned_to_nat(2u);
v___x_3618_ = lean_mk_empty_array_with_capacity(v___x_3617_);
v___x_3619_ = lean_array_push(v___x_3618_, v___x_3609_);
v___x_3620_ = lean_array_push(v___x_3619_, v___x_3616_);
v___x_3621_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3620_);
lean_dec_ref(v___x_3620_);
return v___x_3621_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0(void){
_start:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; 
v___x_3622_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3623_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v___x_3622_);
return v___x_3623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(lean_object* v_app_3624_, lean_object* v_fillableTerms_3625_, lean_object* v_terms_3626_, lean_object* v_eligibleKinds_3627_){
_start:
{
lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; uint8_t v_allowFill_3634_; 
v___x_3628_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3629_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0);
v___x_3630_ = lean_array_get_size(v_fillableTerms_3625_);
v___x_3631_ = lean_unsigned_to_nat(1u);
v___x_3632_ = lean_nat_sub(v___x_3630_, v___x_3631_);
v___x_3633_ = lean_array_get_borrowed(v___x_3629_, v_fillableTerms_3625_, v___x_3632_);
lean_dec(v___x_3632_);
v_allowFill_3634_ = lean_ctor_get_uint8(v___x_3633_, sizeof(void*)*1);
if (v_allowFill_3634_ == 0)
{
lean_object* v___x_3635_; 
lean_dec_ref(v_terms_3626_);
lean_dec_ref(v_app_3624_);
v___x_3635_ = lean_box(0);
return v___x_3635_;
}
else
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3636_ = lean_array_get_size(v_terms_3626_);
v___x_3637_ = lean_nat_sub(v___x_3636_, v___x_3631_);
v___x_3638_ = lean_array_get_borrowed(v___x_3628_, v_terms_3626_, v___x_3637_);
lean_inc(v___x_3638_);
v___x_3639_ = l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(v___x_3638_);
if (!lean_is_scalar(v___x_3639_))
{
lean_object* v_val_3641_; lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3662_; 
v_val_3641_ = lean_ctor_get(v___x_3639_, 0);
v_isSharedCheck_3662_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3662_ == 0)
{
v___x_3643_ = v___x_3639_;
v_isShared_3644_ = v_isSharedCheck_3662_;
goto v_resetjp_3642_;
}
else
{
lean_inc(v_val_3641_);
lean_dec(v___x_3639_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3662_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
uint8_t v___x_3645_; uint8_t v___x_3646_; lean_object* v___y_3648_; 
v___x_3645_ = lean_unbox(v_val_3641_);
lean_dec(v_val_3641_);
v___x_3646_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(v_eligibleKinds_3627_, v___x_3645_);
if (v___x_3646_ == 0)
{
lean_object* v___x_3657_; 
lean_del_object(v___x_3643_);
lean_dec(v___x_3637_);
lean_dec_ref(v_terms_3626_);
lean_dec_ref(v_app_3624_);
v___x_3657_ = lean_box(0);
return v___x_3657_;
}
else
{
lean_object* v___x_3658_; 
lean_inc(v___x_3638_);
v___x_3658_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v___x_3638_);
if (!lean_is_scalar(v___x_3658_))
{
lean_object* v_val_3661_; 
v_val_3661_ = lean_ctor_get(v___x_3658_, 0);
lean_inc(v_val_3661_);
lean_dec_ref_known(v___x_3658_, 1);
v___y_3648_ = v_val_3661_;
goto v___jp_3647_;
}
else
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3659_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4);
v___x_3660_ = l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(v___x_3659_);
v___y_3648_ = v___x_3660_;
goto v___jp_3647_;
}
}
v___jp_3647_:
{
lean_object* v_stickyVariant_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3655_; 
v_stickyVariant_3649_ = lean_ctor_get(v___y_3648_, 0);
lean_inc_ref(v_stickyVariant_3649_);
v___x_3650_ = lean_array_set(v_terms_3626_, v___x_3637_, v_stickyVariant_3649_);
lean_dec(v___x_3637_);
v___x_3651_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(v___x_3650_);
v___x_3652_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v___y_3648_, v___x_3646_);
lean_dec_ref(v___y_3648_);
v___x_3653_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_app_3624_, v___x_3651_, v___x_3652_);
lean_dec(v___x_3652_);
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 0, v___x_3653_);
v___x_3655_ = v___x_3643_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3656_; 
v_reuseFailAlloc_3656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3656_, 0, v___x_3653_);
v___x_3655_ = v_reuseFailAlloc_3656_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
return v___x_3655_;
}
}
}
}
else
{
lean_object* v___x_3640_; 
lean_dec(v___x_3637_);
lean_dec_ref(v_terms_3626_);
lean_dec_ref(v_app_3624_);
v___x_3640_ = lean_box(0);
return v___x_3640_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___boxed(lean_object* v_app_3663_, lean_object* v_fillableTerms_3664_, lean_object* v_terms_3665_, lean_object* v_eligibleKinds_3666_){
_start:
{
lean_object* v_res_3667_; 
v_res_3667_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(v_app_3663_, v_fillableTerms_3664_, v_terms_3665_, v_eligibleKinds_3666_);
lean_dec_ref(v_eligibleKinds_3666_);
lean_dec_ref(v_fillableTerms_3664_);
return v_res_3667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(lean_object* v_format_3668_, lean_object* v_app_3669_, lean_object* v_terms_3670_){
_start:
{
uint8_t v_sparse_3671_; 
v_sparse_3671_ = lean_ctor_get_uint8(v_format_3668_, 1);
if (v_sparse_3671_ == 0)
{
uint8_t v_respectPseudoAlignment_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; uint8_t v___x_3675_; 
v_respectPseudoAlignment_3672_ = lean_ctor_get_uint8(v_format_3668_, 3);
v___x_3673_ = lean_array_get_size(v_terms_3670_);
v___x_3674_ = lean_unsigned_to_nat(2u);
v___x_3675_ = lean_nat_dec_eq(v___x_3673_, v___x_3674_);
if (v___x_3675_ == 0)
{
lean_object* v___x_3676_; 
lean_dec_ref(v_terms_3670_);
lean_dec_ref(v_app_3669_);
v___x_3676_ = lean_box(0);
return v___x_3676_;
}
else
{
lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v___x_3677_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3678_ = lean_unsigned_to_nat(1u);
v___x_3679_ = lean_nat_sub(v___x_3673_, v___x_3678_);
v___x_3680_ = lean_array_get_borrowed(v___x_3677_, v_terms_3670_, v___x_3679_);
lean_dec(v___x_3679_);
lean_inc(v___x_3680_);
v___x_3681_ = l_Lean_Fmt_Layouts_permitDenseLayout(v___x_3680_, v_respectPseudoAlignment_3672_);
if (v___x_3681_ == 0)
{
lean_object* v___x_3682_; 
lean_dec_ref(v_terms_3670_);
lean_dec_ref(v_app_3669_);
v___x_3682_ = lean_box(0);
return v___x_3682_;
}
else
{
lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3683_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(v_terms_3670_);
v___x_3684_ = lean_mk_empty_array_with_capacity(v___x_3674_);
v___x_3685_ = lean_array_push(v___x_3684_, v___x_3683_);
v___x_3686_ = lean_array_push(v___x_3685_, v_app_3669_);
v___x_3687_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3686_);
v___x_3688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3688_, 0, v___x_3687_);
return v___x_3688_;
}
}
}
else
{
lean_object* v___x_3689_; 
lean_dec_ref(v_terms_3670_);
lean_dec_ref(v_app_3669_);
v___x_3689_ = lean_box(0);
return v___x_3689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f___boxed(lean_object* v_format_3690_, lean_object* v_app_3691_, lean_object* v_terms_3692_){
_start:
{
lean_object* v_res_3693_; 
v_res_3693_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(v_format_3690_, v_app_3691_, v_terms_3692_);
lean_dec_ref(v_format_3690_);
return v_res_3693_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(lean_object* v_upperBound_3694_, lean_object* v_a_3695_, lean_object* v_b_3696_){
_start:
{
uint8_t v___x_3697_; 
v___x_3697_ = lean_nat_dec_lt(v_a_3695_, v_upperBound_3694_);
if (v___x_3697_ == 0)
{
lean_dec(v_a_3695_);
lean_inc_ref(v_b_3696_);
return v_b_3696_;
}
else
{
lean_object* v___x_3698_; lean_object* v___x_3699_; 
v___x_3698_ = lean_unsigned_to_nat(1u);
v___x_3699_ = lean_nat_add(v_a_3695_, v___x_3698_);
lean_dec(v_a_3695_);
v_a_3695_ = v___x_3699_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg___boxed(lean_object* v_upperBound_3701_, lean_object* v_a_3702_, lean_object* v_b_3703_){
_start:
{
lean_object* v_res_3704_; 
v_res_3704_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(v_upperBound_3701_, v_a_3702_, v_b_3703_);
lean_dec_ref(v_b_3703_);
lean_dec(v_upperBound_3701_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(lean_object* v_as_3705_, size_t v_i_3706_, size_t v_stop_3707_, lean_object* v_b_3708_){
_start:
{
lean_object* v___y_3710_; uint8_t v___x_3714_; 
v___x_3714_ = lean_usize_dec_eq(v_i_3706_, v_stop_3707_);
if (v___x_3714_ == 0)
{
lean_object* v___x_3715_; lean_object* v_v_3716_; uint8_t v___x_3717_; 
v___x_3715_ = lean_array_uget_borrowed(v_as_3705_, v_i_3706_);
v_v_3716_ = lean_ctor_get(v___x_3715_, 0);
v___x_3717_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_v_3716_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; 
lean_inc(v___x_3715_);
v___x_3718_ = lean_array_push(v_b_3708_, v___x_3715_);
v___y_3710_ = v___x_3718_;
goto v___jp_3709_;
}
else
{
v___y_3710_ = v_b_3708_;
goto v___jp_3709_;
}
}
else
{
return v_b_3708_;
}
v___jp_3709_:
{
size_t v___x_3711_; size_t v___x_3712_; 
v___x_3711_ = ((size_t)1ULL);
v___x_3712_ = lean_usize_add(v_i_3706_, v___x_3711_);
v_i_3706_ = v___x_3712_;
v_b_3708_ = v___y_3710_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2___boxed(lean_object* v_as_3719_, lean_object* v_i_3720_, lean_object* v_stop_3721_, lean_object* v_b_3722_){
_start:
{
size_t v_i_boxed_3723_; size_t v_stop_boxed_3724_; lean_object* v_res_3725_; 
v_i_boxed_3723_ = lean_unbox_usize(v_i_3720_);
lean_dec(v_i_3720_);
v_stop_boxed_3724_ = lean_unbox_usize(v_stop_3721_);
lean_dec(v_stop_3721_);
v_res_3725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(v_as_3719_, v_i_boxed_3723_, v_stop_boxed_3724_, v_b_3722_);
lean_dec_ref(v_as_3719_);
return v_res_3725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(size_t v_sz_3726_, size_t v_i_3727_, lean_object* v_bs_3728_){
_start:
{
uint8_t v___x_3729_; 
v___x_3729_ = lean_usize_dec_lt(v_i_3727_, v_sz_3726_);
if (v___x_3729_ == 0)
{
return v_bs_3728_;
}
else
{
lean_object* v_v_3730_; lean_object* v_v_3731_; lean_object* v___x_3732_; lean_object* v_bs_x27_3733_; size_t v___x_3734_; size_t v___x_3735_; lean_object* v___x_3736_; 
v_v_3730_ = lean_array_uget_borrowed(v_bs_3728_, v_i_3727_);
v_v_3731_ = lean_ctor_get(v_v_3730_, 0);
lean_inc(v_v_3731_);
v___x_3732_ = lean_unsigned_to_nat(0u);
v_bs_x27_3733_ = lean_array_uset(v_bs_3728_, v_i_3727_, v___x_3732_);
v___x_3734_ = ((size_t)1ULL);
v___x_3735_ = lean_usize_add(v_i_3727_, v___x_3734_);
v___x_3736_ = lean_array_uset(v_bs_x27_3733_, v_i_3727_, v_v_3731_);
v_i_3727_ = v___x_3735_;
v_bs_3728_ = v___x_3736_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0___boxed(lean_object* v_sz_3738_, lean_object* v_i_3739_, lean_object* v_bs_3740_){
_start:
{
size_t v_sz_boxed_3741_; size_t v_i_boxed_3742_; lean_object* v_res_3743_; 
v_sz_boxed_3741_ = lean_unbox_usize(v_sz_3738_);
lean_dec(v_sz_3738_);
v_i_boxed_3742_ = lean_unbox_usize(v_i_3739_);
lean_dec(v_i_3739_);
v_res_3743_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(v_sz_boxed_3741_, v_i_boxed_3742_, v_bs_3740_);
return v_res_3743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled(lean_object* v_terms_3746_, lean_object* v_format_3747_){
_start:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___y_3751_; uint8_t v___y_3752_; lean_object* v_app_3753_; uint8_t v___y_3766_; lean_object* v___y_3767_; lean_object* v_fillableTerms_3768_; uint8_t v___y_3785_; lean_object* v___y_3786_; lean_object* v_fillableTerms_3787_; lean_object* v___y_3793_; lean_object* v___x_3819_; lean_object* v___x_3820_; uint8_t v___x_3821_; 
v___x_3748_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0);
v___x_3749_ = lean_unsigned_to_nat(0u);
v___x_3819_ = lean_array_get_size(v_terms_3746_);
v___x_3820_ = ((lean_object*)(l_Lean_Fmt_Layouts_applicationWithSomeFilled___closed__0));
v___x_3821_ = lean_nat_dec_lt(v___x_3749_, v___x_3819_);
if (v___x_3821_ == 0)
{
v___y_3793_ = v___x_3820_;
goto v___jp_3792_;
}
else
{
size_t v___x_3822_; size_t v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = ((size_t)0ULL);
v___x_3823_ = lean_usize_of_nat(v___x_3819_);
v___x_3824_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(v_terms_3746_, v___x_3822_, v___x_3823_, v___x_3820_);
v___y_3793_ = v___x_3824_;
goto v___jp_3792_;
}
v___jp_3750_:
{
lean_object* v___x_3754_; lean_object* v_v_3755_; lean_object* v_doc_3756_; lean_object* v___x_3757_; lean_object* v_doc_3758_; uint8_t v___x_3759_; 
v___x_3754_ = lean_array_get(v___x_3748_, v___y_3751_, v___x_3749_);
lean_dec_ref(v___y_3751_);
v_v_3755_ = lean_ctor_get(v___x_3754_, 0);
lean_inc(v_v_3755_);
lean_dec(v___x_3754_);
v_doc_3756_ = lean_ctor_get(v_v_3755_, 0);
v___x_3757_ = l_Lean_Fmt_TaggedDoc_nested(v_app_3753_);
v_doc_3758_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3757_);
lean_inc(v_doc_3756_);
v___x_3759_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_3756_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; 
v___x_3760_ = l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(v_v_3755_);
if (lean_obj_tag(v___x_3760_) == 1)
{
lean_object* v_val_3761_; uint8_t v___x_3762_; lean_object* v_doc_3763_; 
v_val_3761_ = lean_ctor_get(v___x_3760_, 0);
lean_inc(v_val_3761_);
lean_dec_ref_known(v___x_3760_, 1);
v___x_3762_ = lean_unbox(v_val_3761_);
lean_dec(v_val_3761_);
v_doc_3763_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_3758_, v___x_3762_);
return v_doc_3763_;
}
else
{
lean_dec(v___x_3760_);
return v_doc_3758_;
}
}
else
{
lean_object* v_doc_3764_; 
lean_dec(v_v_3755_);
v_doc_3764_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_3758_, v___y_3752_);
return v_doc_3764_;
}
}
v___jp_3765_:
{
lean_object* v_app_3769_; size_t v_sz_3770_; size_t v___x_3771_; lean_object* v_terms_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; 
lean_inc_ref_n(v_fillableTerms_3768_, 2);
v_app_3769_ = l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace(v_fillableTerms_3768_);
v_sz_3770_ = lean_array_size(v_fillableTerms_3768_);
v___x_3771_ = ((size_t)0ULL);
v_terms_3772_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(v_sz_3770_, v___x_3771_, v_fillableTerms_3768_);
v___x_3773_ = ((lean_object*)(l_Lean_Fmt_Layouts_infixOperator___closed__0));
lean_inc_ref(v_terms_3772_);
lean_inc_ref(v_app_3769_);
v___x_3774_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(v_app_3769_, v_fillableTerms_3768_, v_terms_3772_, v___x_3773_);
if (lean_obj_tag(v___x_3774_) == 1)
{
lean_object* v_val_3775_; 
lean_dec_ref(v_terms_3772_);
lean_dec_ref(v_app_3769_);
lean_dec(v___y_3767_);
v_val_3775_ = lean_ctor_get(v___x_3774_, 0);
lean_inc(v_val_3775_);
lean_dec_ref_known(v___x_3774_, 1);
v___y_3751_ = v_fillableTerms_3768_;
v___y_3752_ = v___y_3766_;
v_app_3753_ = v_val_3775_;
goto v___jp_3750_;
}
else
{
lean_object* v___x_3776_; 
lean_dec(v___x_3774_);
lean_inc_ref(v_terms_3772_);
lean_inc_ref(v_app_3769_);
v___x_3776_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(v_format_3747_, v_app_3769_, v_terms_3772_);
if (lean_obj_tag(v___x_3776_) == 1)
{
lean_object* v_val_3777_; 
lean_dec_ref(v_terms_3772_);
lean_dec_ref(v_app_3769_);
lean_dec(v___y_3767_);
v_val_3777_ = lean_ctor_get(v___x_3776_, 0);
lean_inc(v_val_3777_);
lean_dec_ref_known(v___x_3776_, 1);
v___y_3751_ = v_fillableTerms_3768_;
v___y_3752_ = v___y_3766_;
v_app_3753_ = v_val_3777_;
goto v___jp_3750_;
}
else
{
uint8_t v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; 
lean_dec(v___x_3776_);
v___x_3778_ = 2;
v___x_3779_ = lean_mk_empty_array_with_capacity(v___y_3767_);
lean_dec(v___y_3767_);
v___x_3780_ = lean_box(v___x_3778_);
v___x_3781_ = lean_array_push(v___x_3779_, v___x_3780_);
lean_inc_ref(v_app_3769_);
v___x_3782_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(v_app_3769_, v_fillableTerms_3768_, v_terms_3772_, v___x_3781_);
lean_dec_ref(v___x_3781_);
if (lean_obj_tag(v___x_3782_) == 1)
{
lean_object* v_val_3783_; 
lean_dec_ref(v_app_3769_);
v_val_3783_ = lean_ctor_get(v___x_3782_, 0);
lean_inc(v_val_3783_);
lean_dec_ref_known(v___x_3782_, 1);
v___y_3751_ = v_fillableTerms_3768_;
v___y_3752_ = v___y_3766_;
v_app_3753_ = v_val_3783_;
goto v___jp_3750_;
}
else
{
lean_dec(v___x_3782_);
v___y_3751_ = v_fillableTerms_3768_;
v___y_3752_ = v___y_3766_;
v_app_3753_ = v_app_3769_;
goto v___jp_3750_;
}
}
}
}
v___jp_3784_:
{
uint8_t v_parenthesize_3788_; 
v_parenthesize_3788_ = lean_ctor_get_uint8(v_format_3747_, 2);
if (v_parenthesize_3788_ == 0)
{
v___y_3766_ = v___y_3785_;
v___y_3767_ = v___y_3786_;
v_fillableTerms_3768_ = v_fillableTerms_3787_;
goto v___jp_3765_;
}
else
{
lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; 
v___x_3789_ = lean_array_get_size(v_fillableTerms_3787_);
v___x_3790_ = lean_nat_sub(v___x_3789_, v___y_3786_);
lean_inc(v___y_3786_);
v___x_3791_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(v___x_3790_, v___y_3786_, v_fillableTerms_3787_);
lean_dec_ref(v_fillableTerms_3787_);
lean_dec(v___x_3790_);
v___y_3766_ = v___y_3785_;
v___y_3767_ = v___y_3786_;
v_fillableTerms_3768_ = v___x_3791_;
goto v___jp_3765_;
}
}
v___jp_3792_:
{
lean_object* v___x_3794_; uint8_t v___x_3795_; 
v___x_3794_ = lean_array_get_size(v___y_3793_);
v___x_3795_ = lean_nat_dec_eq(v___x_3794_, v___x_3749_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; uint8_t v___x_3797_; 
v___x_3796_ = lean_unsigned_to_nat(1u);
v___x_3797_ = lean_nat_dec_eq(v___x_3794_, v___x_3796_);
if (v___x_3797_ == 0)
{
uint8_t v___x_3798_; uint8_t v___x_3799_; 
v___x_3798_ = 1;
v___x_3799_ = lean_nat_dec_lt(v___x_3796_, v___x_3794_);
if (v___x_3799_ == 0)
{
v___y_3785_ = v___x_3798_;
v___y_3786_ = v___x_3796_;
v_fillableTerms_3787_ = v___y_3793_;
goto v___jp_3784_;
}
else
{
uint8_t v_hardNestedFirstTerm_3800_; 
v_hardNestedFirstTerm_3800_ = lean_ctor_get_uint8(v_format_3747_, 0);
if (v_hardNestedFirstTerm_3800_ == 0)
{
v___y_3785_ = v___x_3798_;
v___y_3786_ = v___x_3796_;
v_fillableTerms_3787_ = v___y_3793_;
goto v___jp_3784_;
}
else
{
uint8_t v___x_3801_; 
v___x_3801_ = lean_nat_dec_lt(v___x_3749_, v___x_3794_);
if (v___x_3801_ == 0)
{
v___y_3785_ = v___x_3798_;
v___y_3786_ = v___x_3796_;
v_fillableTerms_3787_ = v___y_3793_;
goto v___jp_3784_;
}
else
{
lean_object* v_v_3802_; lean_object* v_v_3803_; uint8_t v_allowFill_3804_; lean_object* v___x_3806_; uint8_t v_isShared_3807_; uint8_t v_isSharedCheck_3815_; 
v_v_3802_ = lean_array_fget(v___y_3793_, v___x_3749_);
v_v_3803_ = lean_ctor_get(v_v_3802_, 0);
v_allowFill_3804_ = lean_ctor_get_uint8(v_v_3802_, sizeof(void*)*1);
v_isSharedCheck_3815_ = !lean_is_exclusive(v_v_3802_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3806_ = v_v_3802_;
v_isShared_3807_ = v_isSharedCheck_3815_;
goto v_resetjp_3805_;
}
else
{
lean_inc(v_v_3803_);
lean_dec(v_v_3802_);
v___x_3806_ = lean_box(0);
v_isShared_3807_ = v_isSharedCheck_3815_;
goto v_resetjp_3805_;
}
v_resetjp_3805_:
{
lean_object* v___x_3808_; lean_object* v_xs_x27_3809_; lean_object* v___x_3810_; lean_object* v___x_3812_; 
v___x_3808_ = lean_box(0);
v_xs_x27_3809_ = lean_array_fset(v___y_3793_, v___x_3749_, v___x_3808_);
v___x_3810_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_3803_);
if (v_isShared_3807_ == 0)
{
lean_ctor_set(v___x_3806_, 0, v___x_3810_);
v___x_3812_ = v___x_3806_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v___x_3810_);
lean_ctor_set_uint8(v_reuseFailAlloc_3814_, sizeof(void*)*1, v_allowFill_3804_);
v___x_3812_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
lean_object* v___x_3813_; 
v___x_3813_ = lean_array_fset(v_xs_x27_3809_, v___x_3749_, v___x_3812_);
v___y_3785_ = v___x_3798_;
v___y_3786_ = v___x_3796_;
v_fillableTerms_3787_ = v___x_3813_;
goto v___jp_3784_;
}
}
}
}
}
}
else
{
lean_object* v___x_3816_; lean_object* v_v_3817_; 
v___x_3816_ = lean_array_get(v___x_3748_, v___y_3793_, v___x_3749_);
lean_dec_ref(v___y_3793_);
v_v_3817_ = lean_ctor_get(v___x_3816_, 0);
lean_inc(v_v_3817_);
lean_dec(v___x_3816_);
return v_v_3817_;
}
}
else
{
lean_object* v___x_3818_; 
lean_dec_ref(v___y_3793_);
v___x_3818_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_3818_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled___boxed(lean_object* v_terms_3825_, lean_object* v_format_3826_){
_start:
{
lean_object* v_res_3827_; 
v_res_3827_ = l_Lean_Fmt_Layouts_applicationWithSomeFilled(v_terms_3825_, v_format_3826_);
lean_dec_ref(v_format_3826_);
lean_dec_ref(v_terms_3825_);
return v_res_3827_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1(lean_object* v_upperBound_3828_, lean_object* v_inst_3829_, lean_object* v_R_3830_, lean_object* v_a_3831_, lean_object* v_b_3832_, lean_object* v_c_3833_){
_start:
{
lean_object* v___x_3834_; 
v___x_3834_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(v_upperBound_3828_, v_a_3831_, v_b_3832_);
return v___x_3834_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___boxed(lean_object* v_upperBound_3835_, lean_object* v_inst_3836_, lean_object* v_R_3837_, lean_object* v_a_3838_, lean_object* v_b_3839_, lean_object* v_c_3840_){
_start:
{
lean_object* v_res_3841_; 
v_res_3841_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1(v_upperBound_3835_, v_inst_3836_, v_R_3837_, v_a_3838_, v_b_3839_, v_c_3840_);
lean_dec_ref(v_b_3839_);
lean_dec(v_upperBound_3835_);
return v_res_3841_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(size_t v_sz_3842_, size_t v_i_3843_, lean_object* v_bs_3844_){
_start:
{
uint8_t v___x_3845_; 
v___x_3845_ = lean_usize_dec_lt(v_i_3843_, v_sz_3842_);
if (v___x_3845_ == 0)
{
return v_bs_3844_;
}
else
{
lean_object* v_v_3846_; lean_object* v___x_3847_; lean_object* v_bs_x27_3848_; lean_object* v___x_3849_; size_t v___x_3850_; size_t v___x_3851_; lean_object* v___x_3852_; 
v_v_3846_ = lean_array_uget(v_bs_3844_, v_i_3843_);
v___x_3847_ = lean_unsigned_to_nat(0u);
v_bs_x27_3848_ = lean_array_uset(v_bs_3844_, v_i_3843_, v___x_3847_);
v___x_3849_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3849_, 0, v_v_3846_);
lean_ctor_set_uint8(v___x_3849_, sizeof(void*)*1, v___x_3845_);
v___x_3850_ = ((size_t)1ULL);
v___x_3851_ = lean_usize_add(v_i_3843_, v___x_3850_);
v___x_3852_ = lean_array_uset(v_bs_x27_3848_, v_i_3843_, v___x_3849_);
v_i_3843_ = v___x_3851_;
v_bs_3844_ = v___x_3852_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0___boxed(lean_object* v_sz_3854_, lean_object* v_i_3855_, lean_object* v_bs_3856_){
_start:
{
size_t v_sz_boxed_3857_; size_t v_i_boxed_3858_; lean_object* v_res_3859_; 
v_sz_boxed_3857_ = lean_unbox_usize(v_sz_3854_);
lean_dec(v_sz_3854_);
v_i_boxed_3858_ = lean_unbox_usize(v_i_3855_);
lean_dec(v_i_3855_);
v_res_3859_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(v_sz_boxed_3857_, v_i_boxed_3858_, v_bs_3856_);
return v_res_3859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_application(lean_object* v_terms_3860_, lean_object* v_format_3861_){
_start:
{
size_t v_sz_3862_; size_t v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; 
v_sz_3862_ = lean_array_size(v_terms_3860_);
v___x_3863_ = ((size_t)0ULL);
v___x_3864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(v_sz_3862_, v___x_3863_, v_terms_3860_);
v___x_3865_ = l_Lean_Fmt_Layouts_applicationWithSomeFilled(v___x_3864_, v_format_3861_);
lean_dec_ref(v___x_3864_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_application___boxed(lean_object* v_terms_3866_, lean_object* v_format_3867_){
_start:
{
lean_object* v_res_3868_; 
v_res_3868_ = l_Lean_Fmt_Layouts_application(v_terms_3866_, v_format_3867_);
lean_dec_ref(v_format_3867_);
return v_res_3868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PseudoApplicationFormat_toApplicationFormat(lean_object* v_f_3869_){
_start:
{
uint8_t v_hardNestedFirstTerm_3870_; uint8_t v_sparse_3871_; uint8_t v_parenthesize_3872_; uint8_t v_respectPseudoAlignment_3873_; lean_object* v___x_3875_; uint8_t v_isShared_3876_; uint8_t v_isSharedCheck_3880_; 
v_hardNestedFirstTerm_3870_ = lean_ctor_get_uint8(v_f_3869_, 0);
v_sparse_3871_ = lean_ctor_get_uint8(v_f_3869_, 1);
v_parenthesize_3872_ = lean_ctor_get_uint8(v_f_3869_, 2);
v_respectPseudoAlignment_3873_ = lean_ctor_get_uint8(v_f_3869_, 3);
v_isSharedCheck_3880_ = !lean_is_exclusive(v_f_3869_);
if (v_isSharedCheck_3880_ == 0)
{
v___x_3875_ = v_f_3869_;
v_isShared_3876_ = v_isSharedCheck_3880_;
goto v_resetjp_3874_;
}
else
{
lean_dec(v_f_3869_);
v___x_3875_ = lean_box(0);
v_isShared_3876_ = v_isSharedCheck_3880_;
goto v_resetjp_3874_;
}
v_resetjp_3874_:
{
lean_object* v___x_3878_; 
if (v_isShared_3876_ == 0)
{
v___x_3878_ = v___x_3875_;
goto v_reusejp_3877_;
}
else
{
lean_object* v_reuseFailAlloc_3879_; 
v_reuseFailAlloc_3879_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v_reuseFailAlloc_3879_, 0, v_hardNestedFirstTerm_3870_);
lean_ctor_set_uint8(v_reuseFailAlloc_3879_, 1, v_sparse_3871_);
lean_ctor_set_uint8(v_reuseFailAlloc_3879_, 2, v_parenthesize_3872_);
lean_ctor_set_uint8(v_reuseFailAlloc_3879_, 3, v_respectPseudoAlignment_3873_);
v___x_3878_ = v_reuseFailAlloc_3879_;
goto v_reusejp_3877_;
}
v_reusejp_3877_:
{
return v___x_3878_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object* v_terms_3881_, lean_object* v_format_3882_){
_start:
{
lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3883_ = l_Lean_Fmt_Layouts_Types_PseudoApplicationFormat_toApplicationFormat(v_format_3882_);
v___x_3884_ = l_Lean_Fmt_Layouts_application(v_terms_3881_, v___x_3883_);
lean_dec_ref(v___x_3883_);
return v___x_3884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl(lean_object* v_x_3885_){
_start:
{
lean_object* v___x_3886_; 
v___x_3886_ = lean_obj_tag_nat(v_x_3885_);
return v___x_3886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl___boxed(lean_object* v_x_3887_){
_start:
{
lean_object* v_res_3888_; 
v_res_3888_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl(v_x_3887_);
lean_dec_ref(v_x_3887_);
return v_res_3888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(lean_object* v_t_3889_, lean_object* v_k_3890_){
_start:
{
lean_object* v_doc_3891_; lean_object* v___x_3892_; 
v_doc_3891_ = lean_ctor_get(v_t_3889_, 0);
lean_inc_ref(v_doc_3891_);
lean_dec_ref(v_t_3889_);
v___x_3892_ = lean_apply_1(v_k_3890_, v_doc_3891_);
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim(lean_object* v_motive_3893_, lean_object* v_ctorIdx_3894_, lean_object* v_t_3895_, lean_object* v_h_3896_, lean_object* v_k_3897_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3895_, v_k_3897_);
return v___x_3898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___boxed(lean_object* v_motive_3899_, lean_object* v_ctorIdx_3900_, lean_object* v_t_3901_, lean_object* v_h_3902_, lean_object* v_k_3903_){
_start:
{
lean_object* v_res_3904_; 
v_res_3904_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim(v_motive_3899_, v_ctorIdx_3900_, v_t_3901_, v_h_3902_, v_k_3903_);
lean_dec(v_ctorIdx_3900_);
return v_res_3904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_sep_elim___redArg(lean_object* v_t_3905_, lean_object* v_sep_3906_){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3905_, v_sep_3906_);
return v___x_3907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_sep_elim(lean_object* v_motive_3908_, lean_object* v_t_3909_, lean_object* v_h_3910_, lean_object* v_sep_3911_){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3909_, v_sep_3911_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_elems_elim___redArg(lean_object* v_t_3913_, lean_object* v_elems_3914_){
_start:
{
lean_object* v___x_3915_; 
v___x_3915_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3913_, v_elems_3914_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_elems_elim(lean_object* v_motive_3916_, lean_object* v_t_3917_, lean_object* v_h_3918_, lean_object* v_elems_3919_){
_start:
{
lean_object* v___x_3920_; 
v___x_3920_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3917_, v_elems_3919_);
return v___x_3920_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(size_t v_sz_3921_, size_t v_i_3922_, lean_object* v_bs_3923_){
_start:
{
uint8_t v___x_3924_; 
v___x_3924_ = lean_usize_dec_lt(v_i_3922_, v_sz_3921_);
if (v___x_3924_ == 0)
{
return v_bs_3923_;
}
else
{
lean_object* v_v_3925_; lean_object* v___x_3926_; lean_object* v_bs_x27_3927_; lean_object* v___y_3929_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; uint8_t v___x_3937_; 
v_v_3925_ = lean_array_uget(v_bs_3923_, v_i_3922_);
v___x_3926_ = lean_unsigned_to_nat(0u);
v_bs_x27_3927_ = lean_array_uset(v_bs_3923_, v_i_3922_, v___x_3926_);
v___x_3934_ = lean_usize_to_nat(v_i_3922_);
v___x_3935_ = lean_unsigned_to_nat(2u);
v___x_3936_ = lean_nat_mod(v___x_3934_, v___x_3935_);
lean_dec(v___x_3934_);
v___x_3937_ = lean_nat_dec_eq(v___x_3936_, v___x_3926_);
lean_dec(v___x_3936_);
if (v___x_3937_ == 0)
{
lean_object* v___x_3938_; 
v___x_3938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3938_, 0, v_v_3925_);
v___y_3929_ = v___x_3938_;
goto v___jp_3928_;
}
else
{
lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; 
v___x_3939_ = lean_unsigned_to_nat(1u);
v___x_3940_ = lean_mk_empty_array_with_capacity(v___x_3939_);
v___x_3941_ = lean_array_push(v___x_3940_, v_v_3925_);
v___x_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3942_, 0, v___x_3941_);
v___y_3929_ = v___x_3942_;
goto v___jp_3928_;
}
v___jp_3928_:
{
size_t v___x_3930_; size_t v___x_3931_; lean_object* v___x_3932_; 
v___x_3930_ = ((size_t)1ULL);
v___x_3931_ = lean_usize_add(v_i_3922_, v___x_3930_);
v___x_3932_ = lean_array_uset(v_bs_x27_3927_, v_i_3922_, v___y_3929_);
v_i_3922_ = v___x_3931_;
v_bs_3923_ = v___x_3932_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg___boxed(lean_object* v_sz_3943_, lean_object* v_i_3944_, lean_object* v_bs_3945_){
_start:
{
size_t v_sz_boxed_3946_; size_t v_i_boxed_3947_; lean_object* v_res_3948_; 
v_sz_boxed_3946_ = lean_unbox_usize(v_sz_3943_);
lean_dec(v_sz_3943_);
v_i_boxed_3947_ = lean_unbox_usize(v_i_3944_);
lean_dec(v_i_3944_);
v_res_3948_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(v_sz_boxed_3946_, v_i_boxed_3947_, v_bs_3945_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(lean_object* v_elems_3949_){
_start:
{
size_t v_sz_3950_; size_t v___x_3951_; lean_object* v___x_3952_; 
v_sz_3950_ = lean_array_size(v_elems_3949_);
v___x_3951_ = ((size_t)0ULL);
v___x_3952_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(v_sz_3950_, v___x_3951_, v_elems_3949_);
return v___x_3952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray(lean_object* v_s_3953_, lean_object* v_elems_3954_){
_start:
{
lean_object* v___x_3955_; 
v___x_3955_ = l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(v_elems_3954_);
return v___x_3955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___boxed(lean_object* v_s_3956_, lean_object* v_elems_3957_){
_start:
{
lean_object* v_res_3958_; 
v_res_3958_ = l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray(v_s_3956_, v_elems_3957_);
lean_dec_ref(v_s_3956_);
return v_res_3958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0(lean_object* v_as_3959_, size_t v_sz_3960_, size_t v_i_3961_, lean_object* v_bs_3962_){
_start:
{
lean_object* v___x_3963_; 
v___x_3963_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(v_sz_3960_, v_i_3961_, v_bs_3962_);
return v___x_3963_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___boxed(lean_object* v_as_3964_, lean_object* v_sz_3965_, lean_object* v_i_3966_, lean_object* v_bs_3967_){
_start:
{
size_t v_sz_boxed_3968_; size_t v_i_boxed_3969_; lean_object* v_res_3970_; 
v_sz_boxed_3968_ = lean_unbox_usize(v_sz_3965_);
lean_dec(v_sz_3965_);
v_i_boxed_3969_ = lean_unbox_usize(v_i_3966_);
lean_dec(v_i_3966_);
v_res_3970_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0(v_as_3964_, v_sz_boxed_3968_, v_i_boxed_3969_, v_bs_3967_);
lean_dec_ref(v_as_3964_);
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(size_t v_sz_3973_, size_t v_i_3974_, lean_object* v_bs_3975_){
_start:
{
uint8_t v___x_3976_; 
v___x_3976_ = lean_usize_dec_lt(v_i_3974_, v_sz_3973_);
if (v___x_3976_ == 0)
{
return v_bs_3975_;
}
else
{
lean_object* v_v_3977_; lean_object* v___x_3978_; lean_object* v_bs_x27_3979_; lean_object* v___y_3981_; 
v_v_3977_ = lean_array_uget(v_bs_3975_, v_i_3974_);
v___x_3978_ = lean_unsigned_to_nat(0u);
v_bs_x27_3979_ = lean_array_uset(v_bs_3975_, v_i_3974_, v___x_3978_);
if (lean_obj_tag(v_v_3977_) == 0)
{
v___y_3981_ = v_v_3977_;
goto v___jp_3980_;
}
else
{
lean_object* v_docs_3986_; lean_object* v___x_3988_; uint8_t v_isShared_3989_; uint8_t v_isSharedCheck_4000_; 
v_docs_3986_ = lean_ctor_get(v_v_3977_, 0);
v_isSharedCheck_4000_ = !lean_is_exclusive(v_v_3977_);
if (v_isSharedCheck_4000_ == 0)
{
v___x_3988_ = v_v_3977_;
v_isShared_3989_ = v_isSharedCheck_4000_;
goto v_resetjp_3987_;
}
else
{
lean_inc(v_docs_3986_);
lean_dec(v_v_3977_);
v___x_3988_ = lean_box(0);
v_isShared_3989_ = v_isSharedCheck_4000_;
goto v_resetjp_3987_;
}
v_resetjp_3987_:
{
lean_object* v___x_3990_; lean_object* v___x_3991_; uint8_t v___x_3992_; 
v___x_3990_ = lean_array_get_size(v_docs_3986_);
v___x_3991_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_3992_ = lean_nat_dec_lt(v___x_3978_, v___x_3990_);
if (v___x_3992_ == 0)
{
lean_object* v___x_3993_; 
lean_del_object(v___x_3988_);
lean_dec_ref(v_docs_3986_);
v___x_3993_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___closed__0));
v___y_3981_ = v___x_3993_;
goto v___jp_3980_;
}
else
{
size_t v___x_3994_; size_t v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3998_; 
v___x_3994_ = ((size_t)0ULL);
v___x_3995_ = lean_usize_of_nat(v___x_3990_);
v___x_3996_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_docs_3986_, v___x_3994_, v___x_3995_, v___x_3991_);
lean_dec_ref(v_docs_3986_);
if (v_isShared_3989_ == 0)
{
lean_ctor_set(v___x_3988_, 0, v___x_3996_);
v___x_3998_ = v___x_3988_;
goto v_reusejp_3997_;
}
else
{
lean_object* v_reuseFailAlloc_3999_; 
v_reuseFailAlloc_3999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3999_, 0, v___x_3996_);
v___x_3998_ = v_reuseFailAlloc_3999_;
goto v_reusejp_3997_;
}
v_reusejp_3997_:
{
v___y_3981_ = v___x_3998_;
goto v___jp_3980_;
}
}
}
}
v___jp_3980_:
{
size_t v___x_3982_; size_t v___x_3983_; lean_object* v___x_3984_; 
v___x_3982_ = ((size_t)1ULL);
v___x_3983_ = lean_usize_add(v_i_3974_, v___x_3982_);
v___x_3984_ = lean_array_uset(v_bs_x27_3979_, v_i_3974_, v___y_3981_);
v_i_3974_ = v___x_3983_;
v_bs_3975_ = v___x_3984_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___boxed(lean_object* v_sz_4001_, lean_object* v_i_4002_, lean_object* v_bs_4003_){
_start:
{
size_t v_sz_boxed_4004_; size_t v_i_boxed_4005_; lean_object* v_res_4006_; 
v_sz_boxed_4004_ = lean_unbox_usize(v_sz_4001_);
lean_dec(v_sz_4001_);
v_i_boxed_4005_ = lean_unbox_usize(v_i_4002_);
lean_dec(v_i_4002_);
v_res_4006_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(v_sz_boxed_4004_, v_i_boxed_4005_, v_bs_4003_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(lean_object* v_as_4007_, lean_object* v_j_4008_){
_start:
{
lean_object* v___x_4013_; uint8_t v___x_4014_; 
v___x_4013_ = lean_array_get_size(v_as_4007_);
v___x_4014_ = lean_nat_dec_lt(v_j_4008_, v___x_4013_);
if (v___x_4014_ == 0)
{
lean_object* v___x_4015_; 
lean_dec(v_j_4008_);
v___x_4015_ = lean_box(0);
return v___x_4015_;
}
else
{
lean_object* v___x_4016_; 
v___x_4016_ = lean_array_fget(v_as_4007_, v_j_4008_);
if (lean_obj_tag(v___x_4016_) == 0)
{
lean_dec_ref_known(v___x_4016_, 1);
goto v___jp_4009_;
}
else
{
lean_object* v_docs_4017_; lean_object* v___x_4019_; uint8_t v_isShared_4020_; uint8_t v_isSharedCheck_4027_; 
v_docs_4017_ = lean_ctor_get(v___x_4016_, 0);
v_isSharedCheck_4027_ = !lean_is_exclusive(v___x_4016_);
if (v_isSharedCheck_4027_ == 0)
{
v___x_4019_ = v___x_4016_;
v_isShared_4020_ = v_isSharedCheck_4027_;
goto v_resetjp_4018_;
}
else
{
lean_inc(v_docs_4017_);
lean_dec(v___x_4016_);
v___x_4019_ = lean_box(0);
v_isShared_4020_ = v_isSharedCheck_4027_;
goto v_resetjp_4018_;
}
v_resetjp_4018_:
{
lean_object* v___x_4021_; lean_object* v___x_4022_; uint8_t v___x_4023_; 
v___x_4021_ = lean_array_get_size(v_docs_4017_);
lean_dec_ref(v_docs_4017_);
v___x_4022_ = lean_unsigned_to_nat(0u);
v___x_4023_ = lean_nat_dec_eq(v___x_4021_, v___x_4022_);
if (v___x_4023_ == 0)
{
lean_object* v___x_4025_; 
if (v_isShared_4020_ == 0)
{
lean_ctor_set(v___x_4019_, 0, v_j_4008_);
v___x_4025_ = v___x_4019_;
goto v_reusejp_4024_;
}
else
{
lean_object* v_reuseFailAlloc_4026_; 
v_reuseFailAlloc_4026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4026_, 0, v_j_4008_);
v___x_4025_ = v_reuseFailAlloc_4026_;
goto v_reusejp_4024_;
}
v_reusejp_4024_:
{
return v___x_4025_;
}
}
else
{
lean_del_object(v___x_4019_);
goto v___jp_4009_;
}
}
}
}
v___jp_4009_:
{
lean_object* v___x_4010_; lean_object* v___x_4011_; 
v___x_4010_ = lean_unsigned_to_nat(1u);
v___x_4011_ = lean_nat_add(v_j_4008_, v___x_4010_);
lean_dec(v_j_4008_);
v_j_4008_ = v___x_4011_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2___boxed(lean_object* v_as_4028_, lean_object* v_j_4029_){
_start:
{
lean_object* v_res_4030_; 
v_res_4030_ = l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(v_as_4028_, v_j_4029_);
lean_dec_ref(v_as_4028_);
return v_res_4030_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(size_t v_sz_4031_, size_t v_i_4032_, lean_object* v_bs_4033_){
_start:
{
uint8_t v___x_4034_; 
v___x_4034_ = lean_usize_dec_lt(v_i_4032_, v_sz_4031_);
if (v___x_4034_ == 0)
{
return v_bs_4033_;
}
else
{
lean_object* v_v_4035_; lean_object* v___x_4036_; lean_object* v_bs_x27_4037_; lean_object* v___y_4039_; 
v_v_4035_ = lean_array_uget(v_bs_4033_, v_i_4032_);
v___x_4036_ = lean_unsigned_to_nat(0u);
v_bs_x27_4037_ = lean_array_uset(v_bs_4033_, v_i_4032_, v___x_4036_);
if (lean_obj_tag(v_v_4035_) == 0)
{
lean_object* v_doc_4044_; 
v_doc_4044_ = lean_ctor_get(v_v_4035_, 0);
lean_inc_ref(v_doc_4044_);
lean_dec_ref_known(v_v_4035_, 1);
v___y_4039_ = v_doc_4044_;
goto v___jp_4038_;
}
else
{
lean_object* v_docs_4045_; lean_object* v___x_4046_; 
v_docs_4045_ = lean_ctor_get(v_v_4035_, 0);
lean_inc_ref(v_docs_4045_);
lean_dec_ref_known(v_v_4035_, 1);
v___x_4046_ = l_Lean_Fmt_Layouts_fill(v_docs_4045_);
lean_dec_ref(v_docs_4045_);
v___y_4039_ = v___x_4046_;
goto v___jp_4038_;
}
v___jp_4038_:
{
size_t v___x_4040_; size_t v___x_4041_; lean_object* v___x_4042_; 
v___x_4040_ = ((size_t)1ULL);
v___x_4041_ = lean_usize_add(v_i_4032_, v___x_4040_);
v___x_4042_ = lean_array_uset(v_bs_x27_4037_, v_i_4032_, v___y_4039_);
v_i_4032_ = v___x_4041_;
v_bs_4033_ = v___x_4042_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0___boxed(lean_object* v_sz_4047_, lean_object* v_i_4048_, lean_object* v_bs_4049_){
_start:
{
size_t v_sz_boxed_4050_; size_t v_i_boxed_4051_; lean_object* v_res_4052_; 
v_sz_boxed_4050_ = lean_unbox_usize(v_sz_4047_);
lean_dec(v_sz_4047_);
v_i_boxed_4051_ = lean_unbox_usize(v_i_4048_);
lean_dec(v_i_4048_);
v_res_4052_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(v_sz_boxed_4050_, v_i_boxed_4051_, v_bs_4049_);
return v_res_4052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication(lean_object* v_lb_4054_, lean_object* v_terms_4055_, lean_object* v_rb_4056_){
_start:
{
lean_object* v_terms_4058_; size_t v_sz_4066_; size_t v___x_4067_; lean_object* v_terms_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; uint8_t v___x_4071_; 
v_sz_4066_ = lean_array_size(v_terms_4055_);
v___x_4067_ = ((size_t)0ULL);
v_terms_4068_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(v_sz_4066_, v___x_4067_, v_terms_4055_);
v___x_4069_ = lean_unsigned_to_nat(1u);
v___x_4070_ = lean_array_get_size(v_terms_4068_);
v___x_4071_ = lean_nat_dec_lt(v___x_4069_, v___x_4070_);
if (v___x_4071_ == 0)
{
v_terms_4058_ = v_terms_4068_;
goto v___jp_4057_;
}
else
{
lean_object* v___x_4072_; lean_object* v_firstElemsIdx_x3f_4073_; 
v___x_4072_ = lean_unsigned_to_nat(0u);
v_firstElemsIdx_x3f_4073_ = l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(v_terms_4068_, v___x_4072_);
if (lean_obj_tag(v_firstElemsIdx_x3f_4073_) == 1)
{
lean_object* v_val_4074_; uint8_t v___x_4075_; 
v_val_4074_ = lean_ctor_get(v_firstElemsIdx_x3f_4073_, 0);
lean_inc(v_val_4074_);
lean_dec_ref_known(v_firstElemsIdx_x3f_4073_, 1);
v___x_4075_ = lean_nat_dec_lt(v_val_4074_, v___x_4070_);
if (v___x_4075_ == 0)
{
lean_dec(v_val_4074_);
v_terms_4058_ = v_terms_4068_;
goto v___jp_4057_;
}
else
{
lean_object* v_xs_4076_; lean_object* v_v_4077_; lean_object* v___x_4078_; lean_object* v_xs_x27_4079_; lean_object* v___y_4081_; 
v_xs_4076_ = lean_ensure_exclusive_array(v_terms_4068_);
v_v_4077_ = lean_array_fget_borrowed(v_xs_4076_, v_val_4074_);
v___x_4078_ = lean_box(0);
v_xs_x27_4079_ = lean_array_fset_exclusive_no_dec(v_xs_4076_, v_val_4074_, v___x_4078_);
if (lean_obj_tag(v_v_4077_) == 0)
{
v___y_4081_ = v_v_4077_;
goto v___jp_4080_;
}
else
{
lean_object* v_docs_4083_; lean_object* v___x_4084_; uint8_t v___x_4085_; 
v_docs_4083_ = lean_ctor_get(v_v_4077_, 0);
v___x_4084_ = lean_array_get_size(v_docs_4083_);
v___x_4085_ = lean_nat_dec_lt(v___x_4072_, v___x_4084_);
if (v___x_4085_ == 0)
{
v___y_4081_ = v_v_4077_;
goto v___jp_4080_;
}
else
{
lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4097_; 
lean_inc_ref(v_docs_4083_);
v_isSharedCheck_4097_ = !lean_is_exclusive(v_v_4077_);
if (v_isSharedCheck_4097_ == 0)
{
lean_object* v_unused_4098_; 
v_unused_4098_ = lean_ctor_get(v_v_4077_, 0);
lean_dec(v_unused_4098_);
v___x_4087_ = v_v_4077_;
v_isShared_4088_ = v_isSharedCheck_4097_;
goto v_resetjp_4086_;
}
else
{
lean_dec(v_v_4077_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4097_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v_xs_4089_; lean_object* v_v_4090_; lean_object* v_xs_x27_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4095_; 
v_xs_4089_ = lean_ensure_exclusive_array(v_docs_4083_);
v_v_4090_ = lean_array_fget_borrowed(v_xs_4089_, v___x_4072_);
v_xs_x27_4091_ = lean_array_fset_exclusive_no_dec(v_xs_4089_, v___x_4072_, v___x_4078_);
v___x_4092_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4090_);
v___x_4093_ = lean_array_fset(v_xs_x27_4091_, v___x_4072_, v___x_4092_);
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 0, v___x_4093_);
v___x_4095_ = v___x_4087_;
goto v_reusejp_4094_;
}
else
{
lean_object* v_reuseFailAlloc_4096_; 
v_reuseFailAlloc_4096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4096_, 0, v___x_4093_);
v___x_4095_ = v_reuseFailAlloc_4096_;
goto v_reusejp_4094_;
}
v_reusejp_4094_:
{
v___y_4081_ = v___x_4095_;
goto v___jp_4080_;
}
}
}
}
v___jp_4080_:
{
lean_object* v___x_4082_; 
v___x_4082_ = lean_array_fset(v_xs_x27_4079_, v_val_4074_, v___y_4081_);
lean_dec(v_val_4074_);
v_terms_4058_ = v___x_4082_;
goto v___jp_4057_;
}
}
}
else
{
lean_dec(v_firstElemsIdx_x3f_4073_);
v_terms_4058_ = v_terms_4068_;
goto v___jp_4057_;
}
}
v___jp_4057_:
{
lean_object* v___x_4059_; size_t v_sz_4060_; size_t v___x_4061_; lean_object* v_terms_x27_4062_; lean_object* v_terms_x27_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; 
v___x_4059_ = ((lean_object*)(l_Lean_Fmt_Layouts_metaApplication___closed__0));
v_sz_4060_ = lean_array_size(v_terms_4058_);
v___x_4061_ = ((size_t)0ULL);
v_terms_x27_4062_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(v_sz_4060_, v___x_4061_, v_terms_4058_);
v_terms_x27_4063_ = l_Lean_Fmt_Layouts_sepFill(v___x_4059_, v_terms_x27_4062_);
lean_dec_ref(v_terms_x27_4062_);
v___x_4064_ = ((lean_object*)(l_Lean_Fmt_Layouts_parens___closed__0));
v___x_4065_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4054_, v_terms_x27_4063_, v_rb_4056_, v___x_4064_);
return v___x_4065_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_pipeOperator(lean_object* v_chain_4101_){
_start:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; 
v___x_4102_ = ((lean_object*)(l_Lean_Fmt_Layouts_pipeOperator___closed__0));
v___x_4103_ = l_Lean_Fmt_Layouts_infixOperator(v_chain_4101_, v___x_4102_);
return v___x_4103_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0(void){
_start:
{
uint8_t v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; 
v___x_4104_ = 1;
v___x_4105_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_4106_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4106_, 0, v___x_4105_);
lean_ctor_set_uint8(v___x_4106_, sizeof(void*)*1, v___x_4104_);
return v___x_4106_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default(void){
_start:
{
lean_object* v___x_4107_; 
v___x_4107_ = lean_obj_once(&l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0, &l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0_once, _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0);
return v___x_4107_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock(void){
_start:
{
lean_object* v___x_4108_; 
v___x_4108_ = l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___lam__0(lean_object* v_block_4109_){
_start:
{
uint8_t v___x_4110_; lean_object* v___x_4111_; 
v___x_4110_ = 1;
v___x_4111_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4111_, 0, v_block_4109_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*1, v___x_4110_);
return v___x_4111_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(lean_object* v_val_4114_, uint8_t v___x_4115_, lean_object* v___x_4116_, lean_object* v_____r_4117_, lean_object* v_stickyAcc_4118_){
_start:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; 
v___x_4119_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v_val_4114_, v___x_4115_);
v___x_4120_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v___x_4116_, v_stickyAcc_4118_, v___x_4119_);
lean_dec(v___x_4119_);
v___x_4121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4121_, 0, v___x_4120_);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1___boxed(lean_object* v_val_4122_, lean_object* v___x_4123_, lean_object* v___x_4124_, lean_object* v_____r_4125_, lean_object* v_stickyAcc_4126_){
_start:
{
uint8_t v___x_1011__boxed_4127_; lean_object* v_res_4128_; 
v___x_1011__boxed_4127_ = lean_unbox(v___x_4123_);
v_res_4128_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(v_val_4122_, v___x_1011__boxed_4127_, v___x_4124_, v_____r_4125_, v_stickyAcc_4126_);
lean_dec_ref(v_val_4122_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(lean_object* v_upperBound_4129_, lean_object* v___y_4130_, lean_object* v___x_4131_, lean_object* v_a_4132_, lean_object* v_b_4133_){
_start:
{
uint8_t v___x_4134_; 
v___x_4134_ = lean_nat_dec_lt(v_a_4132_, v_upperBound_4129_);
if (v___x_4134_ == 0)
{
lean_dec(v_a_4132_);
return v_b_4133_;
}
else
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v_block_4137_; uint8_t v_hardNestedIfFirst_4138_; lean_object* v___x_4139_; lean_object* v_a_4141_; lean_object* v___y_4145_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; 
v___x_4135_ = l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
v___x_4136_ = lean_array_get_borrowed(v___x_4135_, v___y_4130_, v_a_4132_);
v_block_4137_ = lean_ctor_get(v___x_4136_, 0);
v_hardNestedIfFirst_4138_ = lean_ctor_get_uint8(v___x_4136_, sizeof(void*)*1);
v___x_4139_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_b_4133_);
v___x_4148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4148_, 0, v_b_4133_);
v___x_4149_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0);
v___x_4150_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4148_, v___x_4149_);
v___x_4151_ = lean_box(0);
lean_inc_ref_n(v_block_4137_, 2);
v___x_4152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4152_, 0, v_block_4137_);
v___x_4153_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4153_, 0, v___x_4151_);
lean_ctor_set(v___x_4153_, 1, v___x_4152_);
lean_ctor_set(v___x_4153_, 2, v___x_4151_);
v___x_4154_ = lean_unsigned_to_nat(2u);
v___x_4155_ = lean_mk_empty_array_with_capacity(v___x_4154_);
lean_inc_ref(v___x_4155_);
v___x_4156_ = lean_array_push(v___x_4155_, v___x_4150_);
v___x_4157_ = lean_array_push(v___x_4156_, v___x_4153_);
v___x_4158_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4157_);
lean_dec_ref(v___x_4157_);
v___x_4159_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_4158_);
v___x_4160_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_block_4137_);
if (lean_obj_tag(v___x_4160_) == 1)
{
lean_object* v_val_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4185_; 
v_val_4161_ = lean_ctor_get(v___x_4160_, 0);
v_isSharedCheck_4185_ = !lean_is_exclusive(v___x_4160_);
if (v_isSharedCheck_4185_ == 0)
{
v___x_4163_ = v___x_4160_;
v_isShared_4164_ = v_isSharedCheck_4185_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_val_4161_);
lean_dec(v___x_4160_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4185_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v_stickyVariant_4165_; lean_object* v___x_4166_; lean_object* v___x_4168_; 
v_stickyVariant_4165_ = lean_ctor_get(v_val_4161_, 0);
v___x_4166_ = l_Lean_Fmt_TaggedDoc_flattened(v_b_4133_);
if (v_isShared_4164_ == 0)
{
lean_ctor_set(v___x_4163_, 0, v___x_4166_);
v___x_4168_ = v___x_4163_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4184_; 
v_reuseFailAlloc_4184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4184_, 0, v___x_4166_);
v___x_4168_ = v_reuseFailAlloc_4184_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; 
v___x_4169_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1);
v___x_4170_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4168_, v___x_4169_);
lean_inc_ref(v_stickyVariant_4165_);
v___x_4171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4171_, 0, v_stickyVariant_4165_);
v___x_4172_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4172_, 0, v___x_4151_);
lean_ctor_set(v___x_4172_, 1, v___x_4171_);
lean_ctor_set(v___x_4172_, 2, v___x_4151_);
v___x_4173_ = lean_array_push(v___x_4155_, v___x_4170_);
v___x_4174_ = lean_array_push(v___x_4173_, v___x_4172_);
v___x_4175_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4174_);
lean_dec_ref(v___x_4174_);
if (v_hardNestedIfFirst_4138_ == 0)
{
goto v___jp_4176_;
}
else
{
lean_object* v___x_4179_; uint8_t v___x_4180_; 
v___x_4179_ = lean_nat_sub(v___x_4131_, v___x_4139_);
v___x_4180_ = lean_nat_dec_lt(v_a_4132_, v___x_4179_);
lean_dec(v___x_4179_);
if (v___x_4180_ == 0)
{
goto v___jp_4176_;
}
else
{
lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v___x_4181_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_4175_);
v___x_4182_ = lean_box(0);
v___x_4183_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(v_val_4161_, v___x_4134_, v___x_4159_, v___x_4182_, v___x_4181_);
lean_dec(v_val_4161_);
v___y_4145_ = v___x_4183_;
goto v___jp_4144_;
}
}
v___jp_4176_:
{
lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4177_ = lean_box(0);
v___x_4178_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(v_val_4161_, v___x_4134_, v___x_4159_, v___x_4177_, v___x_4175_);
lean_dec(v_val_4161_);
v___y_4145_ = v___x_4178_;
goto v___jp_4144_;
}
}
}
}
else
{
lean_dec(v___x_4160_);
lean_dec_ref(v___x_4155_);
lean_dec_ref(v_b_4133_);
v_a_4141_ = v___x_4159_;
goto v___jp_4140_;
}
v___jp_4140_:
{
lean_object* v___x_4142_; 
v___x_4142_ = lean_nat_add(v_a_4132_, v___x_4139_);
lean_dec(v_a_4132_);
v_a_4132_ = v___x_4142_;
v_b_4133_ = v_a_4141_;
goto _start;
}
v___jp_4144_:
{
if (lean_ptr_tag(v___y_4145_) == 0)
{
lean_object* v_a_4146_; 
lean_dec(v_a_4132_);
v_a_4146_ = lean_ctor_get(v___y_4145_, 0);
lean_inc(v_a_4146_);
lean_dec_ref_known(v___y_4145_, 1);
return v_a_4146_;
}
else
{
lean_object* v_a_4147_; 
v_a_4147_ = lean_ctor_get(v___y_4145_, 0);
lean_inc(v_a_4147_);
lean_dec_ref_known(v___y_4145_, 1);
v_a_4141_ = v_a_4147_;
goto v___jp_4140_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___boxed(lean_object* v_upperBound_4186_, lean_object* v___y_4187_, lean_object* v___x_4188_, lean_object* v_a_4189_, lean_object* v_b_4190_){
_start:
{
lean_object* v_res_4191_; 
v_res_4191_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(v_upperBound_4186_, v___y_4187_, v___x_4188_, v_a_4189_, v_b_4190_);
lean_dec(v___x_4188_);
lean_dec_ref(v___y_4187_);
lean_dec(v_upperBound_4186_);
return v_res_4191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(lean_object* v_as_4192_, size_t v_i_4193_, size_t v_stop_4194_, lean_object* v_b_4195_){
_start:
{
lean_object* v___y_4197_; uint8_t v___x_4201_; 
v___x_4201_ = lean_usize_dec_eq(v_i_4193_, v_stop_4194_);
if (v___x_4201_ == 0)
{
lean_object* v___x_4202_; lean_object* v_block_4203_; uint8_t v___x_4204_; 
v___x_4202_ = lean_array_uget_borrowed(v_as_4192_, v_i_4193_);
v_block_4203_ = lean_ctor_get(v___x_4202_, 0);
v___x_4204_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_block_4203_);
if (v___x_4204_ == 0)
{
lean_object* v___x_4205_; 
lean_inc(v___x_4202_);
v___x_4205_ = lean_array_push(v_b_4195_, v___x_4202_);
v___y_4197_ = v___x_4205_;
goto v___jp_4196_;
}
else
{
v___y_4197_ = v_b_4195_;
goto v___jp_4196_;
}
}
else
{
return v_b_4195_;
}
v___jp_4196_:
{
size_t v___x_4198_; size_t v___x_4199_; 
v___x_4198_ = ((size_t)1ULL);
v___x_4199_ = lean_usize_add(v_i_4193_, v___x_4198_);
v_i_4193_ = v___x_4199_;
v_b_4195_ = v___y_4197_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1___boxed(lean_object* v_as_4206_, lean_object* v_i_4207_, lean_object* v_stop_4208_, lean_object* v_b_4209_){
_start:
{
size_t v_i_boxed_4210_; size_t v_stop_boxed_4211_; lean_object* v_res_4212_; 
v_i_boxed_4210_ = lean_unbox_usize(v_i_4207_);
lean_dec(v_i_4207_);
v_stop_boxed_4211_ = lean_unbox_usize(v_stop_4208_);
lean_dec(v_stop_4208_);
v_res_4212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(v_as_4206_, v_i_boxed_4210_, v_stop_boxed_4211_, v_b_4209_);
lean_dec_ref(v_as_4206_);
return v_res_4212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_blocks(lean_object* v_blocks_4215_, uint8_t v_format_4216_){
_start:
{
lean_object* v___y_4218_; lean_object* v___y_4219_; lean_object* v___y_4220_; lean_object* v___y_4221_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___y_4227_; lean_object* v___x_4237_; lean_object* v___x_4238_; uint8_t v___x_4239_; 
v___x_4224_ = l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
v___x_4225_ = lean_unsigned_to_nat(0u);
v___x_4237_ = lean_array_get_size(v_blocks_4215_);
v___x_4238_ = ((lean_object*)(l_Lean_Fmt_Layouts_blocks___closed__0));
v___x_4239_ = lean_nat_dec_lt(v___x_4225_, v___x_4237_);
if (v___x_4239_ == 0)
{
v___y_4227_ = v___x_4238_;
goto v___jp_4226_;
}
else
{
size_t v___x_4240_; size_t v___x_4241_; lean_object* v___x_4242_; 
v___x_4240_ = ((size_t)0ULL);
v___x_4241_ = lean_usize_of_nat(v___x_4237_);
v___x_4242_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(v_blocks_4215_, v___x_4240_, v___x_4241_, v___x_4238_);
v___y_4227_ = v___x_4242_;
goto v___jp_4226_;
}
v___jp_4217_:
{
lean_object* v___x_4222_; 
v___x_4222_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(v___y_4218_, v___y_4220_, v___y_4218_, v___y_4219_, v___y_4221_);
lean_dec_ref(v___y_4220_);
lean_dec(v___y_4218_);
if (v_format_4216_ == 0)
{
return v___x_4222_;
}
else
{
lean_object* v___x_4223_; 
v___x_4223_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4222_);
return v___x_4223_;
}
}
v___jp_4226_:
{
lean_object* v___x_4228_; uint8_t v___x_4229_; 
v___x_4228_ = lean_array_get_size(v___y_4227_);
v___x_4229_ = lean_nat_dec_eq(v___x_4228_, v___x_4225_);
if (v___x_4229_ == 0)
{
lean_object* v___x_4230_; lean_object* v_block_4231_; uint8_t v_hardNestedIfFirst_4232_; lean_object* v___x_4233_; uint8_t v___x_4234_; 
v___x_4230_ = lean_array_get_borrowed(v___x_4224_, v___y_4227_, v___x_4225_);
v_block_4231_ = lean_ctor_get(v___x_4230_, 0);
v_hardNestedIfFirst_4232_ = lean_ctor_get_uint8(v___x_4230_, sizeof(void*)*1);
v___x_4233_ = lean_unsigned_to_nat(1u);
v___x_4234_ = lean_nat_dec_eq(v___x_4228_, v___x_4233_);
if (v___x_4234_ == 0)
{
if (v_hardNestedIfFirst_4232_ == 0)
{
lean_inc_ref(v_block_4231_);
v___y_4218_ = v___x_4228_;
v___y_4219_ = v___x_4233_;
v___y_4220_ = v___y_4227_;
v___y_4221_ = v_block_4231_;
goto v___jp_4217_;
}
else
{
lean_object* v___x_4235_; 
lean_inc_ref(v_block_4231_);
v___x_4235_ = l_Lean_Fmt_TaggedDoc_hardNested(v_block_4231_);
v___y_4218_ = v___x_4228_;
v___y_4219_ = v___x_4233_;
v___y_4220_ = v___y_4227_;
v___y_4221_ = v___x_4235_;
goto v___jp_4217_;
}
}
else
{
lean_inc_ref(v_block_4231_);
lean_dec_ref(v___y_4227_);
return v_block_4231_;
}
}
else
{
lean_object* v___x_4236_; 
lean_dec_ref(v___y_4227_);
v___x_4236_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_4236_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_blocks___boxed(lean_object* v_blocks_4243_, lean_object* v_format_4244_){
_start:
{
uint8_t v_format_boxed_4245_; lean_object* v_res_4246_; 
v_format_boxed_4245_ = lean_unbox(v_format_4244_);
v_res_4246_ = l_Lean_Fmt_Layouts_blocks(v_blocks_4243_, v_format_boxed_4245_);
lean_dec_ref(v_blocks_4243_);
return v_res_4246_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0(lean_object* v_upperBound_4247_, lean_object* v___y_4248_, lean_object* v___x_4249_, lean_object* v_inst_4250_, lean_object* v_R_4251_, lean_object* v_a_4252_, lean_object* v_b_4253_, lean_object* v_c_4254_){
_start:
{
lean_object* v___x_4255_; 
v___x_4255_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(v_upperBound_4247_, v___y_4248_, v___x_4249_, v_a_4252_, v_b_4253_);
return v___x_4255_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___boxed(lean_object* v_upperBound_4256_, lean_object* v___y_4257_, lean_object* v___x_4258_, lean_object* v_inst_4259_, lean_object* v_R_4260_, lean_object* v_a_4261_, lean_object* v_b_4262_, lean_object* v_c_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0(v_upperBound_4256_, v___y_4257_, v___x_4258_, v_inst_4259_, v_R_4260_, v_a_4261_, v_b_4262_, v_c_4263_);
lean_dec(v___x_4258_);
lean_dec_ref(v___y_4257_);
lean_dec(v_upperBound_4256_);
return v_res_4264_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_tuple___closed__0(void){
_start:
{
uint8_t v___x_4265_; uint8_t v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4265_ = 0;
v___x_4266_ = 1;
v___x_4267_ = l_Lean_Fmt_TaggedDoc_break;
v___x_4268_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_4268_, 0, v___x_4267_);
lean_ctor_set_uint8(v___x_4268_, sizeof(void*)*1, v___x_4266_);
lean_ctor_set_uint8(v___x_4268_, sizeof(void*)*1 + 1, v___x_4265_);
return v___x_4268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_tuple(lean_object* v_sep_4271_, lean_object* v_lb_4272_, lean_object* v_fields_4273_, lean_object* v_rb_4274_){
_start:
{
uint8_t v___x_4275_; lean_object* v_fields_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; uint8_t v___x_4279_; 
v___x_4275_ = 1;
lean_inc_ref(v_sep_4271_);
v_fields_4276_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_4271_, v_fields_4273_, v___x_4275_);
v___x_4277_ = lean_array_get_size(v_fields_4276_);
v___x_4278_ = lean_unsigned_to_nat(1u);
v___x_4279_ = lean_nat_dec_eq(v___x_4277_, v___x_4278_);
if (v___x_4279_ == 0)
{
lean_object* v___x_4280_; lean_object* v_fields_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; 
v___x_4280_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2, &l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2_once, _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2);
v_fields_4281_ = l_Lean_Fmt_Layouts_sepArray(v_sep_4271_, v_fields_4276_, v___x_4280_);
lean_dec_ref(v_fields_4276_);
v___x_4282_ = lean_obj_once(&l_Lean_Fmt_Layouts_tuple___closed__0, &l_Lean_Fmt_Layouts_tuple___closed__0_once, _init_l_Lean_Fmt_Layouts_tuple___closed__0);
v___x_4283_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4272_, v_fields_4281_, v_rb_4274_, v___x_4282_);
return v___x_4283_;
}
else
{
lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; 
lean_dec_ref(v_sep_4271_);
v___x_4284_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_4285_ = lean_unsigned_to_nat(0u);
v___x_4286_ = lean_array_get(v___x_4284_, v_fields_4276_, v___x_4285_);
lean_dec_ref(v_fields_4276_);
v___x_4287_ = ((lean_object*)(l_Lean_Fmt_Layouts_tuple___closed__1));
v___x_4288_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4272_, v___x_4286_, v_rb_4274_, v___x_4287_);
return v___x_4288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_tuple___boxed(lean_object* v_sep_4289_, lean_object* v_lb_4290_, lean_object* v_fields_4291_, lean_object* v_rb_4292_){
_start:
{
lean_object* v_res_4293_; 
v_res_4293_ = l_Lean_Fmt_Layouts_tuple(v_sep_4289_, v_lb_4290_, v_fields_4291_, v_rb_4292_);
lean_dec_ref(v_fields_4291_);
return v_res_4293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_collection(lean_object* v_sep_4294_, lean_object* v_lb_4295_, lean_object* v_elems_4296_, lean_object* v_rb_4297_, lean_object* v_format_4298_){
_start:
{
lean_object* v___y_4300_; uint8_t v___x_4315_; lean_object* v_elems_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; uint8_t v___x_4319_; 
v___x_4315_ = 1;
lean_inc_ref(v_sep_4294_);
v_elems_4316_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_4294_, v_elems_4296_, v___x_4315_);
v___x_4317_ = lean_unsigned_to_nat(1u);
v___x_4318_ = l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(v_elems_4316_);
v___x_4319_ = lean_nat_dec_lt(v___x_4317_, v___x_4318_);
lean_dec(v___x_4318_);
if (v___x_4319_ == 0)
{
v___y_4300_ = v_elems_4316_;
goto v___jp_4299_;
}
else
{
lean_object* v___x_4320_; lean_object* v___x_4321_; uint8_t v___x_4322_; 
v___x_4320_ = lean_unsigned_to_nat(0u);
v___x_4321_ = lean_array_get_size(v_elems_4316_);
v___x_4322_ = lean_nat_dec_lt(v___x_4320_, v___x_4321_);
if (v___x_4322_ == 0)
{
v___y_4300_ = v_elems_4316_;
goto v___jp_4299_;
}
else
{
lean_object* v_xs_4323_; lean_object* v_v_4324_; lean_object* v___x_4325_; lean_object* v_xs_x27_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; 
v_xs_4323_ = lean_ensure_exclusive_array(v_elems_4316_);
v_v_4324_ = lean_array_fget_borrowed(v_xs_4323_, v___x_4320_);
v___x_4325_ = lean_box(0);
v_xs_x27_4326_ = lean_array_fset_exclusive_no_dec(v_xs_4323_, v___x_4320_, v___x_4325_);
v___x_4327_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4324_);
v___x_4328_ = lean_array_fset(v_xs_x27_4326_, v___x_4320_, v___x_4327_);
v___y_4300_ = v___x_4328_;
goto v___jp_4299_;
}
}
v___jp_4299_:
{
uint8_t v_spacing_4301_; lean_object* v___x_4303_; uint8_t v_isShared_4304_; uint8_t v_isSharedCheck_4314_; 
v_spacing_4301_ = lean_ctor_get_uint8(v_format_4298_, 0);
v_isSharedCheck_4314_ = !lean_is_exclusive(v_format_4298_);
if (v_isSharedCheck_4314_ == 0)
{
v___x_4303_ = v_format_4298_;
v_isShared_4304_ = v_isSharedCheck_4314_;
goto v_resetjp_4302_;
}
else
{
lean_dec(v_format_4298_);
v___x_4303_ = lean_box(0);
v_isShared_4304_ = v_isSharedCheck_4314_;
goto v_resetjp_4302_;
}
v_resetjp_4302_:
{
lean_object* v___x_4305_; lean_object* v_fields_4306_; uint8_t v___x_4307_; lean_object* v___x_4309_; 
v___x_4305_ = l_Lean_Fmt_Layouts_sepFill(v_sep_4294_, v___y_4300_);
lean_dec_ref(v___y_4300_);
v_fields_4306_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4305_);
v___x_4307_ = 1;
if (v_isShared_4304_ == 0)
{
v___x_4309_ = v___x_4303_;
goto v_reusejp_4308_;
}
else
{
lean_object* v_reuseFailAlloc_4313_; 
v_reuseFailAlloc_4313_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_4313_, 0, v_spacing_4301_);
v___x_4309_ = v_reuseFailAlloc_4313_;
goto v_reusejp_4308_;
}
v_reusejp_4308_:
{
lean_object* v_doc_4310_; uint8_t v___x_4311_; lean_object* v___x_4312_; 
lean_ctor_set_uint8(v___x_4309_, 1, v___x_4307_);
v_doc_4310_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4295_, v_fields_4306_, v_rb_4297_, v___x_4309_);
v___x_4311_ = 1;
lean_inc_ref(v_doc_4310_);
v___x_4312_ = l_Lean_Fmt_TaggedDoc_sticky(v_doc_4310_, v_doc_4310_, v___x_4311_);
return v___x_4312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_collection___boxed(lean_object* v_sep_4329_, lean_object* v_lb_4330_, lean_object* v_elems_4331_, lean_object* v_rb_4332_, lean_object* v_format_4333_){
_start:
{
lean_object* v_res_4334_; 
v_res_4334_ = l_Lean_Fmt_Layouts_collection(v_sep_4329_, v_lb_4330_, v_elems_4331_, v_rb_4332_, v_format_4333_);
lean_dec_ref(v_elems_4331_);
return v_res_4334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection___lam__0(lean_object* v_keyword_4335_, lean_object* v_collection_4336_){
_start:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; 
v___x_4337_ = lean_unsigned_to_nat(2u);
v___x_4338_ = lean_mk_empty_array_with_capacity(v___x_4337_);
v___x_4339_ = lean_array_push(v___x_4338_, v_keyword_4335_);
v___x_4340_ = lean_array_push(v___x_4339_, v_collection_4336_);
v___x_4341_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_4340_);
lean_dec_ref(v___x_4340_);
v___x_4342_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4341_);
return v___x_4342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection(lean_object* v_sep_4343_, lean_object* v_keyword_4344_, lean_object* v_lb_4345_, lean_object* v_elems_4346_, lean_object* v_rb_4347_, lean_object* v_format_4348_){
_start:
{
lean_object* v___f_4349_; lean_object* v_collection_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___f_4349_ = lean_alloc_closure((void*)(l_Lean_Fmt_Layouts_keywordPrefixedCollection___lam__0), 2, 1);
lean_closure_set(v___f_4349_, 0, v_keyword_4344_);
v_collection_4350_ = l_Lean_Fmt_Layouts_collection(v_sep_4343_, v_lb_4345_, v_elems_4346_, v_rb_4347_, v_format_4348_);
v___x_4351_ = lean_box(0);
v___x_4352_ = l_Lean_Fmt_TaggedDoc_propagateStickyness(v_collection_4350_, v___f_4349_, v___x_4351_);
return v___x_4352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection___boxed(lean_object* v_sep_4353_, lean_object* v_keyword_4354_, lean_object* v_lb_4355_, lean_object* v_elems_4356_, lean_object* v_rb_4357_, lean_object* v_format_4358_){
_start:
{
lean_object* v_res_4359_; 
v_res_4359_ = l_Lean_Fmt_Layouts_keywordPrefixedCollection(v_sep_4353_, v_keyword_4354_, v_lb_4355_, v_elems_4356_, v_rb_4357_, v_format_4358_);
lean_dec_ref(v_elems_4356_);
return v_res_4359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl(lean_object* v_x_4360_){
_start:
{
lean_object* v___x_4361_; 
v___x_4361_ = lean_obj_tag_nat(v_x_4360_);
return v___x_4361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl___boxed(lean_object* v_x_4362_){
_start:
{
lean_object* v_res_4363_; 
v_res_4363_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl(v_x_4362_);
lean_dec(v_x_4362_);
return v_res_4363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(lean_object* v_t_4364_, lean_object* v_k_4365_){
_start:
{
if (!lean_is_scalar(v_t_4364_))
{
uint8_t v_respectPseudoAlignment_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; 
v_respectPseudoAlignment_4366_ = lean_ctor_get_uint8(v_t_4364_, 0);
v___x_4367_ = lean_box(v_respectPseudoAlignment_4366_);
v___x_4368_ = lean_apply_1(v_k_4365_, v___x_4367_);
return v___x_4368_;
}
else
{
return v_k_4365_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg___boxed(lean_object* v_t_4369_, lean_object* v_k_4370_){
_start:
{
lean_object* v_res_4371_; 
v_res_4371_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4369_, v_k_4370_);
lean_dec(v_t_4369_);
return v_res_4371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim(lean_object* v_motive_4372_, lean_object* v_ctorIdx_4373_, lean_object* v_t_4374_, lean_object* v_h_4375_, lean_object* v_k_4376_){
_start:
{
lean_object* v___x_4377_; 
v___x_4377_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4374_, v_k_4376_);
return v___x_4377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___boxed(lean_object* v_motive_4378_, lean_object* v_ctorIdx_4379_, lean_object* v_t_4380_, lean_object* v_h_4381_, lean_object* v_k_4382_){
_start:
{
lean_object* v_res_4383_; 
v_res_4383_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim(v_motive_4378_, v_ctorIdx_4379_, v_t_4380_, v_h_4381_, v_k_4382_);
lean_dec(v_t_4380_);
lean_dec(v_ctorIdx_4379_);
return v_res_4383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg(lean_object* v_t_4384_, lean_object* v_local_4385_){
_start:
{
lean_object* v___x_4386_; 
v___x_4386_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4384_, v_local_4385_);
return v___x_4386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg___boxed(lean_object* v_t_4387_, lean_object* v_local_4388_){
_start:
{
lean_object* v_res_4389_; 
v_res_4389_ = l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg(v_t_4387_, v_local_4388_);
lean_dec(v_t_4387_);
return v_res_4389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim(lean_object* v_motive_4390_, lean_object* v_t_4391_, lean_object* v_h_4392_, lean_object* v_local_4393_){
_start:
{
lean_object* v___x_4394_; 
v___x_4394_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4391_, v_local_4393_);
return v___x_4394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___boxed(lean_object* v_motive_4395_, lean_object* v_t_4396_, lean_object* v_h_4397_, lean_object* v_local_4398_){
_start:
{
lean_object* v_res_4399_; 
v_res_4399_ = l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim(v_motive_4395_, v_t_4396_, v_h_4397_, v_local_4398_);
lean_dec(v_t_4396_);
return v_res_4399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg(lean_object* v_t_4400_, lean_object* v_global_4401_){
_start:
{
lean_object* v___x_4402_; 
v___x_4402_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4400_, v_global_4401_);
return v___x_4402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg___boxed(lean_object* v_t_4403_, lean_object* v_global_4404_){
_start:
{
lean_object* v_res_4405_; 
v_res_4405_ = l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg(v_t_4403_, v_global_4404_);
lean_dec(v_t_4403_);
return v_res_4405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim(lean_object* v_motive_4406_, lean_object* v_t_4407_, lean_object* v_h_4408_, lean_object* v_global_4409_){
_start:
{
lean_object* v___x_4410_; 
v___x_4410_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4407_, v_global_4409_);
return v___x_4410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___boxed(lean_object* v_motive_4411_, lean_object* v_t_4412_, lean_object* v_h_4413_, lean_object* v_global_4414_){
_start:
{
lean_object* v_res_4415_; 
v_res_4415_ = l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim(v_motive_4411_, v_t_4412_, v_h_4413_, v_global_4414_);
lean_dec(v_t_4412_);
return v_res_4415_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(lean_object* v_as_4416_, size_t v_i_4417_, size_t v_stop_4418_, lean_object* v_b_4419_){
_start:
{
lean_object* v___y_4421_; uint8_t v___x_4425_; 
v___x_4425_ = lean_usize_dec_eq(v_i_4417_, v_stop_4418_);
if (v___x_4425_ == 0)
{
lean_object* v___x_4426_; uint8_t v___x_4427_; 
v___x_4426_ = lean_array_uget_borrowed(v_as_4416_, v_i_4417_);
v___x_4427_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_4426_);
if (v___x_4427_ == 0)
{
lean_object* v___x_4428_; 
lean_inc(v___x_4426_);
v___x_4428_ = lean_array_push(v_b_4419_, v___x_4426_);
v___y_4421_ = v___x_4428_;
goto v___jp_4420_;
}
else
{
v___y_4421_ = v_b_4419_;
goto v___jp_4420_;
}
}
else
{
return v_b_4419_;
}
v___jp_4420_:
{
size_t v___x_4422_; size_t v___x_4423_; lean_object* v___x_4424_; 
v___x_4422_ = ((size_t)1ULL);
v___x_4423_ = lean_usize_add(v_i_4417_, v___x_4422_);
v___x_4424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_as_4416_, v___x_4423_, v_stop_4418_, v___y_4421_);
return v___x_4424_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0___boxed(lean_object* v_as_4429_, lean_object* v_i_4430_, lean_object* v_stop_4431_, lean_object* v_b_4432_){
_start:
{
size_t v_i_boxed_4433_; size_t v_stop_boxed_4434_; lean_object* v_res_4435_; 
v_i_boxed_4433_ = lean_unbox_usize(v_i_4430_);
lean_dec(v_i_4430_);
v_stop_boxed_4434_ = lean_unbox_usize(v_stop_4431_);
lean_dec(v_stop_4431_);
v_res_4435_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(v_as_4429_, v_i_boxed_4433_, v_stop_boxed_4434_, v_b_4432_);
lean_dec_ref(v_as_4429_);
return v_res_4435_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(size_t v_sz_4436_, size_t v_i_4437_, lean_object* v_bs_4438_){
_start:
{
uint8_t v___x_4439_; 
v___x_4439_ = lean_usize_dec_lt(v_i_4437_, v_sz_4436_);
if (v___x_4439_ == 0)
{
return v_bs_4438_;
}
else
{
lean_object* v_v_4440_; lean_object* v___x_4441_; lean_object* v_bs_x27_4442_; lean_object* v___x_4443_; size_t v___x_4444_; size_t v___x_4445_; lean_object* v___x_4446_; 
v_v_4440_ = lean_array_uget(v_bs_4438_, v_i_4437_);
v___x_4441_ = lean_unsigned_to_nat(0u);
v_bs_x27_4442_ = lean_array_uset(v_bs_4438_, v_i_4437_, v___x_4441_);
v___x_4443_ = l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries(v_v_4440_);
v___x_4444_ = ((size_t)1ULL);
v___x_4445_ = lean_usize_add(v_i_4437_, v___x_4444_);
v___x_4446_ = lean_array_uset(v_bs_x27_4442_, v_i_4437_, v___x_4443_);
v_i_4437_ = v___x_4445_;
v_bs_4438_ = v___x_4446_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3___boxed(lean_object* v_sz_4448_, lean_object* v_i_4449_, lean_object* v_bs_4450_){
_start:
{
size_t v_sz_boxed_4451_; size_t v_i_boxed_4452_; lean_object* v_res_4453_; 
v_sz_boxed_4451_ = lean_unbox_usize(v_sz_4448_);
lean_dec(v_sz_4448_);
v_i_boxed_4452_ = lean_unbox_usize(v_i_4449_);
lean_dec(v_i_4449_);
v_res_4453_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(v_sz_boxed_4451_, v_i_boxed_4452_, v_bs_4450_);
return v_res_4453_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(lean_object* v_as_4454_, size_t v_i_4455_, size_t v_stop_4456_, lean_object* v_b_4457_){
_start:
{
lean_object* v___y_4459_; uint8_t v___x_4463_; 
v___x_4463_ = lean_usize_dec_eq(v_i_4455_, v_stop_4456_);
if (v___x_4463_ == 0)
{
lean_object* v___x_4464_; lean_object* v___y_4466_; lean_object* v___x_4470_; lean_object* v___x_4471_; lean_object* v___x_4472_; uint8_t v___x_4473_; 
v___x_4464_ = lean_unsigned_to_nat(0u);
v___x_4470_ = lean_array_uget_borrowed(v_as_4454_, v_i_4455_);
v___x_4471_ = lean_array_get_size(v___x_4470_);
v___x_4472_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_4473_ = lean_nat_dec_lt(v___x_4464_, v___x_4471_);
if (v___x_4473_ == 0)
{
v___y_4466_ = v___x_4472_;
goto v___jp_4465_;
}
else
{
size_t v___x_4474_; size_t v___x_4475_; lean_object* v___x_4476_; 
v___x_4474_ = ((size_t)0ULL);
v___x_4475_ = lean_usize_of_nat(v___x_4471_);
v___x_4476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(v___x_4470_, v___x_4474_, v___x_4475_, v___x_4472_);
v___y_4466_ = v___x_4476_;
goto v___jp_4465_;
}
v___jp_4465_:
{
lean_object* v___x_4467_; uint8_t v___x_4468_; 
v___x_4467_ = lean_array_get_size(v___y_4466_);
v___x_4468_ = lean_nat_dec_eq(v___x_4467_, v___x_4464_);
if (v___x_4468_ == 0)
{
lean_object* v___x_4469_; 
v___x_4469_ = lean_array_push(v_b_4457_, v___y_4466_);
v___y_4459_ = v___x_4469_;
goto v___jp_4458_;
}
else
{
lean_dec_ref(v___y_4466_);
v___y_4459_ = v_b_4457_;
goto v___jp_4458_;
}
}
}
else
{
return v_b_4457_;
}
v___jp_4458_:
{
size_t v___x_4460_; size_t v___x_4461_; 
v___x_4460_ = ((size_t)1ULL);
v___x_4461_ = lean_usize_add(v_i_4455_, v___x_4460_);
v_i_4455_ = v___x_4461_;
v_b_4457_ = v___y_4459_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1___boxed(lean_object* v_as_4477_, lean_object* v_i_4478_, lean_object* v_stop_4479_, lean_object* v_b_4480_){
_start:
{
size_t v_i_boxed_4481_; size_t v_stop_boxed_4482_; lean_object* v_res_4483_; 
v_i_boxed_4481_ = lean_unbox_usize(v_i_4478_);
lean_dec(v_i_4478_);
v_stop_boxed_4482_ = lean_unbox_usize(v_stop_4479_);
lean_dec(v_stop_4479_);
v_res_4483_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(v_as_4477_, v_i_boxed_4481_, v_stop_boxed_4482_, v_b_4480_);
lean_dec_ref(v_as_4477_);
return v_res_4483_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(lean_object* v_as_4486_, lean_object* v_start_4487_, lean_object* v_stop_4488_){
_start:
{
lean_object* v___x_4489_; uint8_t v___x_4490_; 
v___x_4489_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___closed__0));
v___x_4490_ = lean_nat_dec_lt(v_start_4487_, v_stop_4488_);
if (v___x_4490_ == 0)
{
return v___x_4489_;
}
else
{
lean_object* v___x_4491_; uint8_t v___x_4492_; 
v___x_4491_ = lean_array_get_size(v_as_4486_);
v___x_4492_ = lean_nat_dec_le(v_stop_4488_, v___x_4491_);
if (v___x_4492_ == 0)
{
uint8_t v___x_4493_; 
v___x_4493_ = lean_nat_dec_lt(v_start_4487_, v___x_4491_);
if (v___x_4493_ == 0)
{
return v___x_4489_;
}
else
{
size_t v___x_4494_; size_t v___x_4495_; lean_object* v___x_4496_; 
v___x_4494_ = lean_usize_of_nat(v_start_4487_);
v___x_4495_ = lean_usize_of_nat(v___x_4491_);
v___x_4496_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(v_as_4486_, v___x_4494_, v___x_4495_, v___x_4489_);
return v___x_4496_;
}
}
else
{
size_t v___x_4497_; size_t v___x_4498_; lean_object* v___x_4499_; 
v___x_4497_ = lean_usize_of_nat(v_start_4487_);
v___x_4498_ = lean_usize_of_nat(v_stop_4488_);
v___x_4499_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(v_as_4486_, v___x_4497_, v___x_4498_, v___x_4489_);
return v___x_4499_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___boxed(lean_object* v_as_4500_, lean_object* v_start_4501_, lean_object* v_stop_4502_){
_start:
{
lean_object* v_res_4503_; 
v_res_4503_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(v_as_4500_, v_start_4501_, v_stop_4502_);
lean_dec(v_stop_4502_);
lean_dec(v_start_4501_);
lean_dec_ref(v_as_4500_);
return v_res_4503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(lean_object* v_as_4504_, size_t v_i_4505_, size_t v_stop_4506_, lean_object* v_b_4507_){
_start:
{
lean_object* v___y_4509_; uint8_t v___x_4513_; 
v___x_4513_ = lean_usize_dec_eq(v_i_4505_, v_stop_4506_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v_group_4517_; lean_object* v___x_4518_; uint8_t v___x_4519_; 
v___x_4514_ = lean_unsigned_to_nat(0u);
v___x_4515_ = lean_array_uget_borrowed(v_as_4504_, v_i_4505_);
v___x_4516_ = lean_array_get_size(v___x_4515_);
v_group_4517_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(v___x_4515_, v___x_4514_, v___x_4516_);
v___x_4518_ = lean_array_get_size(v_group_4517_);
v___x_4519_ = lean_nat_dec_eq(v___x_4518_, v___x_4514_);
if (v___x_4519_ == 0)
{
lean_object* v___x_4520_; 
v___x_4520_ = lean_array_push(v_b_4507_, v_group_4517_);
v___y_4509_ = v___x_4520_;
goto v___jp_4508_;
}
else
{
lean_dec_ref(v_group_4517_);
v___y_4509_ = v_b_4507_;
goto v___jp_4508_;
}
}
else
{
return v_b_4507_;
}
v___jp_4508_:
{
size_t v___x_4510_; size_t v___x_4511_; 
v___x_4510_ = ((size_t)1ULL);
v___x_4511_ = lean_usize_add(v_i_4505_, v___x_4510_);
v_i_4505_ = v___x_4511_;
v_b_4507_ = v___y_4509_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3___boxed(lean_object* v_as_4521_, lean_object* v_i_4522_, lean_object* v_stop_4523_, lean_object* v_b_4524_){
_start:
{
size_t v_i_boxed_4525_; size_t v_stop_boxed_4526_; lean_object* v_res_4527_; 
v_i_boxed_4525_ = lean_unbox_usize(v_i_4522_);
lean_dec(v_i_4522_);
v_stop_boxed_4526_ = lean_unbox_usize(v_stop_4523_);
lean_dec(v_stop_4523_);
v_res_4527_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(v_as_4521_, v_i_boxed_4525_, v_stop_boxed_4526_, v_b_4524_);
lean_dec_ref(v_as_4521_);
return v_res_4527_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(lean_object* v_as_4530_, lean_object* v_start_4531_, lean_object* v_stop_4532_){
_start:
{
lean_object* v___x_4533_; uint8_t v___x_4534_; 
v___x_4533_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___closed__0));
v___x_4534_ = lean_nat_dec_lt(v_start_4531_, v_stop_4532_);
if (v___x_4534_ == 0)
{
return v___x_4533_;
}
else
{
lean_object* v___x_4535_; uint8_t v___x_4536_; 
v___x_4535_ = lean_array_get_size(v_as_4530_);
v___x_4536_ = lean_nat_dec_le(v_stop_4532_, v___x_4535_);
if (v___x_4536_ == 0)
{
uint8_t v___x_4537_; 
v___x_4537_ = lean_nat_dec_lt(v_start_4531_, v___x_4535_);
if (v___x_4537_ == 0)
{
return v___x_4533_;
}
else
{
size_t v___x_4538_; size_t v___x_4539_; lean_object* v___x_4540_; 
v___x_4538_ = lean_usize_of_nat(v_start_4531_);
v___x_4539_ = lean_usize_of_nat(v___x_4535_);
v___x_4540_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(v_as_4530_, v___x_4538_, v___x_4539_, v___x_4533_);
return v___x_4540_;
}
}
else
{
size_t v___x_4541_; size_t v___x_4542_; lean_object* v___x_4543_; 
v___x_4541_ = lean_usize_of_nat(v_start_4531_);
v___x_4542_ = lean_usize_of_nat(v_stop_4532_);
v___x_4543_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(v_as_4530_, v___x_4541_, v___x_4542_, v___x_4533_);
return v___x_4543_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___boxed(lean_object* v_as_4544_, lean_object* v_start_4545_, lean_object* v_stop_4546_){
_start:
{
lean_object* v_res_4547_; 
v_res_4547_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(v_as_4544_, v_start_4545_, v_stop_4546_);
lean_dec(v_stop_4546_);
lean_dec(v_start_4545_);
lean_dec_ref(v_as_4544_);
return v_res_4547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(lean_object* v_lvals_4548_, lean_object* v_binderGroups_4549_, lean_object* v_typeAscriptionTk_4550_, lean_object* v_type_4551_, lean_object* v_kind_4552_, lean_object* v_lvalsLayout_4553_){
_start:
{
uint8_t v___y_4555_; lean_object* v___y_4556_; lean_object* v___y_4557_; lean_object* v___y_4558_; uint8_t v___y_4572_; lean_object* v___y_4573_; lean_object* v___y_4574_; lean_object* v___x_4580_; lean_object* v___y_4582_; lean_object* v___y_4583_; lean_object* v___y_4594_; lean_object* v___x_4604_; lean_object* v___x_4605_; uint8_t v___x_4606_; 
v___x_4580_ = lean_unsigned_to_nat(0u);
v___x_4604_ = lean_array_get_size(v_lvals_4548_);
v___x_4605_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_4606_ = lean_nat_dec_lt(v___x_4580_, v___x_4604_);
if (v___x_4606_ == 0)
{
v___y_4594_ = v___x_4605_;
goto v___jp_4593_;
}
else
{
size_t v___x_4607_; size_t v___x_4608_; lean_object* v___x_4609_; 
v___x_4607_ = ((size_t)0ULL);
v___x_4608_ = lean_usize_of_nat(v___x_4604_);
v___x_4609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(v_lvals_4548_, v___x_4607_, v___x_4608_, v___x_4605_);
v___y_4594_ = v___x_4609_;
goto v___jp_4593_;
}
v___jp_4554_:
{
size_t v_sz_4559_; size_t v___x_4560_; lean_object* v___x_4561_; lean_object* v_binderGroups_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; 
v_sz_4559_ = lean_array_size(v___y_4556_);
v___x_4560_ = ((size_t)0ULL);
v___x_4561_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(v_sz_4559_, v___x_4560_, v___y_4556_);
v_binderGroups_4562_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4561_, v___y_4555_);
lean_dec_ref(v___x_4561_);
v___x_4563_ = lean_apply_1(v_lvalsLayout_4553_, v___y_4557_);
v___x_4564_ = lean_unsigned_to_nat(2u);
v___x_4565_ = lean_mk_empty_array_with_capacity(v___x_4564_);
v___x_4566_ = lean_array_push(v___x_4565_, v___x_4563_);
v___x_4567_ = lean_array_push(v___x_4566_, v_binderGroups_4562_);
v___x_4568_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4567_, v___y_4555_);
lean_dec_ref(v___x_4567_);
v___x_4569_ = l_Lean_Fmt_Layouts_typeAscription(v___x_4568_, v_typeAscriptionTk_4550_, v_type_4551_, v___y_4558_);
lean_dec_ref(v___y_4558_);
v___x_4570_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4569_);
return v___x_4570_;
}
v___jp_4571_:
{
if (!lean_is_scalar(v_kind_4552_))
{
uint8_t v_respectPseudoAlignment_4575_; uint8_t v___x_4576_; lean_object* v___x_4577_; 
v_respectPseudoAlignment_4575_ = lean_ctor_get_uint8(v_kind_4552_, 0);
v___x_4576_ = 0;
v___x_4577_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4577_, 0, v___x_4576_);
lean_ctor_set_uint8(v___x_4577_, 1, v___x_4576_);
lean_ctor_set_uint8(v___x_4577_, 2, v___y_4572_);
lean_ctor_set_uint8(v___x_4577_, 3, v_respectPseudoAlignment_4575_);
v___y_4555_ = v___y_4572_;
v___y_4556_ = v___y_4573_;
v___y_4557_ = v___y_4574_;
v___y_4558_ = v___x_4577_;
goto v___jp_4554_;
}
else
{
uint8_t v___x_4578_; lean_object* v___x_4579_; 
v___x_4578_ = 0;
v___x_4579_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_4579_, 0, v___x_4578_);
lean_ctor_set_uint8(v___x_4579_, 1, v___x_4578_);
lean_ctor_set_uint8(v___x_4579_, 2, v___y_4572_);
lean_ctor_set_uint8(v___x_4579_, 3, v___x_4578_);
lean_ctor_set_uint8(v___x_4579_, 4, v___x_4578_);
v___y_4555_ = v___y_4572_;
v___y_4556_ = v___y_4573_;
v___y_4557_ = v___y_4574_;
v___y_4558_ = v___x_4579_;
goto v___jp_4554_;
}
}
v___jp_4581_:
{
uint8_t v___x_4584_; lean_object* v___x_4585_; uint8_t v___x_4586_; 
v___x_4584_ = 1;
v___x_4585_ = lean_array_get_size(v___y_4582_);
v___x_4586_ = lean_nat_dec_lt(v___x_4580_, v___x_4585_);
if (v___x_4586_ == 0)
{
v___y_4572_ = v___x_4584_;
v___y_4573_ = v___y_4583_;
v___y_4574_ = v___y_4582_;
goto v___jp_4571_;
}
else
{
lean_object* v_xs_4587_; lean_object* v_v_4588_; lean_object* v___x_4589_; lean_object* v_xs_x27_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; 
v_xs_4587_ = lean_ensure_exclusive_array(v___y_4582_);
v_v_4588_ = lean_array_fget_borrowed(v_xs_4587_, v___x_4580_);
v___x_4589_ = lean_box(0);
v_xs_x27_4590_ = lean_array_fset_exclusive_no_dec(v_xs_4587_, v___x_4580_, v___x_4589_);
v___x_4591_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4588_);
v___x_4592_ = lean_array_fset(v_xs_x27_4590_, v___x_4580_, v___x_4591_);
v___y_4572_ = v___x_4584_;
v___y_4573_ = v___y_4583_;
v___y_4574_ = v___x_4592_;
goto v___jp_4571_;
}
}
v___jp_4593_:
{
lean_object* v___x_4595_; lean_object* v_binderGroups_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; uint8_t v___x_4599_; 
v___x_4595_ = lean_array_get_size(v_binderGroups_4549_);
v_binderGroups_4596_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(v_binderGroups_4549_, v___x_4580_, v___x_4595_);
v___x_4597_ = lean_array_get_size(v___y_4594_);
v___x_4598_ = lean_unsigned_to_nat(1u);
v___x_4599_ = lean_nat_dec_le(v___x_4597_, v___x_4598_);
if (v___x_4599_ == 0)
{
v___y_4582_ = v___y_4594_;
v___y_4583_ = v_binderGroups_4596_;
goto v___jp_4581_;
}
else
{
uint8_t v___x_4600_; 
v___x_4600_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_type_4551_);
if (v___x_4600_ == 0)
{
v___y_4582_ = v___y_4594_;
v___y_4583_ = v_binderGroups_4596_;
goto v___jp_4581_;
}
else
{
uint8_t v___x_4601_; 
v___x_4601_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_typeAscriptionTk_4550_);
if (v___x_4601_ == 0)
{
v___y_4582_ = v___y_4594_;
v___y_4583_ = v_binderGroups_4596_;
goto v___jp_4581_;
}
else
{
lean_object* v___x_4602_; uint8_t v___x_4603_; 
v___x_4602_ = lean_array_get_size(v_binderGroups_4596_);
v___x_4603_ = lean_nat_dec_eq(v___x_4602_, v___x_4580_);
if (v___x_4603_ == 0)
{
v___y_4582_ = v___y_4594_;
v___y_4583_ = v_binderGroups_4596_;
goto v___jp_4581_;
}
else
{
v___y_4572_ = v___x_4601_;
v___y_4573_ = v_binderGroups_4596_;
v___y_4574_ = v___y_4594_;
goto v___jp_4571_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature___boxed(lean_object* v_lvals_4610_, lean_object* v_binderGroups_4611_, lean_object* v_typeAscriptionTk_4612_, lean_object* v_type_4613_, lean_object* v_kind_4614_, lean_object* v_lvalsLayout_4615_){
_start:
{
lean_object* v_res_4616_; 
v_res_4616_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lvals_4610_, v_binderGroups_4611_, v_typeAscriptionTk_4612_, v_type_4613_, v_kind_4614_, v_lvalsLayout_4615_);
lean_dec(v_kind_4614_);
lean_dec_ref(v_binderGroups_4611_);
lean_dec_ref(v_lvals_4610_);
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___lam__0(uint8_t v___x_4617_, lean_object* v_terms_4618_){
_start:
{
lean_object* v___x_4619_; 
v___x_4619_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_terms_4618_, v___x_4617_);
return v___x_4619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___lam__0___boxed(lean_object* v___x_4620_, lean_object* v_terms_4621_){
_start:
{
uint8_t v___x_9__boxed_4622_; lean_object* v_res_4623_; 
v___x_9__boxed_4622_ = lean_unbox(v___x_4620_);
v_res_4623_ = l_Lean_Fmt_Layouts_localSignature___lam__0(v___x_9__boxed_4622_, v_terms_4621_);
lean_dec_ref(v_terms_4621_);
return v_res_4623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature(lean_object* v_lvals_4629_, lean_object* v_binderGroups_4630_, lean_object* v_typeAscriptionTk_4631_, lean_object* v_type_4632_){
_start:
{
lean_object* v___f_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___f_4633_ = ((lean_object*)(l_Lean_Fmt_Layouts_localSignature___closed__0));
v___x_4634_ = ((lean_object*)(l_Lean_Fmt_Layouts_localSignature___closed__1));
v___x_4635_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lvals_4629_, v_binderGroups_4630_, v_typeAscriptionTk_4631_, v_type_4632_, v___x_4634_, v___f_4633_);
return v___x_4635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___boxed(lean_object* v_lvals_4636_, lean_object* v_binderGroups_4637_, lean_object* v_typeAscriptionTk_4638_, lean_object* v_type_4639_){
_start:
{
lean_object* v_res_4640_; 
v_res_4640_ = l_Lean_Fmt_Layouts_localSignature(v_lvals_4636_, v_binderGroups_4637_, v_typeAscriptionTk_4638_, v_type_4639_);
lean_dec_ref(v_binderGroups_4637_);
lean_dec_ref(v_lvals_4636_);
return v_res_4640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___lam__0(lean_object* v_terms_4641_){
_start:
{
uint8_t v___x_4642_; lean_object* v___x_4643_; 
v___x_4642_ = 1;
v___x_4643_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_terms_4641_, v___x_4642_);
return v___x_4643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___lam__0___boxed(lean_object* v_terms_4644_){
_start:
{
lean_object* v_res_4645_; 
v_res_4645_ = l_Lean_Fmt_Layouts_globalSignature___lam__0(v_terms_4644_);
lean_dec_ref(v_terms_4644_);
return v_res_4645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature(lean_object* v_lvals_4647_, lean_object* v_binderGroups_4648_, lean_object* v_typeAscriptionTk_4649_, lean_object* v_type_4650_){
_start:
{
lean_object* v___f_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; 
v___f_4651_ = ((lean_object*)(l_Lean_Fmt_Layouts_globalSignature___closed__0));
v___x_4652_ = lean_box(1);
v___x_4653_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lvals_4647_, v_binderGroups_4648_, v_typeAscriptionTk_4649_, v_type_4650_, v___x_4652_, v___f_4651_);
return v___x_4653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___boxed(lean_object* v_lvals_4654_, lean_object* v_binderGroups_4655_, lean_object* v_typeAscriptionTk_4656_, lean_object* v_type_4657_){
_start:
{
lean_object* v_res_4658_; 
v_res_4658_ = l_Lean_Fmt_Layouts_globalSignature(v_lvals_4654_, v_binderGroups_4655_, v_typeAscriptionTk_4656_, v_type_4657_);
lean_dec_ref(v_binderGroups_4655_);
lean_dec_ref(v_lvals_4654_);
return v_res_4658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object* v_signature_4659_, lean_object* v_separationTk_4660_, lean_object* v_body_4661_, uint8_t v_sticky_4662_){
_start:
{
lean_object* v___y_4664_; lean_object* v___y_4665_; lean_object* v___y_4666_; uint8_t v___y_4667_; uint8_t v___y_4668_; uint8_t v___y_4672_; lean_object* v___y_4673_; uint8_t v___x_4712_; 
v___x_4712_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_separationTk_4660_);
if (v___x_4712_ == 0)
{
goto v___jp_4696_;
}
else
{
uint8_t v___x_4713_; 
v___x_4713_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_body_4661_);
if (v___x_4713_ == 0)
{
goto v___jp_4696_;
}
else
{
lean_inc_ref(v_signature_4659_);
v___y_4672_ = v___x_4712_;
v___y_4673_ = v_signature_4659_;
goto v___jp_4671_;
}
}
v___jp_4663_:
{
lean_object* v___x_4669_; lean_object* v___x_4670_; 
lean_inc_ref(v___y_4666_);
v___x_4669_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___y_4665_, v___y_4666_, v_body_4661_, v___y_4668_);
v___x_4670_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_4664_, v___x_4669_, v___y_4667_);
return v___x_4670_;
}
v___jp_4671_:
{
lean_object* v_doc_4674_; 
v_doc_4674_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___y_4673_);
if (v_sticky_4662_ == 0)
{
lean_dec_ref(v_body_4661_);
lean_dec_ref(v_separationTk_4660_);
lean_dec_ref(v_signature_4659_);
return v_doc_4674_;
}
else
{
lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v_lhs_4686_; lean_object* v___x_4687_; 
v___x_4675_ = l_Lean_Fmt_TaggedDoc_flattened(v_signature_4659_);
v___x_4676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4676_, 0, v___x_4675_);
v___x_4677_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1);
v___x_4678_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4676_, v___x_4677_);
v___x_4679_ = lean_box(0);
v___x_4680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4680_, 0, v_separationTk_4660_);
v___x_4681_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4681_, 0, v___x_4679_);
lean_ctor_set(v___x_4681_, 1, v___x_4680_);
lean_ctor_set(v___x_4681_, 2, v___x_4679_);
v___x_4682_ = lean_unsigned_to_nat(2u);
v___x_4683_ = lean_mk_empty_array_with_capacity(v___x_4682_);
v___x_4684_ = lean_array_push(v___x_4683_, v___x_4678_);
v___x_4685_ = lean_array_push(v___x_4684_, v___x_4681_);
v_lhs_4686_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4685_);
lean_dec_ref(v___x_4685_);
lean_inc_ref(v_body_4661_);
v___x_4687_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_body_4661_);
if (lean_obj_tag(v___x_4687_) == 1)
{
lean_object* v_val_4688_; uint8_t v_kind_4689_; lean_object* v___x_4690_; 
v_val_4688_ = lean_ctor_get(v___x_4687_, 0);
lean_inc(v_val_4688_);
lean_dec_ref_known(v___x_4687_, 1);
v_kind_4689_ = lean_ctor_get_uint8(v_val_4688_, sizeof(void*)*1);
lean_dec(v_val_4688_);
v___x_4690_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
if (v_kind_4689_ == 1)
{
uint8_t v___x_4691_; 
v___x_4691_ = 0;
v___y_4664_ = v_doc_4674_;
v___y_4665_ = v_lhs_4686_;
v___y_4666_ = v___x_4690_;
v___y_4667_ = v_kind_4689_;
v___y_4668_ = v___x_4691_;
goto v___jp_4663_;
}
else
{
v___y_4664_ = v_doc_4674_;
v___y_4665_ = v_lhs_4686_;
v___y_4666_ = v___x_4690_;
v___y_4667_ = v_kind_4689_;
v___y_4668_ = v_sticky_4662_;
goto v___jp_4663_;
}
}
else
{
lean_object* v___x_4692_; lean_object* v___x_4693_; uint8_t v___x_4694_; lean_object* v___x_4695_; 
lean_dec(v___x_4687_);
v___x_4692_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_4693_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_4686_, v___x_4692_, v_body_4661_, v___y_4672_);
v___x_4694_ = 0;
v___x_4695_ = l_Lean_Fmt_TaggedDoc_sticky(v_doc_4674_, v___x_4693_, v___x_4694_);
return v___x_4695_;
}
}
}
v___jp_4696_:
{
uint8_t v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v_lhs_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; 
v___x_4697_ = 1;
lean_inc_ref(v_signature_4659_);
v___x_4698_ = l_Lean_Fmt_TaggedDoc_hardNested(v_signature_4659_);
v___x_4699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4699_, 0, v___x_4698_);
v___x_4700_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1);
v___x_4701_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4699_, v___x_4700_);
v___x_4702_ = lean_box(0);
lean_inc_ref(v_separationTk_4660_);
v___x_4703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4703_, 0, v_separationTk_4660_);
v___x_4704_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4704_, 0, v___x_4702_);
lean_ctor_set(v___x_4704_, 1, v___x_4703_);
lean_ctor_set(v___x_4704_, 2, v___x_4702_);
v___x_4705_ = lean_unsigned_to_nat(2u);
v___x_4706_ = lean_mk_empty_array_with_capacity(v___x_4705_);
v___x_4707_ = lean_array_push(v___x_4706_, v___x_4701_);
v___x_4708_ = lean_array_push(v___x_4707_, v___x_4704_);
v_lhs_4709_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4708_);
lean_dec_ref(v___x_4708_);
v___x_4710_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
lean_inc_ref(v_body_4661_);
v___x_4711_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_4709_, v___x_4710_, v_body_4661_, v___x_4697_);
v___y_4672_ = v___x_4697_;
v___y_4673_ = v___x_4711_;
goto v___jp_4671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration___boxed(lean_object* v_signature_4714_, lean_object* v_separationTk_4715_, lean_object* v_body_4716_, lean_object* v_sticky_4717_){
_start:
{
uint8_t v_sticky_boxed_4718_; lean_object* v_res_4719_; 
v_sticky_boxed_4718_ = lean_unbox(v_sticky_4717_);
v_res_4719_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_signature_4714_, v_separationTk_4715_, v_body_4716_, v_sticky_boxed_4718_);
return v_res_4719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_matchDeclaration(lean_object* v_signature_4720_, lean_object* v_matchAlts_4721_){
_start:
{
uint8_t v___x_4722_; 
v___x_4722_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_matchAlts_4721_);
if (v___x_4722_ == 0)
{
lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; 
v___x_4723_ = l_Lean_Fmt_TaggedDoc_hardNested(v_signature_4720_);
v___x_4724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4724_, 0, v___x_4723_);
v___x_4725_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0);
v___x_4726_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4724_, v___x_4725_);
v___x_4727_ = lean_box(0);
v___x_4728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4728_, 0, v_matchAlts_4721_);
v___x_4729_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4729_, 0, v___x_4727_);
lean_ctor_set(v___x_4729_, 1, v___x_4728_);
lean_ctor_set(v___x_4729_, 2, v___x_4727_);
v___x_4730_ = lean_unsigned_to_nat(2u);
v___x_4731_ = lean_mk_empty_array_with_capacity(v___x_4730_);
v___x_4732_ = lean_array_push(v___x_4731_, v___x_4726_);
v___x_4733_ = lean_array_push(v___x_4732_, v___x_4729_);
v___x_4734_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4733_);
lean_dec_ref(v___x_4733_);
return v___x_4734_;
}
else
{
lean_dec_ref(v_matchAlts_4721_);
return v_signature_4720_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object* v_signature_4738_, lean_object* v_whereTk_4739_, lean_object* v_body_4740_){
_start:
{
lean_object* v___x_4741_; lean_object* v___x_4742_; 
v___x_4741_ = ((lean_object*)(l_Lean_Fmt_Layouts_whereDeclaration___closed__0));
v___x_4742_ = l_Lean_Fmt_Layouts_keywordSeparated(v_signature_4738_, v_whereTk_4739_, v_body_4740_, v___x_4741_);
return v___x_4742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_binder(lean_object* v_lbs_4744_, lean_object* v_lhses_4745_, lean_object* v_subBinderGroups_4746_, lean_object* v_typeAscriptionTk_x3f_4747_, lean_object* v_type_x3f_4748_, lean_object* v_colonEqTk_x3f_4749_, lean_object* v_default_x3f_4750_, lean_object* v_rbs_4751_, lean_object* v_kind_4752_){
_start:
{
lean_object* v_lbs_4753_; lean_object* v___x_4754_; lean_object* v_binderSignature_4755_; uint8_t v___x_4756_; lean_object* v_simpleBinder_4757_; lean_object* v_rbs_4758_; lean_object* v___x_4759_; 
v_lbs_4753_ = l_Lean_Fmt_Layouts_atomic(v_lbs_4744_);
v___x_4754_ = ((lean_object*)(l_Lean_Fmt_Layouts_binder___closed__0));
v_binderSignature_4755_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lhses_4745_, v_subBinderGroups_4746_, v_typeAscriptionTk_x3f_4747_, v_type_x3f_4748_, v_kind_4752_, v___x_4754_);
v___x_4756_ = 0;
v_simpleBinder_4757_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_binderSignature_4755_, v_colonEqTk_x3f_4749_, v_default_x3f_4750_, v___x_4756_);
v_rbs_4758_ = l_Lean_Fmt_Layouts_atomic(v_rbs_4751_);
v___x_4759_ = l_Lean_Fmt_Layouts_parens(v_lbs_4753_, v_simpleBinder_4757_, v_rbs_4758_);
return v___x_4759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_binder___boxed(lean_object* v_lbs_4760_, lean_object* v_lhses_4761_, lean_object* v_subBinderGroups_4762_, lean_object* v_typeAscriptionTk_x3f_4763_, lean_object* v_type_x3f_4764_, lean_object* v_colonEqTk_x3f_4765_, lean_object* v_default_x3f_4766_, lean_object* v_rbs_4767_, lean_object* v_kind_4768_){
_start:
{
lean_object* v_res_4769_; 
v_res_4769_ = l_Lean_Fmt_Layouts_binder(v_lbs_4760_, v_lhses_4761_, v_subBinderGroups_4762_, v_typeAscriptionTk_x3f_4763_, v_type_x3f_4764_, v_colonEqTk_x3f_4765_, v_default_x3f_4766_, v_rbs_4767_, v_kind_4768_);
lean_dec(v_kind_4768_);
lean_dec_ref(v_rbs_4767_);
lean_dec_ref(v_subBinderGroups_4762_);
lean_dec_ref(v_lhses_4761_);
lean_dec_ref(v_lbs_4760_);
return v_res_4769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_letDecl(lean_object* v_keywordTk_4773_, lean_object* v_config_4774_, lean_object* v_decl_4775_, uint8_t v_format_4776_){
_start:
{
lean_object* v___f_4777_; lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v_signature_4783_; lean_object* v___y_4785_; 
v___f_4777_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0));
v___x_4778_ = lean_unsigned_to_nat(2u);
v___x_4779_ = lean_mk_empty_array_with_capacity(v___x_4778_);
lean_inc_ref(v___x_4779_);
v___x_4780_ = lean_array_push(v___x_4779_, v_keywordTk_4773_);
v___x_4781_ = lean_array_push(v___x_4780_, v_config_4774_);
v___x_4782_ = ((lean_object*)(l_Lean_Fmt_Layouts_letDecl___closed__0));
v_signature_4783_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4781_, v___x_4782_);
if (v_format_4776_ == 0)
{
lean_object* v___x_4797_; 
v___x_4797_ = l_Lean_Fmt_TaggedDoc_space;
v___y_4785_ = v___x_4797_;
goto v___jp_4784_;
}
else
{
lean_object* v___x_4798_; 
v___x_4798_ = l_Lean_Fmt_TaggedDoc_nl;
v___y_4785_ = v___x_4798_;
goto v___jp_4784_;
}
v___jp_4784_:
{
lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; 
v___x_4786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4786_, 0, v_signature_4783_);
lean_inc_ref(v___y_4785_);
v___x_4787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4787_, 0, v___y_4785_);
lean_ctor_set(v___x_4787_, 1, v___f_4777_);
v___x_4788_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4786_, v___x_4787_);
v___x_4789_ = lean_box(0);
v___x_4790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4790_, 0, v_decl_4775_);
v___x_4791_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4791_, 0, v___x_4789_);
lean_ctor_set(v___x_4791_, 1, v___x_4790_);
lean_ctor_set(v___x_4791_, 2, v___x_4789_);
v___x_4792_ = lean_array_push(v___x_4779_, v___x_4788_);
v___x_4793_ = lean_array_push(v___x_4792_, v___x_4791_);
v___x_4794_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4793_);
lean_dec_ref(v___x_4793_);
v___x_4795_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_4794_);
v___x_4796_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4795_);
return v___x_4796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_letDecl___boxed(lean_object* v_keywordTk_4799_, lean_object* v_config_4800_, lean_object* v_decl_4801_, lean_object* v_format_4802_){
_start:
{
uint8_t v_format_boxed_4803_; lean_object* v_res_4804_; 
v_format_boxed_4803_ = lean_unbox(v_format_4802_);
v_res_4804_ = l_Lean_Fmt_Layouts_letDecl(v_keywordTk_4799_, v_config_4800_, v_decl_4801_, v_format_boxed_4803_);
return v_res_4804_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(size_t v_sz_4805_, size_t v_i_4806_, lean_object* v_bs_4807_){
_start:
{
uint8_t v___x_4808_; 
v___x_4808_ = lean_usize_dec_lt(v_i_4806_, v_sz_4805_);
if (v___x_4808_ == 0)
{
return v_bs_4807_;
}
else
{
lean_object* v_v_4809_; lean_object* v_quantifier_4810_; lean_object* v_binderGroups_4811_; lean_object* v_typeAscriptionTk_x3f_4812_; lean_object* v_type_x3f_4813_; lean_object* v_separationTk_4814_; lean_object* v___x_4815_; lean_object* v_bs_x27_4816_; lean_object* v___x_4817_; lean_object* v_signature_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; uint8_t v___x_4824_; lean_object* v___x_4825_; size_t v___x_4826_; size_t v___x_4827_; lean_object* v___x_4828_; 
v_v_4809_ = lean_array_uget_borrowed(v_bs_4807_, v_i_4806_);
v_quantifier_4810_ = lean_ctor_get(v_v_4809_, 0);
lean_inc_ref(v_quantifier_4810_);
v_binderGroups_4811_ = lean_ctor_get(v_v_4809_, 1);
lean_inc_ref(v_binderGroups_4811_);
v_typeAscriptionTk_x3f_4812_ = lean_ctor_get(v_v_4809_, 2);
lean_inc_ref(v_typeAscriptionTk_x3f_4812_);
v_type_x3f_4813_ = lean_ctor_get(v_v_4809_, 3);
lean_inc_ref(v_type_x3f_4813_);
v_separationTk_4814_ = lean_ctor_get(v_v_4809_, 4);
lean_inc_ref(v_separationTk_4814_);
v___x_4815_ = lean_unsigned_to_nat(0u);
v_bs_x27_4816_ = lean_array_uset(v_bs_4807_, v_i_4806_, v___x_4815_);
v___x_4817_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v_signature_4818_ = l_Lean_Fmt_Layouts_localSignature(v___x_4817_, v_binderGroups_4811_, v_typeAscriptionTk_x3f_4812_, v_type_x3f_4813_);
lean_dec_ref(v_binderGroups_4811_);
v___x_4819_ = lean_unsigned_to_nat(2u);
v___x_4820_ = lean_mk_empty_array_with_capacity(v___x_4819_);
v___x_4821_ = lean_array_push(v___x_4820_, v_signature_4818_);
v___x_4822_ = lean_array_push(v___x_4821_, v_separationTk_4814_);
v___x_4823_ = l_Lean_Fmt_Layouts_atomic(v___x_4822_);
lean_dec_ref(v___x_4822_);
v___x_4824_ = 2;
v___x_4825_ = l_Lean_Fmt_Layouts_prefixOperator(v_quantifier_4810_, v___x_4823_, v___x_4824_);
v___x_4826_ = ((size_t)1ULL);
v___x_4827_ = lean_usize_add(v_i_4806_, v___x_4826_);
v___x_4828_ = lean_array_uset(v_bs_x27_4816_, v_i_4806_, v___x_4825_);
v_i_4806_ = v___x_4827_;
v_bs_4807_ = v___x_4828_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0___boxed(lean_object* v_sz_4830_, lean_object* v_i_4831_, lean_object* v_bs_4832_){
_start:
{
size_t v_sz_boxed_4833_; size_t v_i_boxed_4834_; lean_object* v_res_4835_; 
v_sz_boxed_4833_ = lean_unbox_usize(v_sz_4830_);
lean_dec(v_sz_4830_);
v_i_boxed_4834_ = lean_unbox_usize(v_i_4831_);
lean_dec(v_i_4831_);
v_res_4835_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(v_sz_boxed_4833_, v_i_boxed_4834_, v_bs_4832_);
return v_res_4835_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(size_t v_sz_4836_, size_t v_i_4837_, lean_object* v_bs_4838_){
_start:
{
uint8_t v___x_4839_; 
v___x_4839_ = lean_usize_dec_lt(v_i_4837_, v_sz_4836_);
if (v___x_4839_ == 0)
{
return v_bs_4838_;
}
else
{
lean_object* v_v_4840_; lean_object* v___x_4841_; lean_object* v_bs_x27_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; size_t v___x_4845_; size_t v___x_4846_; lean_object* v___x_4847_; 
v_v_4840_ = lean_array_uget(v_bs_4838_, v_i_4837_);
v___x_4841_ = lean_unsigned_to_nat(0u);
v_bs_x27_4842_ = lean_array_uset(v_bs_4838_, v_i_4837_, v___x_4841_);
v___x_4843_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4840_);
v___x_4844_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4844_, 0, v___x_4843_);
lean_ctor_set_uint8(v___x_4844_, sizeof(void*)*1, v___x_4839_);
v___x_4845_ = ((size_t)1ULL);
v___x_4846_ = lean_usize_add(v_i_4837_, v___x_4845_);
v___x_4847_ = lean_array_uset(v_bs_x27_4842_, v_i_4837_, v___x_4844_);
v_i_4837_ = v___x_4846_;
v_bs_4838_ = v___x_4847_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1___boxed(lean_object* v_sz_4849_, lean_object* v_i_4850_, lean_object* v_bs_4851_){
_start:
{
size_t v_sz_boxed_4852_; size_t v_i_boxed_4853_; lean_object* v_res_4854_; 
v_sz_boxed_4852_ = lean_unbox_usize(v_sz_4849_);
lean_dec(v_sz_4849_);
v_i_boxed_4853_ = lean_unbox_usize(v_i_4850_);
lean_dec(v_i_4850_);
v_res_4854_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(v_sz_boxed_4852_, v_i_boxed_4853_, v_bs_4851_);
return v_res_4854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_quantified(lean_object* v_quantifierHeads_4855_, lean_object* v_body_4856_){
_start:
{
lean_object* v___x_4857_; lean_object* v___x_4858_; uint8_t v___x_4859_; 
v___x_4857_ = lean_array_get_size(v_quantifierHeads_4855_);
v___x_4858_ = lean_unsigned_to_nat(0u);
v___x_4859_ = lean_nat_dec_eq(v___x_4857_, v___x_4858_);
if (v___x_4859_ == 0)
{
size_t v_sz_4860_; size_t v___x_4861_; lean_object* v_quantifierHeads_4862_; size_t v_sz_4863_; lean_object* v_quantifierHeads_4864_; lean_object* v___x_4865_; lean_object* v_components_4866_; lean_object* v___x_4867_; lean_object* v_quantifiers_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; 
v_sz_4860_ = lean_array_size(v_quantifierHeads_4855_);
v___x_4861_ = ((size_t)0ULL);
v_quantifierHeads_4862_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(v_sz_4860_, v___x_4861_, v_quantifierHeads_4855_);
v_sz_4863_ = lean_array_size(v_quantifierHeads_4862_);
v_quantifierHeads_4864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(v_sz_4863_, v___x_4861_, v_quantifierHeads_4862_);
v___x_4865_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4865_, 0, v_body_4856_);
lean_ctor_set_uint8(v___x_4865_, sizeof(void*)*1, v___x_4859_);
v_components_4866_ = lean_array_push(v_quantifierHeads_4864_, v___x_4865_);
v___x_4867_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v_quantifiers_4868_ = l_Lean_Fmt_TaggedDoc_fillSomeUsingSpaceWrapping(v_components_4866_, v___x_4867_);
v___x_4869_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_quantifiers_4868_);
v___x_4870_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___x_4869_, v___x_4859_);
return v___x_4870_;
}
else
{
lean_dec_ref(v_quantifierHeads_4855_);
return v_body_4856_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_subtype(lean_object* v_lbTk_4874_, lean_object* v_lhs_4875_, lean_object* v_sepTk_4876_, lean_object* v_rhs_4877_, lean_object* v_rbTk_4878_, lean_object* v_format_4879_){
_start:
{
lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; uint8_t v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v_body_4888_; lean_object* v___x_4889_; 
v___x_4880_ = lean_unsigned_to_nat(3u);
v___x_4881_ = lean_mk_empty_array_with_capacity(v___x_4880_);
v___x_4882_ = lean_array_push(v___x_4881_, v_lhs_4875_);
v___x_4883_ = lean_array_push(v___x_4882_, v_sepTk_4876_);
v___x_4884_ = lean_array_push(v___x_4883_, v_rhs_4877_);
v___x_4885_ = 0;
v___x_4886_ = ((lean_object*)(l_Lean_Fmt_Layouts_subtype___closed__0));
v___x_4887_ = l_Lean_Fmt_Layouts_infixOperator(v___x_4884_, v___x_4886_);
v_body_4888_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___x_4887_, v___x_4885_);
v___x_4889_ = l_Lean_Fmt_Layouts_bracketed(v_lbTk_4874_, v_body_4888_, v_rbTk_4878_, v_format_4879_);
return v___x_4889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(lean_object* v_tk_4890_, lean_object* v_block_4891_, uint8_t v_allowFlattening_4892_){
_start:
{
lean_object* v___x_4893_; lean_object* v___x_4894_; 
v___x_4893_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_4894_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_tk_4890_, v___x_4893_, v_block_4891_, v_allowFlattening_4892_);
return v___x_4894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken___boxed(lean_object* v_tk_4895_, lean_object* v_block_4896_, lean_object* v_allowFlattening_4897_){
_start:
{
uint8_t v_allowFlattening_boxed_4898_; lean_object* v_res_4899_; 
v_allowFlattening_boxed_4898_ = lean_unbox(v_allowFlattening_4897_);
v_res_4899_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(v_tk_4895_, v_block_4896_, v_allowFlattening_boxed_4898_);
return v_res_4899_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(uint8_t v_allowFlattening_4900_, size_t v_sz_4901_, size_t v_i_4902_, lean_object* v_bs_4903_){
_start:
{
uint8_t v___x_4904_; 
v___x_4904_ = lean_usize_dec_lt(v_i_4902_, v_sz_4901_);
if (v___x_4904_ == 0)
{
return v_bs_4903_;
}
else
{
lean_object* v_v_4905_; lean_object* v_elseTk_4906_; lean_object* v_ifTk_4907_; lean_object* v_cond_4908_; lean_object* v_thenTk_4909_; lean_object* v_thenBlock_4910_; lean_object* v___x_4911_; lean_object* v_bs_x27_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v_tk_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; uint8_t v___x_4920_; lean_object* v___x_4921_; lean_object* v_head_4922_; lean_object* v_then_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v_trailingThen_4933_; size_t v___x_4934_; size_t v___x_4935_; lean_object* v___x_4936_; 
v_v_4905_ = lean_array_uget_borrowed(v_bs_4903_, v_i_4902_);
v_elseTk_4906_ = lean_ctor_get(v_v_4905_, 0);
lean_inc_ref(v_elseTk_4906_);
v_ifTk_4907_ = lean_ctor_get(v_v_4905_, 1);
lean_inc_ref(v_ifTk_4907_);
v_cond_4908_ = lean_ctor_get(v_v_4905_, 2);
lean_inc_ref(v_cond_4908_);
v_thenTk_4909_ = lean_ctor_get(v_v_4905_, 3);
lean_inc_ref(v_thenTk_4909_);
v_thenBlock_4910_ = lean_ctor_get(v_v_4905_, 4);
lean_inc_ref(v_thenBlock_4910_);
v___x_4911_ = lean_unsigned_to_nat(0u);
v_bs_x27_4912_ = lean_array_uset(v_bs_4903_, v_i_4902_, v___x_4911_);
v___x_4913_ = lean_unsigned_to_nat(2u);
v___x_4914_ = lean_mk_empty_array_with_capacity(v___x_4913_);
lean_inc_ref_n(v___x_4914_, 2);
v___x_4915_ = lean_array_push(v___x_4914_, v_elseTk_4906_);
v___x_4916_ = lean_array_push(v___x_4915_, v_ifTk_4907_);
v_tk_4917_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_4916_);
lean_dec_ref(v___x_4916_);
v___x_4918_ = lean_array_push(v___x_4914_, v_tk_4917_);
v___x_4919_ = lean_array_push(v___x_4918_, v_cond_4908_);
v___x_4920_ = 0;
v___x_4921_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4921_, 0, v___x_4904_);
lean_ctor_set_uint8(v___x_4921_, 1, v___x_4920_);
lean_ctor_set_uint8(v___x_4921_, 2, v___x_4920_);
lean_ctor_set_uint8(v___x_4921_, 3, v___x_4920_);
v_head_4922_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4919_, v___x_4921_);
v_then_4923_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(v_thenTk_4909_, v_thenBlock_4910_, v_allowFlattening_4900_);
v___x_4924_ = l_Lean_Fmt_TaggedDoc_hardNested(v_head_4922_);
v___x_4925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4925_, 0, v___x_4924_);
v___x_4926_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1);
v___x_4927_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4925_, v___x_4926_);
v___x_4928_ = lean_box(0);
v___x_4929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4929_, 0, v_then_4923_);
v___x_4930_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4930_, 0, v___x_4928_);
lean_ctor_set(v___x_4930_, 1, v___x_4929_);
lean_ctor_set(v___x_4930_, 2, v___x_4928_);
v___x_4931_ = lean_array_push(v___x_4914_, v___x_4927_);
v___x_4932_ = lean_array_push(v___x_4931_, v___x_4930_);
v_trailingThen_4933_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4932_);
lean_dec_ref(v___x_4932_);
v___x_4934_ = ((size_t)1ULL);
v___x_4935_ = lean_usize_add(v_i_4902_, v___x_4934_);
v___x_4936_ = lean_array_uset(v_bs_x27_4912_, v_i_4902_, v_trailingThen_4933_);
v_i_4902_ = v___x_4935_;
v_bs_4903_ = v___x_4936_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0___boxed(lean_object* v_allowFlattening_4938_, lean_object* v_sz_4939_, lean_object* v_i_4940_, lean_object* v_bs_4941_){
_start:
{
uint8_t v_allowFlattening_boxed_4942_; size_t v_sz_boxed_4943_; size_t v_i_boxed_4944_; lean_object* v_res_4945_; 
v_allowFlattening_boxed_4942_ = lean_unbox(v_allowFlattening_4938_);
v_sz_boxed_4943_ = lean_unbox_usize(v_sz_4939_);
lean_dec(v_sz_4939_);
v_i_boxed_4944_ = lean_unbox_usize(v_i_4940_);
lean_dec(v_i_4940_);
v_res_4945_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(v_allowFlattening_boxed_4942_, v_sz_boxed_4943_, v_i_boxed_4944_, v_bs_4941_);
return v_res_4945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(lean_object* v_elseIfs_4946_, lean_object* v_elseTk_4947_, lean_object* v_elseBlock_4948_, uint8_t v_allowFlattening_4949_){
_start:
{
size_t v_sz_4950_; size_t v___x_4951_; lean_object* v_elseIfs_4952_; lean_object* v_else_4953_; lean_object* v_blocks_4954_; size_t v_sz_4955_; lean_object* v_blocks_4956_; lean_object* v_conditional_4957_; lean_object* v___x_4958_; 
v_sz_4950_ = lean_array_size(v_elseIfs_4946_);
v___x_4951_ = ((size_t)0ULL);
v_elseIfs_4952_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(v_allowFlattening_4949_, v_sz_4950_, v___x_4951_, v_elseIfs_4946_);
v_else_4953_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(v_elseTk_4947_, v_elseBlock_4948_, v_allowFlattening_4949_);
v_blocks_4954_ = lean_array_push(v_elseIfs_4952_, v_else_4953_);
v_sz_4955_ = lean_array_size(v_blocks_4954_);
v_blocks_4956_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4(v_sz_4955_, v___x_4951_, v_blocks_4954_);
v_conditional_4957_ = l_Lean_Fmt_TaggedDoc_combine(v_blocks_4956_);
lean_dec_ref(v_blocks_4956_);
v___x_4958_ = l_Lean_Fmt_TaggedDoc_aligned(v_conditional_4957_);
return v___x_4958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk___boxed(lean_object* v_elseIfs_4959_, lean_object* v_elseTk_4960_, lean_object* v_elseBlock_4961_, lean_object* v_allowFlattening_4962_){
_start:
{
uint8_t v_allowFlattening_boxed_4963_; lean_object* v_res_4964_; 
v_allowFlattening_boxed_4963_ = lean_unbox(v_allowFlattening_4962_);
v_res_4964_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_4959_, v_elseTk_4960_, v_elseBlock_4961_, v_allowFlattening_boxed_4963_);
return v_res_4964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(lean_object* v_as_4965_, size_t v_i_4966_, size_t v_stop_4967_, lean_object* v_b_4968_){
_start:
{
lean_object* v___y_4970_; uint8_t v___x_4974_; 
v___x_4974_ = lean_usize_dec_eq(v_i_4966_, v_stop_4967_);
if (v___x_4974_ == 0)
{
lean_object* v___x_4975_; lean_object* v_elseTk_4976_; lean_object* v_ifTk_4977_; lean_object* v_cond_4978_; lean_object* v_thenTk_4979_; lean_object* v_thenBlock_4980_; uint8_t v___x_4981_; 
v___x_4975_ = lean_array_uget_borrowed(v_as_4965_, v_i_4966_);
v_elseTk_4976_ = lean_ctor_get(v___x_4975_, 0);
v_ifTk_4977_ = lean_ctor_get(v___x_4975_, 1);
v_cond_4978_ = lean_ctor_get(v___x_4975_, 2);
v_thenTk_4979_ = lean_ctor_get(v___x_4975_, 3);
v_thenBlock_4980_ = lean_ctor_get(v___x_4975_, 4);
v___x_4981_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_elseTk_4976_);
if (v___x_4981_ == 0)
{
lean_object* v___x_4982_; 
lean_inc(v___x_4975_);
v___x_4982_ = lean_array_push(v_b_4968_, v___x_4975_);
v___y_4970_ = v___x_4982_;
goto v___jp_4969_;
}
else
{
uint8_t v___x_4983_; 
v___x_4983_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_ifTk_4977_);
if (v___x_4983_ == 0)
{
lean_object* v___x_4984_; 
lean_inc(v___x_4975_);
v___x_4984_ = lean_array_push(v_b_4968_, v___x_4975_);
v___y_4970_ = v___x_4984_;
goto v___jp_4969_;
}
else
{
uint8_t v___x_4985_; 
v___x_4985_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_cond_4978_);
if (v___x_4985_ == 0)
{
lean_object* v___x_4986_; 
lean_inc(v___x_4975_);
v___x_4986_ = lean_array_push(v_b_4968_, v___x_4975_);
v___y_4970_ = v___x_4986_;
goto v___jp_4969_;
}
else
{
uint8_t v___x_4987_; 
v___x_4987_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_thenTk_4979_);
if (v___x_4987_ == 0)
{
lean_object* v___x_4988_; 
lean_inc(v___x_4975_);
v___x_4988_ = lean_array_push(v_b_4968_, v___x_4975_);
v___y_4970_ = v___x_4988_;
goto v___jp_4969_;
}
else
{
uint8_t v___x_4989_; 
v___x_4989_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_thenBlock_4980_);
if (v___x_4989_ == 0)
{
lean_object* v___x_4990_; 
lean_inc(v___x_4975_);
v___x_4990_ = lean_array_push(v_b_4968_, v___x_4975_);
v___y_4970_ = v___x_4990_;
goto v___jp_4969_;
}
else
{
v___y_4970_ = v_b_4968_;
goto v___jp_4969_;
}
}
}
}
}
}
else
{
return v_b_4968_;
}
v___jp_4969_:
{
size_t v___x_4971_; size_t v___x_4972_; 
v___x_4971_ = ((size_t)1ULL);
v___x_4972_ = lean_usize_add(v_i_4966_, v___x_4971_);
v_i_4966_ = v___x_4972_;
v_b_4968_ = v___y_4970_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0___boxed(lean_object* v_as_4991_, lean_object* v_i_4992_, lean_object* v_stop_4993_, lean_object* v_b_4994_){
_start:
{
size_t v_i_boxed_4995_; size_t v_stop_boxed_4996_; lean_object* v_res_4997_; 
v_i_boxed_4995_ = lean_unbox_usize(v_i_4992_);
lean_dec(v_i_4992_);
v_stop_boxed_4996_ = lean_unbox_usize(v_stop_4993_);
lean_dec(v_stop_4993_);
v_res_4997_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(v_as_4991_, v_i_boxed_4995_, v_stop_boxed_4996_, v_b_4994_);
lean_dec_ref(v_as_4991_);
return v_res_4997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_conditional(lean_object* v_ifTk_5000_, lean_object* v_cond_5001_, lean_object* v_thenTk_5002_, lean_object* v_thenBlock_5003_, lean_object* v_elseIfs_5004_, lean_object* v_elseTk_5005_, lean_object* v_elseBlock_5006_, uint8_t v_allowFlattening_5007_){
_start:
{
lean_object* v___y_5009_; uint8_t v___y_5010_; lean_object* v___y_5029_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; uint8_t v___x_5036_; 
v___x_5033_ = lean_unsigned_to_nat(0u);
v___x_5034_ = lean_array_get_size(v_elseIfs_5004_);
v___x_5035_ = ((lean_object*)(l_Lean_Fmt_Layouts_conditional___closed__0));
v___x_5036_ = lean_nat_dec_lt(v___x_5033_, v___x_5034_);
if (v___x_5036_ == 0)
{
v___y_5029_ = v___x_5035_;
goto v___jp_5028_;
}
else
{
size_t v___x_5037_; size_t v___x_5038_; lean_object* v___x_5039_; 
v___x_5037_ = ((size_t)0ULL);
v___x_5038_ = lean_usize_of_nat(v___x_5034_);
v___x_5039_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(v_elseIfs_5004_, v___x_5037_, v___x_5038_, v___x_5035_);
v___y_5029_ = v___x_5039_;
goto v___jp_5028_;
}
v___jp_5008_:
{
lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v_elseIfs_5016_; 
v___x_5011_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5012_, 0, v___x_5011_);
lean_ctor_set(v___x_5012_, 1, v_ifTk_5000_);
lean_ctor_set(v___x_5012_, 2, v_cond_5001_);
lean_ctor_set(v___x_5012_, 3, v_thenTk_5002_);
lean_ctor_set(v___x_5012_, 4, v_thenBlock_5003_);
v___x_5013_ = lean_unsigned_to_nat(1u);
v___x_5014_ = lean_mk_empty_array_with_capacity(v___x_5013_);
v___x_5015_ = lean_array_push(v___x_5014_, v___x_5012_);
v_elseIfs_5016_ = l_Array_append___redArg(v___x_5015_, v___y_5009_);
lean_dec_ref(v___y_5009_);
if (v___y_5010_ == 0)
{
lean_object* v___x_5017_; lean_object* v___x_5018_; 
v___x_5017_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_5016_, v_elseTk_5005_, v_elseBlock_5006_, v___y_5010_);
v___x_5018_ = l_Lean_Fmt_TaggedDoc_unflattenable(v___x_5017_);
return v___x_5018_;
}
else
{
lean_object* v___x_5019_; lean_object* v___x_5020_; uint8_t v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5027_; 
lean_inc_ref(v_elseBlock_5006_);
lean_inc_ref(v_elseTk_5005_);
lean_inc_ref(v_elseIfs_5016_);
v___x_5019_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_5016_, v_elseTk_5005_, v_elseBlock_5006_, v___y_5010_);
v___x_5020_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_5019_);
v___x_5021_ = 0;
v___x_5022_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_5016_, v_elseTk_5005_, v_elseBlock_5006_, v___x_5021_);
v___x_5023_ = lean_unsigned_to_nat(2u);
v___x_5024_ = lean_mk_empty_array_with_capacity(v___x_5023_);
v___x_5025_ = lean_array_push(v___x_5024_, v___x_5020_);
v___x_5026_ = lean_array_push(v___x_5025_, v___x_5022_);
v___x_5027_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_5026_);
return v___x_5027_;
}
}
v___jp_5028_:
{
if (v_allowFlattening_5007_ == 0)
{
v___y_5009_ = v___y_5029_;
v___y_5010_ = v_allowFlattening_5007_;
goto v___jp_5008_;
}
else
{
lean_object* v___x_5030_; lean_object* v___x_5031_; uint8_t v___x_5032_; 
v___x_5030_ = lean_array_get_size(v___y_5029_);
v___x_5031_ = lean_unsigned_to_nat(0u);
v___x_5032_ = lean_nat_dec_eq(v___x_5030_, v___x_5031_);
v___y_5009_ = v___y_5029_;
v___y_5010_ = v___x_5032_;
goto v___jp_5008_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_conditional___boxed(lean_object* v_ifTk_5040_, lean_object* v_cond_5041_, lean_object* v_thenTk_5042_, lean_object* v_thenBlock_5043_, lean_object* v_elseIfs_5044_, lean_object* v_elseTk_5045_, lean_object* v_elseBlock_5046_, lean_object* v_allowFlattening_5047_){
_start:
{
uint8_t v_allowFlattening_boxed_5048_; lean_object* v_res_5049_; 
v_allowFlattening_boxed_5048_ = lean_unbox(v_allowFlattening_5047_);
v_res_5049_ = l_Lean_Fmt_Layouts_conditional(v_ifTk_5040_, v_cond_5041_, v_thenTk_5042_, v_thenBlock_5043_, v_elseIfs_5044_, v_elseTk_5045_, v_elseBlock_5046_, v_allowFlattening_boxed_5048_);
lean_dec_ref(v_elseIfs_5044_);
return v_res_5049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_strLit(lean_object* v_prefix_5050_, lean_object* v_str_5051_){
_start:
{
lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; uint8_t v___x_5057_; lean_object* v___x_5058_; 
v___x_5052_ = lean_unsigned_to_nat(2u);
v___x_5053_ = lean_mk_empty_array_with_capacity(v___x_5052_);
v___x_5054_ = lean_array_push(v___x_5053_, v_prefix_5050_);
v___x_5055_ = lean_array_push(v___x_5054_, v_str_5051_);
v___x_5056_ = l_Lean_Fmt_Layouts_atomic(v___x_5055_);
lean_dec_ref(v___x_5055_);
v___x_5057_ = 0;
v___x_5058_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_5056_, v___x_5057_);
return v___x_5058_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Primitives(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Iterators_Producers_Range(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Iterators_Combinators_StepSize(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_FmtM_Layouts(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Primitives(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Iterators_Producers_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Iterators_Combinators_StepSize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default = _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default();
lean_mark_persistent(l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default);
l_Lean_Fmt_Layouts_Types_instInhabitedBlock = _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock();
lean_mark_persistent(l_Lean_Fmt_Layouts_Types_instInhabitedBlock);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_FmtM_Layouts(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Primitives(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Std_Data_Iterators_Producers_Range(uint8_t builtin);
lean_object* initialize_Std_Data_Iterators_Combinators_StepSize(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_FmtM_Layouts(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Primitives(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Iterators_Producers_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Iterators_Combinators_StepSize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_Layouts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_FmtM_Layouts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_FmtM_Layouts(builtin);
}
#ifdef __cplusplus
}
#endif
