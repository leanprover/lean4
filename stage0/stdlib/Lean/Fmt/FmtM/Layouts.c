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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
switch(lean_obj_tag(v_format_286_))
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
case 3:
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
default: 
{
lean_object* v___x_322_; 
v___x_322_ = l_Lean_Fmt_TaggedDoc_fillUsingSpace(v___y_290_);
return v___x_322_;
}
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
switch(lean_obj_tag(v_t_491_))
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
switch(lean_obj_tag(v_x_552_))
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
if (lean_obj_tag(v_next_566_) == 0)
{
lean_dec(v_inner_565_);
lean_dec_ref(v_a_563_);
lean_dec_ref(v_sep_560_);
return v_b_564_;
}
else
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
if (lean_obj_tag(v___y_689_) == 0)
{
v___y_683_ = v___y_690_;
goto v___jp_682_;
}
else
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
if (lean_obj_tag(v_afterElem_x3f_870_) == 0)
{
lean_object* v_fst_876_; 
v_fst_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_fst_876_);
lean_dec_ref(v___x_875_);
v_elems_872_ = v_fst_876_;
goto v___jp_871_;
}
else
{
lean_object* v_fst_877_; lean_object* v_val_878_; size_t v_sz_879_; size_t v___x_880_; lean_object* v_elems_881_; 
v_fst_877_ = lean_ctor_get(v___x_875_, 0);
lean_inc_n(v_fst_877_, 2);
lean_dec_ref(v___x_875_);
v_val_878_ = lean_ctor_get(v_afterElem_x3f_870_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v_afterElem_x3f_870_, 1);
v_sz_879_ = lean_array_size(v_fst_877_);
v___x_880_ = ((size_t)0ULL);
v_elems_881_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl_spec__0___redArg(v_fst_877_, v_val_878_, v_sz_879_, v___x_880_, v_fst_877_);
lean_dec(v_fst_877_);
v_elems_872_ = v_elems_881_;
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
lean_object* v___x_920_; lean_object* v_v_921_; lean_object* v___x_922_; lean_object* v_xs_x27_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_920_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_v_921_ = lean_array_fget(v_fst_906_, v___x_918_);
v___x_922_ = lean_box(0);
v_xs_x27_923_ = lean_array_fset(v_fst_906_, v___x_918_, v___x_922_);
v___x_924_ = lean_nat_sub(v___x_912_, v___x_917_);
v___x_925_ = lean_array_get_borrowed(v___x_920_, v_snd_907_, v___x_924_);
lean_dec(v___x_924_);
v___x_926_ = lean_unsigned_to_nat(3u);
v___x_927_ = lean_mk_empty_array_with_capacity(v___x_926_);
v___x_928_ = lean_array_push(v___x_927_, v_v_921_);
v___x_929_ = lean_array_push(v___x_928_, v_afterElem_904_);
lean_inc(v___x_925_);
v___x_930_ = lean_array_push(v___x_929_, v___x_925_);
v___x_931_ = l_Lean_Fmt_TaggedDoc_join(v___x_930_);
v___x_932_ = lean_array_fset(v_xs_x27_923_, v___x_918_, v___x_931_);
lean_dec(v___x_918_);
v___y_909_ = v___x_932_;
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep___boxed(lean_object* v_sep_933_, lean_object* v_sepArray_934_, lean_object* v_afterElem_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(v_sep_933_, v_sepArray_934_, v_afterElem_935_);
lean_dec_ref(v_sepArray_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0(lean_object* v___x_937_, lean_object* v_snd_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v_i_941_){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v_sep_948_; lean_object* v___x_949_; 
v___x_942_ = lean_array_get_borrowed(v___x_937_, v_snd_938_, v_i_941_);
v___x_943_ = lean_unsigned_to_nat(3u);
v___x_944_ = lean_mk_empty_array_with_capacity(v___x_943_);
v___x_945_ = lean_array_push(v___x_944_, v___y_939_);
lean_inc(v___x_942_);
v___x_946_ = lean_array_push(v___x_945_, v___x_942_);
v___x_947_ = lean_array_push(v___x_946_, v___y_940_);
v_sep_948_ = l_Lean_Fmt_TaggedDoc_join(v___x_947_);
lean_inc_ref(v_sep_948_);
v___x_949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_949_, 0, v_sep_948_);
lean_ctor_set(v___x_949_, 1, v_sep_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0___boxed(lean_object* v___x_950_, lean_object* v_snd_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v_i_954_){
_start:
{
lean_object* v_res_955_; 
v_res_955_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0(v___x_950_, v_snd_951_, v___y_952_, v___y_953_, v_i_954_);
lean_dec(v_i_954_);
lean_dec_ref(v_snd_951_);
lean_dec_ref(v___x_950_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(lean_object* v_sep_956_, lean_object* v_sepArray_957_, lean_object* v_afterElem_x3f_958_, lean_object* v_afterSep_x3f_959_){
_start:
{
lean_object* v___x_960_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_970_; 
v___x_960_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
if (lean_obj_tag(v_afterElem_x3f_958_) == 0)
{
lean_object* v___x_973_; 
v___x_973_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_970_ = v___x_973_;
goto v___jp_969_;
}
else
{
lean_object* v_val_974_; 
v_val_974_ = lean_ctor_get(v_afterElem_x3f_958_, 0);
lean_inc(v_val_974_);
lean_dec_ref_known(v_afterElem_x3f_958_, 1);
v___y_970_ = v_val_974_;
goto v___jp_969_;
}
v___jp_961_:
{
lean_object* v___x_964_; lean_object* v_fst_965_; lean_object* v_snd_966_; lean_object* v___f_967_; lean_object* v___x_968_; 
lean_inc_ref(v___y_962_);
v___x_964_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(v_sep_956_, v_sepArray_957_, v___y_962_);
v_fst_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_fst_965_);
v_snd_966_ = lean_ctor_get(v___x_964_, 1);
lean_inc(v_snd_966_);
lean_dec_ref(v___x_964_);
v___f_967_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___lam__0___boxed), 5, 4);
lean_closure_set(v___f_967_, 0, v___x_960_);
lean_closure_set(v___f_967_, 1, v_snd_966_);
lean_closure_set(v___f_967_, 2, v___y_962_);
lean_closure_set(v___f_967_, 3, v___y_963_);
v___x_968_ = l_Lean_Fmt_TaggedDoc_fillWith(v_fst_965_, v___f_967_);
return v___x_968_;
}
v___jp_969_:
{
if (lean_obj_tag(v_afterSep_x3f_959_) == 0)
{
lean_object* v___x_971_; 
v___x_971_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_962_ = v___y_970_;
v___y_963_ = v___x_971_;
goto v___jp_961_;
}
else
{
lean_object* v_val_972_; 
v_val_972_ = lean_ctor_get(v_afterSep_x3f_959_, 0);
lean_inc(v_val_972_);
lean_dec_ref_known(v_afterSep_x3f_959_, 1);
v___y_962_ = v___y_970_;
v___y_963_ = v_val_972_;
goto v___jp_961_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep___boxed(lean_object* v_sep_975_, lean_object* v_sepArray_976_, lean_object* v_afterElem_x3f_977_, lean_object* v_afterSep_x3f_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(v_sep_975_, v_sepArray_976_, v_afterElem_x3f_977_, v_afterSep_x3f_978_);
lean_dec_ref(v_sepArray_976_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0(lean_object* v___x_980_, lean_object* v_snd_981_, lean_object* v___y_982_, lean_object* v_i_983_){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v_sep_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_984_ = lean_array_get_borrowed(v___x_980_, v_snd_981_, v_i_983_);
v___x_985_ = lean_unsigned_to_nat(2u);
v___x_986_ = lean_mk_empty_array_with_capacity(v___x_985_);
lean_inc_ref(v___x_986_);
v___x_987_ = lean_array_push(v___x_986_, v___y_982_);
lean_inc(v___x_984_);
v___x_988_ = lean_array_push(v___x_987_, v___x_984_);
v_sep_989_ = l_Lean_Fmt_TaggedDoc_join(v___x_988_);
v___x_990_ = l_Lean_Fmt_TaggedDoc_space;
lean_inc_ref(v_sep_989_);
v___x_991_ = lean_array_push(v___x_986_, v_sep_989_);
v___x_992_ = lean_array_push(v___x_991_, v___x_990_);
v___x_993_ = l_Lean_Fmt_TaggedDoc_join(v___x_992_);
v___x_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
lean_ctor_set(v___x_994_, 1, v_sep_989_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0___boxed(lean_object* v___x_995_, lean_object* v_snd_996_, lean_object* v___y_997_, lean_object* v_i_998_){
_start:
{
lean_object* v_res_999_; 
v_res_999_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0(v___x_995_, v_snd_996_, v___y_997_, v_i_998_);
lean_dec(v_i_998_);
lean_dec_ref(v_snd_996_);
lean_dec_ref(v___x_995_);
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(lean_object* v_sep_1000_, lean_object* v_sepArray_1001_, lean_object* v_afterElem_x3f_1002_){
_start:
{
lean_object* v___x_1003_; lean_object* v___y_1005_; 
v___x_1003_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
if (lean_obj_tag(v_afterElem_x3f_1002_) == 0)
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_1005_ = v___x_1011_;
goto v___jp_1004_;
}
else
{
lean_object* v_val_1012_; 
v_val_1012_ = lean_ctor_get(v_afterElem_x3f_1002_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v_afterElem_x3f_1002_, 1);
v___y_1005_ = v_val_1012_;
goto v___jp_1004_;
}
v___jp_1004_:
{
lean_object* v___x_1006_; lean_object* v_fst_1007_; lean_object* v_snd_1008_; lean_object* v___f_1009_; lean_object* v___x_1010_; 
lean_inc_ref(v___y_1005_);
v___x_1006_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_splitAttachingTrailingSep(v_sep_1000_, v_sepArray_1001_, v___y_1005_);
v_fst_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_fst_1007_);
v_snd_1008_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_snd_1008_);
lean_dec_ref(v___x_1006_);
v___f_1009_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1009_, 0, v___x_1003_);
lean_closure_set(v___f_1009_, 1, v_snd_1008_);
lean_closure_set(v___f_1009_, 2, v___y_1005_);
v___x_1010_ = l_Lean_Fmt_TaggedDoc_fillWith(v_fst_1007_, v___f_1009_);
return v___x_1010_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep___boxed(lean_object* v_sep_1013_, lean_object* v_sepArray_1014_, lean_object* v_afterElem_x3f_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(v_sep_1013_, v_sepArray_1014_, v_afterElem_x3f_1015_);
lean_dec_ref(v_sepArray_1014_);
return v_res_1016_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepArray___closed__0(void){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = l_Lean_Fmt_TaggedDoc_space;
v___x_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepArray(lean_object* v_sep_1019_, lean_object* v_sepArray_1020_, lean_object* v_format_1021_){
_start:
{
lean_object* v___x_1022_; uint8_t v___y_1024_; 
v___x_1022_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
switch(lean_obj_tag(v_format_1021_))
{
case 1:
{
uint8_t v_trailingSep_1052_; 
v_trailingSep_1052_ = lean_ctor_get_uint8(v_format_1021_, sizeof(void*)*1 + 1);
v___y_1024_ = v_trailingSep_1052_;
goto v___jp_1023_;
}
case 3:
{
uint8_t v_trailingSep_1053_; 
v_trailingSep_1053_ = lean_ctor_get_uint8(v_format_1021_, sizeof(void*)*1);
v___y_1024_ = v_trailingSep_1053_;
goto v___jp_1023_;
}
default: 
{
uint8_t v_trailingSep_1054_; 
v_trailingSep_1054_ = lean_ctor_get_uint8(v_format_1021_, sizeof(void*)*2);
v___y_1024_ = v_trailingSep_1054_;
goto v___jp_1023_;
}
}
v___jp_1023_:
{
lean_object* v_sepArray_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; 
lean_inc_ref(v_sep_1019_);
v_sepArray_1025_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_1019_, v_sepArray_1020_, v___y_1024_);
v___x_1026_ = lean_array_get_size(v_sepArray_1025_);
v___x_1027_ = lean_unsigned_to_nat(0u);
v___x_1028_ = lean_nat_dec_eq(v___x_1026_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; uint8_t v___x_1030_; 
v___x_1029_ = lean_unsigned_to_nat(1u);
v___x_1030_ = lean_nat_dec_eq(v___x_1026_, v___x_1029_);
if (v___x_1030_ == 0)
{
switch(lean_obj_tag(v_format_1021_))
{
case 0:
{
lean_object* v_afterElem_x3f_1031_; lean_object* v_afterSep_x3f_1032_; lean_object* v___x_1033_; 
v_afterElem_x3f_1031_ = lean_ctor_get(v_format_1021_, 0);
lean_inc(v_afterElem_x3f_1031_);
v_afterSep_x3f_1032_ = lean_ctor_get(v_format_1021_, 1);
lean_inc(v_afterSep_x3f_1032_);
lean_dec_ref_known(v_format_1021_, 2);
v___x_1033_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep(v_sep_1019_, v_sepArray_1025_, v_afterElem_x3f_1031_, v_afterSep_x3f_1032_);
return v___x_1033_;
}
case 1:
{
uint8_t v_allowFlattening_1034_; lean_object* v_afterElem_x3f_1035_; lean_object* v_joinedUsingNl_1036_; 
v_allowFlattening_1034_ = lean_ctor_get_uint8(v_format_1021_, sizeof(void*)*1);
v_afterElem_x3f_1035_ = lean_ctor_get(v_format_1021_, 0);
lean_inc_n(v_afterElem_x3f_1035_, 2);
lean_dec_ref_known(v_format_1021_, 1);
lean_inc_ref(v_sep_1019_);
v_joinedUsingNl_1036_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingNl(v_sep_1019_, v_sepArray_1025_, v_afterElem_x3f_1035_);
if (v_allowFlattening_1034_ == 0)
{
lean_dec(v_afterElem_x3f_1035_);
lean_dec_ref(v_sepArray_1025_);
lean_dec_ref(v_sep_1019_);
return v_joinedUsingNl_1036_;
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1037_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepArray___closed__0, &l_Lean_Fmt_Layouts_sepArray___closed__0_once, _init_l_Lean_Fmt_Layouts_sepArray___closed__0);
v___x_1038_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_joinUsingSep(v_sep_1019_, v_sepArray_1025_, v_afterElem_x3f_1035_, v___x_1037_);
v___x_1039_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_1038_);
v___x_1040_ = lean_unsigned_to_nat(2u);
v___x_1041_ = lean_mk_empty_array_with_capacity(v___x_1040_);
v___x_1042_ = lean_array_push(v___x_1041_, v___x_1039_);
v___x_1043_ = lean_array_push(v___x_1042_, v_joinedUsingNl_1036_);
v___x_1044_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_1043_);
return v___x_1044_;
}
}
case 2:
{
lean_object* v_afterElem_x3f_1045_; lean_object* v_afterSep_x3f_1046_; lean_object* v___x_1047_; 
v_afterElem_x3f_1045_ = lean_ctor_get(v_format_1021_, 0);
lean_inc(v_afterElem_x3f_1045_);
v_afterSep_x3f_1046_ = lean_ctor_get(v_format_1021_, 1);
lean_inc(v_afterSep_x3f_1046_);
lean_dec_ref_known(v_format_1021_, 2);
v___x_1047_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSep(v_sep_1019_, v_sepArray_1025_, v_afterElem_x3f_1045_, v_afterSep_x3f_1046_);
lean_dec_ref(v_sepArray_1025_);
return v___x_1047_;
}
default: 
{
lean_object* v_afterElem_x3f_1048_; lean_object* v___x_1049_; 
v_afterElem_x3f_1048_ = lean_ctor_get(v_format_1021_, 0);
lean_inc(v_afterElem_x3f_1048_);
lean_dec_ref_known(v_format_1021_, 1);
v___x_1049_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_fillUsingSpacedSep(v_sep_1019_, v_sepArray_1025_, v_afterElem_x3f_1048_);
lean_dec_ref(v_sepArray_1025_);
return v___x_1049_;
}
}
}
else
{
lean_object* v___x_1050_; 
lean_dec_ref(v_format_1021_);
lean_dec_ref(v_sep_1019_);
v___x_1050_ = lean_array_get(v___x_1022_, v_sepArray_1025_, v___x_1027_);
lean_dec_ref(v_sepArray_1025_);
return v___x_1050_;
}
}
else
{
lean_object* v___x_1051_; 
lean_dec_ref(v_sepArray_1025_);
lean_dec_ref(v_format_1021_);
lean_dec_ref(v_sep_1019_);
v___x_1051_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_1051_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepArray___boxed(lean_object* v_sep_1055_, lean_object* v_sepArray_1056_, lean_object* v_format_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1055_, v_sepArray_1056_, v_format_1057_);
lean_dec_ref(v_sepArray_1056_);
return v_res_1058_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepLines___closed__0(void){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
return v___x_1060_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepLines___closed__1(void){
_start:
{
uint8_t v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1061_ = 1;
v___x_1062_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepLines___closed__0, &l_Lean_Fmt_Layouts_sepLines___closed__0_once, _init_l_Lean_Fmt_Layouts_sepLines___closed__0);
v___x_1063_ = lean_box(0);
v___x_1064_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v___x_1062_);
lean_ctor_set_uint8(v___x_1064_, sizeof(void*)*2, v___x_1061_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepLines(lean_object* v_sep_1065_, lean_object* v_lines_1066_, uint8_t v_includeSeps_1067_){
_start:
{
if (v_includeSeps_1067_ == 0)
{
lean_object* v___x_1068_; uint8_t v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1068_ = lean_box(0);
v___x_1069_ = 1;
v___x_1070_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_1070_, 0, v___x_1068_);
lean_ctor_set_uint8(v___x_1070_, sizeof(void*)*1, v_includeSeps_1067_);
lean_ctor_set_uint8(v___x_1070_, sizeof(void*)*1 + 1, v___x_1069_);
v___x_1071_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1065_, v_lines_1066_, v___x_1070_);
return v___x_1071_;
}
else
{
lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1072_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepLines___closed__1, &l_Lean_Fmt_Layouts_sepLines___closed__1_once, _init_l_Lean_Fmt_Layouts_sepLines___closed__1);
v___x_1073_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1065_, v_lines_1066_, v___x_1072_);
return v___x_1073_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepLines___boxed(lean_object* v_sep_1074_, lean_object* v_lines_1075_, lean_object* v_includeSeps_1076_){
_start:
{
uint8_t v_includeSeps_boxed_1077_; lean_object* v_res_1078_; 
v_includeSeps_boxed_1077_ = lean_unbox(v_includeSeps_1076_);
v_res_1078_ = l_Lean_Fmt_Layouts_sepLines(v_sep_1074_, v_lines_1075_, v_includeSeps_boxed_1077_);
lean_dec_ref(v_lines_1075_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepFill(lean_object* v_sep_1082_, lean_object* v_elems_1083_){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lean_Fmt_Layouts_sepFill___closed__0));
v___x_1085_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1082_, v_elems_1083_, v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepFill___boxed(lean_object* v_sep_1086_, lean_object* v_elems_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l_Lean_Fmt_Layouts_sepFill(v_sep_1086_, v_elems_1087_);
lean_dec_ref(v_elems_1087_);
return v_res_1088_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_1094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
return v___x_1094_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2(void){
_start:
{
uint8_t v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1095_ = 1;
v___x_1096_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1, &l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1_once, _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__1);
v___x_1097_ = lean_box(0);
v___x_1098_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
lean_ctor_set(v___x_1098_, 1, v___x_1096_);
lean_ctor_set_uint8(v___x_1098_, sizeof(void*)*2, v___x_1095_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical(lean_object* v_sep_1099_, lean_object* v_elems_1100_, uint8_t v_includeSeps_1101_){
_start:
{
uint8_t v___x_1102_; lean_object* v_elems_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1102_ = 1;
lean_inc_ref(v_sep_1099_);
v_elems_1103_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_1099_, v_elems_1100_, v___x_1102_);
v___x_1104_ = lean_array_get_size(v_elems_1103_);
v___x_1105_ = lean_unsigned_to_nat(1u);
v___x_1106_ = lean_nat_dec_eq(v___x_1104_, v___x_1105_);
if (v___x_1106_ == 0)
{
if (v_includeSeps_1101_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1107_ = ((lean_object*)(l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__0));
v___x_1108_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1099_, v_elems_1103_, v___x_1107_);
lean_dec_ref(v_elems_1103_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2, &l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2_once, _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2);
v___x_1110_ = l_Lean_Fmt_Layouts_sepArray(v_sep_1099_, v_elems_1103_, v___x_1109_);
lean_dec_ref(v_elems_1103_);
v___x_1111_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_1110_);
return v___x_1111_;
}
}
else
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
lean_dec_ref(v_sep_1099_);
v___x_1112_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1113_ = lean_unsigned_to_nat(0u);
v___x_1114_ = lean_array_get(v___x_1112_, v_elems_1103_, v___x_1113_);
lean_dec_ref(v_elems_1103_);
return v___x_1114_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical___boxed(lean_object* v_sep_1115_, lean_object* v_elems_1116_, lean_object* v_includeSeps_1117_){
_start:
{
uint8_t v_includeSeps_boxed_1118_; lean_object* v_res_1119_; 
v_includeSeps_boxed_1118_ = lean_unbox(v_includeSeps_1117_);
v_res_1119_ = l_Lean_Fmt_Layouts_sepHorizontalOrVertical(v_sep_1115_, v_elems_1116_, v_includeSeps_boxed_1118_);
lean_dec_ref(v_elems_1116_);
return v_res_1119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(lean_object* v___x_1120_, lean_object* v_docsWithIntermediateWhitespace_1121_, lean_object* v_a_1122_){
_start:
{
lean_object* v_fst_1123_; lean_object* v_snd_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1153_; 
v_fst_1123_ = lean_ctor_get(v_a_1122_, 0);
v_snd_1124_ = lean_ctor_get(v_a_1122_, 1);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_a_1122_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1126_ = v_a_1122_;
v_isShared_1127_ = v_isSharedCheck_1153_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_snd_1124_);
lean_inc(v_fst_1123_);
lean_dec(v_a_1122_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1153_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
uint8_t v___x_1128_; 
v___x_1128_ = lean_nat_dec_lt(v_snd_1124_, v___x_1120_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1130_; 
if (v_isShared_1127_ == 0)
{
v___x_1130_ = v___x_1126_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v_fst_1123_);
lean_ctor_set(v_reuseFailAlloc_1131_, 1, v_snd_1124_);
v___x_1130_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
return v___x_1130_;
}
}
else
{
lean_object* v___f_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___y_1137_; lean_object* v___x_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v___f_1132_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__0));
v___x_1133_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1134_ = lean_unsigned_to_nat(1u);
v___x_1135_ = lean_array_get_borrowed(v___x_1133_, v_docsWithIntermediateWhitespace_1121_, v_snd_1124_);
v___x_1148_ = lean_nat_add(v_snd_1124_, v___x_1134_);
v___x_1149_ = lean_array_get_size(v_docsWithIntermediateWhitespace_1121_);
v___x_1150_ = lean_nat_dec_lt(v___x_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; 
lean_dec(v___x_1148_);
v___x_1151_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_1137_ = v___x_1151_;
goto v___jp_1136_;
}
else
{
lean_object* v___x_1152_; 
v___x_1152_ = lean_array_fget_borrowed(v_docsWithIntermediateWhitespace_1121_, v___x_1148_);
lean_dec(v___x_1148_);
lean_inc(v___x_1152_);
v___y_1137_ = v___x_1152_;
goto v___jp_1136_;
}
v___jp_1136_:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1145_; 
lean_inc(v___x_1135_);
v___x_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1135_);
v___x_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1139_, 0, v___y_1137_);
lean_ctor_set(v___x_1139_, 1, v___f_1132_);
v___x_1140_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1138_, v___x_1139_);
v___x_1141_ = lean_array_push(v_fst_1123_, v___x_1140_);
v___x_1142_ = lean_unsigned_to_nat(2u);
v___x_1143_ = lean_nat_add(v_snd_1124_, v___x_1142_);
lean_dec(v_snd_1124_);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 1, v___x_1143_);
lean_ctor_set(v___x_1126_, 0, v___x_1141_);
v___x_1145_ = v___x_1126_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1147_, 1, v___x_1143_);
v___x_1145_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
v_a_1122_ = v___x_1145_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg___boxed(lean_object* v___x_1154_, lean_object* v_docsWithIntermediateWhitespace_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(v___x_1154_, v_docsWithIntermediateWhitespace_1155_, v_a_1156_);
lean_dec_ref(v_docsWithIntermediateWhitespace_1155_);
lean_dec(v___x_1154_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_retainedWhitespace(lean_object* v_docsWithIntermediateWhitespace_1163_){
_start:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = lean_array_get_size(v_docsWithIntermediateWhitespace_1163_);
v___x_1165_ = lean_unsigned_to_nat(0u);
v___x_1166_ = lean_nat_dec_eq(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
lean_object* v___x_1167_; uint8_t v___x_1168_; 
v___x_1167_ = lean_unsigned_to_nat(1u);
v___x_1168_ = lean_nat_dec_eq(v___x_1164_, v___x_1167_);
if (v___x_1168_ == 0)
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v_fst_1171_; lean_object* v___x_1172_; 
v___x_1169_ = ((lean_object*)(l_Lean_Fmt_Layouts_retainedWhitespace___closed__1));
v___x_1170_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(v___x_1164_, v_docsWithIntermediateWhitespace_1163_, v___x_1169_);
v_fst_1171_ = lean_ctor_get(v___x_1170_, 0);
lean_inc(v_fst_1171_);
lean_dec_ref(v___x_1170_);
v___x_1172_ = l_Lean_Fmt_TaggedDoc_combine(v_fst_1171_);
lean_dec(v_fst_1171_);
return v___x_1172_;
}
else
{
lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1173_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1174_ = lean_array_get_borrowed(v___x_1173_, v_docsWithIntermediateWhitespace_1163_, v___x_1165_);
lean_inc(v___x_1174_);
return v___x_1174_;
}
}
else
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_1175_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_retainedWhitespace___boxed(lean_object* v_docsWithIntermediateWhitespace_1176_){
_start:
{
lean_object* v_res_1177_; 
v_res_1177_ = l_Lean_Fmt_Layouts_retainedWhitespace(v_docsWithIntermediateWhitespace_1176_);
lean_dec_ref(v_docsWithIntermediateWhitespace_1176_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0(lean_object* v___x_1178_, lean_object* v_docsWithIntermediateWhitespace_1179_, lean_object* v_inst_1180_, lean_object* v_a_1181_){
_start:
{
lean_object* v___x_1182_; 
v___x_1182_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___redArg(v___x_1178_, v_docsWithIntermediateWhitespace_1179_, v_a_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0___boxed(lean_object* v___x_1183_, lean_object* v_docsWithIntermediateWhitespace_1184_, lean_object* v_inst_1185_, lean_object* v_a_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_Layouts_retainedWhitespace_spec__0(v___x_1183_, v_docsWithIntermediateWhitespace_1184_, v_inst_1185_, v_a_1186_);
lean_dec_ref(v_docsWithIntermediateWhitespace_1184_);
lean_dec(v___x_1183_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_unsafe__1___redArg(lean_object* v_v_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_unsafe__1(lean_object* v_00_u03c4_1190_, lean_object* v_v_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(lean_object* v_a_1193_, lean_object* v_x_1194_){
_start:
{
if (lean_obj_tag(v_x_1194_) == 0)
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_box(0);
return v___x_1195_;
}
else
{
lean_object* v_key_1196_; lean_object* v_value_1197_; lean_object* v_tail_1198_; size_t v_ptr_1199_; size_t v_ptr_1200_; uint8_t v___x_1201_; 
v_key_1196_ = lean_ctor_get(v_x_1194_, 0);
v_value_1197_ = lean_ctor_get(v_x_1194_, 1);
v_tail_1198_ = lean_ctor_get(v_x_1194_, 2);
v_ptr_1199_ = lean_ctor_get_usize(v_key_1196_, 1);
v_ptr_1200_ = lean_ctor_get_usize(v_a_1193_, 1);
v___x_1201_ = lean_usize_dec_eq(v_ptr_1199_, v_ptr_1200_);
if (v___x_1201_ == 0)
{
v_x_1194_ = v_tail_1198_;
goto _start;
}
else
{
lean_object* v___x_1203_; 
lean_inc(v_value_1197_);
v___x_1203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1203_, 0, v_value_1197_);
return v___x_1203_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg___boxed(lean_object* v_a_1204_, lean_object* v_x_1205_){
_start:
{
lean_object* v_res_1206_; 
v_res_1206_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(v_a_1204_, v_x_1205_);
lean_dec(v_x_1205_);
lean_dec_ref(v_a_1204_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(lean_object* v_m_1207_, lean_object* v_a_1208_){
_start:
{
lean_object* v_buckets_1209_; size_t v_ptr_1210_; lean_object* v___x_1211_; uint64_t v___x_1212_; uint64_t v___x_1213_; uint64_t v___x_1214_; uint64_t v_fold_1215_; uint64_t v___x_1216_; uint64_t v___x_1217_; uint64_t v___x_1218_; size_t v___x_1219_; size_t v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v_buckets_1209_ = lean_ctor_get(v_m_1207_, 1);
v_ptr_1210_ = lean_ctor_get_usize(v_a_1208_, 1);
v___x_1211_ = lean_array_get_size(v_buckets_1209_);
v___x_1212_ = lean_usize_to_uint64(v_ptr_1210_);
v___x_1213_ = 32ULL;
v___x_1214_ = lean_uint64_shift_right(v___x_1212_, v___x_1213_);
v_fold_1215_ = lean_uint64_xor(v___x_1212_, v___x_1214_);
v___x_1216_ = 16ULL;
v___x_1217_ = lean_uint64_shift_right(v_fold_1215_, v___x_1216_);
v___x_1218_ = lean_uint64_xor(v_fold_1215_, v___x_1217_);
v___x_1219_ = lean_uint64_to_usize(v___x_1218_);
v___x_1220_ = lean_usize_of_nat(v___x_1211_);
v___x_1221_ = ((size_t)1ULL);
v___x_1222_ = lean_usize_sub(v___x_1220_, v___x_1221_);
v___x_1223_ = lean_usize_land(v___x_1219_, v___x_1222_);
v___x_1224_ = lean_array_uget_borrowed(v_buckets_1209_, v___x_1223_);
v___x_1225_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(v_a_1208_, v___x_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg___boxed(lean_object* v_m_1226_, lean_object* v_a_1227_){
_start:
{
lean_object* v_res_1228_; 
v_res_1228_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(v_m_1226_, v_a_1227_);
lean_dec_ref(v_a_1227_);
lean_dec_ref(v_m_1226_);
return v_res_1228_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(lean_object* v_a_1229_, lean_object* v_b_1230_, lean_object* v_x_1231_){
_start:
{
if (lean_obj_tag(v_x_1231_) == 0)
{
lean_dec(v_b_1230_);
lean_dec_ref(v_a_1229_);
return v_x_1231_;
}
else
{
lean_object* v_key_1232_; lean_object* v_value_1233_; lean_object* v_tail_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1248_; 
v_key_1232_ = lean_ctor_get(v_x_1231_, 0);
v_value_1233_ = lean_ctor_get(v_x_1231_, 1);
v_tail_1234_ = lean_ctor_get(v_x_1231_, 2);
v_isSharedCheck_1248_ = !lean_is_exclusive(v_x_1231_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1236_ = v_x_1231_;
v_isShared_1237_ = v_isSharedCheck_1248_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_tail_1234_);
lean_inc(v_value_1233_);
lean_inc(v_key_1232_);
lean_dec(v_x_1231_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1248_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
size_t v_ptr_1238_; size_t v_ptr_1239_; uint8_t v___x_1240_; 
v_ptr_1238_ = lean_ctor_get_usize(v_key_1232_, 1);
v_ptr_1239_ = lean_ctor_get_usize(v_a_1229_, 1);
v___x_1240_ = lean_usize_dec_eq(v_ptr_1238_, v_ptr_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; lean_object* v___x_1243_; 
v___x_1241_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(v_a_1229_, v_b_1230_, v_tail_1234_);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 2, v___x_1241_);
v___x_1243_ = v___x_1236_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v_key_1232_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v_value_1233_);
lean_ctor_set(v_reuseFailAlloc_1244_, 2, v___x_1241_);
v___x_1243_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
return v___x_1243_;
}
}
else
{
lean_object* v___x_1246_; 
lean_dec(v_value_1233_);
lean_dec(v_key_1232_);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 1, v_b_1230_);
lean_ctor_set(v___x_1236_, 0, v_a_1229_);
v___x_1246_ = v___x_1236_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_a_1229_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v_b_1230_);
lean_ctor_set(v_reuseFailAlloc_1247_, 2, v_tail_1234_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_1249_, lean_object* v_x_1250_){
_start:
{
if (lean_obj_tag(v_x_1250_) == 0)
{
return v_x_1249_;
}
else
{
lean_object* v_key_1251_; lean_object* v_value_1252_; lean_object* v_tail_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1277_; 
v_key_1251_ = lean_ctor_get(v_x_1250_, 0);
v_value_1252_ = lean_ctor_get(v_x_1250_, 1);
v_tail_1253_ = lean_ctor_get(v_x_1250_, 2);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_x_1250_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1255_ = v_x_1250_;
v_isShared_1256_ = v_isSharedCheck_1277_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_tail_1253_);
lean_inc(v_value_1252_);
lean_inc(v_key_1251_);
lean_dec(v_x_1250_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1277_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
size_t v_ptr_1257_; lean_object* v___x_1258_; uint64_t v___x_1259_; uint64_t v___x_1260_; uint64_t v___x_1261_; uint64_t v_fold_1262_; uint64_t v___x_1263_; uint64_t v___x_1264_; uint64_t v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1273_; 
v_ptr_1257_ = lean_ctor_get_usize(v_key_1251_, 1);
v___x_1258_ = lean_array_get_size(v_x_1249_);
v___x_1259_ = lean_usize_to_uint64(v_ptr_1257_);
v___x_1260_ = 32ULL;
v___x_1261_ = lean_uint64_shift_right(v___x_1259_, v___x_1260_);
v_fold_1262_ = lean_uint64_xor(v___x_1259_, v___x_1261_);
v___x_1263_ = 16ULL;
v___x_1264_ = lean_uint64_shift_right(v_fold_1262_, v___x_1263_);
v___x_1265_ = lean_uint64_xor(v_fold_1262_, v___x_1264_);
v___x_1266_ = lean_uint64_to_usize(v___x_1265_);
v___x_1267_ = lean_usize_of_nat(v___x_1258_);
v___x_1268_ = ((size_t)1ULL);
v___x_1269_ = lean_usize_sub(v___x_1267_, v___x_1268_);
v___x_1270_ = lean_usize_land(v___x_1266_, v___x_1269_);
v___x_1271_ = lean_array_uget_borrowed(v_x_1249_, v___x_1270_);
lean_inc(v___x_1271_);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 2, v___x_1271_);
v___x_1273_ = v___x_1255_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_key_1251_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_value_1252_);
lean_ctor_set(v_reuseFailAlloc_1276_, 2, v___x_1271_);
v___x_1273_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_array_uset(v_x_1249_, v___x_1270_, v___x_1273_);
v_x_1249_ = v___x_1274_;
v_x_1250_ = v_tail_1253_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(lean_object* v_i_1278_, lean_object* v_source_1279_, lean_object* v_target_1280_){
_start:
{
lean_object* v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = lean_array_get_size(v_source_1279_);
v___x_1282_ = lean_nat_dec_lt(v_i_1278_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_dec_ref(v_source_1279_);
lean_dec(v_i_1278_);
return v_target_1280_;
}
else
{
lean_object* v_es_1283_; lean_object* v___x_1284_; lean_object* v_source_1285_; lean_object* v_target_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; 
v_es_1283_ = lean_array_fget(v_source_1279_, v_i_1278_);
v___x_1284_ = lean_box(0);
v_source_1285_ = lean_array_fset(v_source_1279_, v_i_1278_, v___x_1284_);
v_target_1286_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(v_target_1280_, v_es_1283_);
v___x_1287_ = lean_unsigned_to_nat(1u);
v___x_1288_ = lean_nat_add(v_i_1278_, v___x_1287_);
lean_dec(v_i_1278_);
v_i_1278_ = v___x_1288_;
v_source_1279_ = v_source_1285_;
v_target_1280_ = v_target_1286_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(lean_object* v_data_1290_){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v_nbuckets_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1291_ = lean_array_get_size(v_data_1290_);
v___x_1292_ = lean_unsigned_to_nat(2u);
v_nbuckets_1293_ = lean_nat_mul(v___x_1291_, v___x_1292_);
v___x_1294_ = lean_unsigned_to_nat(0u);
v___x_1295_ = lean_box(0);
v___x_1296_ = lean_mk_array(v_nbuckets_1293_, v___x_1295_);
v___x_1297_ = lean_array_propagate_mark(v_data_1290_, v___x_1296_);
v___x_1298_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(v___x_1294_, v_data_1290_, v___x_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(lean_object* v_a_1299_, lean_object* v_x_1300_){
_start:
{
if (lean_obj_tag(v_x_1300_) == 0)
{
uint8_t v___x_1301_; 
v___x_1301_ = 0;
return v___x_1301_;
}
else
{
lean_object* v_key_1302_; lean_object* v_tail_1303_; size_t v_ptr_1304_; size_t v_ptr_1305_; uint8_t v___x_1306_; 
v_key_1302_ = lean_ctor_get(v_x_1300_, 0);
v_tail_1303_ = lean_ctor_get(v_x_1300_, 2);
v_ptr_1304_ = lean_ctor_get_usize(v_key_1302_, 1);
v_ptr_1305_ = lean_ctor_get_usize(v_a_1299_, 1);
v___x_1306_ = lean_usize_dec_eq(v_ptr_1304_, v_ptr_1305_);
if (v___x_1306_ == 0)
{
v_x_1300_ = v_tail_1303_;
goto _start;
}
else
{
return v___x_1306_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg___boxed(lean_object* v_a_1308_, lean_object* v_x_1309_){
_start:
{
uint8_t v_res_1310_; lean_object* v_r_1311_; 
v_res_1310_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(v_a_1308_, v_x_1309_);
lean_dec(v_x_1309_);
lean_dec_ref(v_a_1308_);
v_r_1311_ = lean_box(v_res_1310_);
return v_r_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(lean_object* v_m_1312_, lean_object* v_a_1313_, lean_object* v_b_1314_){
_start:
{
lean_object* v_size_1315_; lean_object* v_buckets_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1360_; 
v_size_1315_ = lean_ctor_get(v_m_1312_, 0);
v_buckets_1316_ = lean_ctor_get(v_m_1312_, 1);
v_isSharedCheck_1360_ = !lean_is_exclusive(v_m_1312_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1318_ = v_m_1312_;
v_isShared_1319_ = v_isSharedCheck_1360_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_buckets_1316_);
lean_inc(v_size_1315_);
lean_dec(v_m_1312_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1360_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
size_t v_ptr_1320_; lean_object* v___x_1321_; uint64_t v___x_1322_; uint64_t v___x_1323_; uint64_t v___x_1324_; uint64_t v_fold_1325_; uint64_t v___x_1326_; uint64_t v___x_1327_; uint64_t v___x_1328_; size_t v___x_1329_; size_t v___x_1330_; size_t v___x_1331_; size_t v___x_1332_; size_t v___x_1333_; lean_object* v_bkt_1334_; uint8_t v___x_1335_; 
v_ptr_1320_ = lean_ctor_get_usize(v_a_1313_, 1);
v___x_1321_ = lean_array_get_size(v_buckets_1316_);
v___x_1322_ = lean_usize_to_uint64(v_ptr_1320_);
v___x_1323_ = 32ULL;
v___x_1324_ = lean_uint64_shift_right(v___x_1322_, v___x_1323_);
v_fold_1325_ = lean_uint64_xor(v___x_1322_, v___x_1324_);
v___x_1326_ = 16ULL;
v___x_1327_ = lean_uint64_shift_right(v_fold_1325_, v___x_1326_);
v___x_1328_ = lean_uint64_xor(v_fold_1325_, v___x_1327_);
v___x_1329_ = lean_uint64_to_usize(v___x_1328_);
v___x_1330_ = lean_usize_of_nat(v___x_1321_);
v___x_1331_ = ((size_t)1ULL);
v___x_1332_ = lean_usize_sub(v___x_1330_, v___x_1331_);
v___x_1333_ = lean_usize_land(v___x_1329_, v___x_1332_);
v_bkt_1334_ = lean_array_uget_borrowed(v_buckets_1316_, v___x_1333_);
v___x_1335_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(v_a_1313_, v_bkt_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; lean_object* v_size_x27_1337_; lean_object* v___x_1338_; lean_object* v_buckets_x27_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v___x_1336_ = lean_unsigned_to_nat(1u);
v_size_x27_1337_ = lean_nat_add(v_size_1315_, v___x_1336_);
lean_dec(v_size_1315_);
lean_inc(v_bkt_1334_);
v___x_1338_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1338_, 0, v_a_1313_);
lean_ctor_set(v___x_1338_, 1, v_b_1314_);
lean_ctor_set(v___x_1338_, 2, v_bkt_1334_);
v_buckets_x27_1339_ = lean_array_uset(v_buckets_1316_, v___x_1333_, v___x_1338_);
v___x_1340_ = lean_unsigned_to_nat(4u);
v___x_1341_ = lean_nat_mul(v_size_x27_1337_, v___x_1340_);
v___x_1342_ = lean_unsigned_to_nat(3u);
v___x_1343_ = lean_nat_div(v___x_1341_, v___x_1342_);
lean_dec(v___x_1341_);
v___x_1344_ = lean_array_get_size(v_buckets_x27_1339_);
v___x_1345_ = lean_nat_dec_le(v___x_1343_, v___x_1344_);
lean_dec(v___x_1343_);
if (v___x_1345_ == 0)
{
lean_object* v_val_1346_; lean_object* v___x_1348_; 
v_val_1346_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(v_buckets_x27_1339_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 1, v_val_1346_);
lean_ctor_set(v___x_1318_, 0, v_size_x27_1337_);
v___x_1348_ = v___x_1318_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_size_x27_1337_);
lean_ctor_set(v_reuseFailAlloc_1349_, 1, v_val_1346_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
else
{
lean_object* v___x_1351_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 1, v_buckets_x27_1339_);
lean_ctor_set(v___x_1318_, 0, v_size_x27_1337_);
v___x_1351_ = v___x_1318_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_size_x27_1337_);
lean_ctor_set(v_reuseFailAlloc_1352_, 1, v_buckets_x27_1339_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
else
{
lean_object* v___x_1353_; lean_object* v_buckets_x27_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1358_; 
lean_inc(v_bkt_1334_);
v___x_1353_ = lean_box(0);
v_buckets_x27_1354_ = lean_array_uset(v_buckets_1316_, v___x_1333_, v___x_1353_);
v___x_1355_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(v_a_1313_, v_b_1314_, v_bkt_1334_);
v___x_1356_ = lean_array_uset(v_buckets_x27_1354_, v___x_1333_, v___x_1355_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 1, v___x_1356_);
v___x_1358_ = v___x_1318_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_size_1315_);
lean_ctor_set(v_reuseFailAlloc_1359_, 1, v___x_1356_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(lean_object* v_a_1361_, lean_object* v_a_1362_){
_start:
{
lean_object* v___y_1364_; 
switch(lean_obj_tag(v_a_1361_))
{
case 1:
{
lean_dec_ref_known(v_a_1361_, 2);
v___y_1364_ = v_a_1362_;
goto v___jp_1363_;
}
case 2:
{
lean_dec_ref_known(v_a_1361_, 2);
v___y_1364_ = v_a_1362_;
goto v___jp_1363_;
}
case 3:
{
lean_object* v_id_1368_; lean_object* v_d_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; 
v_id_1368_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_id_1368_);
v_d_1369_ = lean_ctor_get(v_a_1361_, 2);
lean_inc(v_d_1369_);
lean_dec_ref_known(v_a_1361_, 3);
v___x_1370_ = l_Lean_Fmt_multiLineRawTagId;
v___x_1371_ = lean_nat_dec_eq(v_id_1368_, v___x_1370_);
lean_dec(v_id_1368_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; 
v___x_1372_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1369_, v_a_1362_);
return v___x_1372_;
}
else
{
lean_object* v___x_1373_; lean_object* v___x_1374_; 
lean_dec(v_d_1369_);
v___x_1373_ = lean_box(v___x_1371_);
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v___x_1373_);
lean_ctor_set(v___x_1374_, 1, v_a_1362_);
return v___x_1374_;
}
}
case 4:
{
lean_object* v_d_1375_; lean_object* v___x_1376_; 
v_d_1375_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_d_1375_);
lean_dec_ref_known(v_a_1361_, 2);
v___x_1376_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1375_, v_a_1362_);
return v___x_1376_;
}
case 5:
{
lean_object* v_d_1377_; lean_object* v___x_1378_; 
v_d_1377_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_d_1377_);
lean_dec_ref_known(v_a_1361_, 2);
v___x_1378_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1377_, v_a_1362_);
return v___x_1378_;
}
case 6:
{
lean_object* v_d_1379_; lean_object* v___x_1380_; 
v_d_1379_ = lean_ctor_get(v_a_1361_, 2);
lean_inc(v_d_1379_);
lean_dec_ref_known(v_a_1361_, 3);
v___x_1380_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1379_, v_a_1362_);
return v___x_1380_;
}
case 7:
{
uint8_t v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
lean_dec_ref_known(v_a_1361_, 2);
v___x_1381_ = 1;
v___x_1382_ = lean_box(v___x_1381_);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
lean_ctor_set(v___x_1383_, 1, v_a_1362_);
return v___x_1383_;
}
case 8:
{
lean_object* v_d_1384_; lean_object* v___x_1385_; 
v_d_1384_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_d_1384_);
lean_dec_ref_known(v_a_1361_, 2);
v___x_1385_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1384_, v_a_1362_);
return v___x_1385_;
}
case 9:
{
lean_object* v_d_1386_; lean_object* v___x_1387_; 
v_d_1386_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_d_1386_);
lean_dec_ref_known(v_a_1361_, 2);
v___x_1387_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1386_, v_a_1362_);
return v___x_1387_;
}
case 10:
{
lean_object* v_d_1388_; lean_object* v___x_1389_; 
v_d_1388_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_d_1388_);
lean_dec_ref_known(v_a_1361_, 2);
v___x_1389_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1388_, v_a_1362_);
return v___x_1389_;
}
case 11:
{
lean_object* v_d_1390_; lean_object* v___x_1391_; 
v_d_1390_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_d_1390_);
lean_dec_ref_known(v_a_1361_, 2);
v___x_1391_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1390_, v_a_1362_);
return v___x_1391_;
}
case 12:
{
lean_object* v_d_1392_; lean_object* v___x_1393_; 
v_d_1392_ = lean_ctor_get(v_a_1361_, 2);
lean_inc(v_d_1392_);
lean_dec_ref_known(v_a_1361_, 3);
v___x_1393_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1392_, v_a_1362_);
return v___x_1393_;
}
case 13:
{
lean_object* v_d_1394_; lean_object* v___x_1395_; 
v_d_1394_ = lean_ctor_get(v_a_1361_, 2);
lean_inc(v_d_1394_);
lean_dec_ref_known(v_a_1361_, 3);
v___x_1395_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_d_1394_, v_a_1362_);
return v___x_1395_;
}
case 14:
{
lean_object* v_a_1396_; lean_object* v_b_1397_; lean_object* v___x_1398_; lean_object* v_fst_1399_; lean_object* v_snd_1400_; lean_object* v___x_1401_; uint8_t v___x_1402_; 
v_a_1396_ = lean_ctor_get(v_a_1361_, 1);
lean_inc(v_a_1396_);
v_b_1397_ = lean_ctor_get(v_a_1361_, 2);
lean_inc(v_b_1397_);
lean_dec_ref_known(v_a_1361_, 3);
v___x_1398_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_a_1396_, v_a_1362_);
v_fst_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_fst_1399_);
v_snd_1400_ = lean_ctor_get(v___x_1398_, 1);
lean_inc(v_snd_1400_);
lean_dec_ref(v___x_1398_);
v___x_1401_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_b_1397_, v_snd_1400_);
v___x_1402_ = lean_unbox(v_fst_1399_);
if (v___x_1402_ == 0)
{
lean_object* v_snd_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1410_; 
v_snd_1403_ = lean_ctor_get(v___x_1401_, 1);
v_isSharedCheck_1410_ = !lean_is_exclusive(v___x_1401_);
if (v_isSharedCheck_1410_ == 0)
{
lean_object* v_unused_1411_; 
v_unused_1411_ = lean_ctor_get(v___x_1401_, 0);
lean_dec(v_unused_1411_);
v___x_1405_ = v___x_1401_;
v_isShared_1406_ = v_isSharedCheck_1410_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_snd_1403_);
lean_dec(v___x_1401_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1410_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1408_; 
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 0, v_fst_1399_);
v___x_1408_ = v___x_1405_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v_fst_1399_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_snd_1403_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
else
{
lean_dec(v_fst_1399_);
return v___x_1401_;
}
}
default: 
{
uint8_t v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; 
lean_dec(v_a_1361_);
v___x_1412_ = 0;
v___x_1413_ = lean_box(v___x_1412_);
v___x_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
lean_ctor_set(v___x_1414_, 1, v_a_1362_);
return v___x_1414_;
}
}
v___jp_1363_:
{
uint8_t v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1365_ = 0;
v___x_1366_ = lean_box(v___x_1365_);
v___x_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1366_);
lean_ctor_set(v___x_1367_, 1, v___y_1364_);
return v___x_1367_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(lean_object* v_v_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_cacheKey_1417_; lean_object* v___x_1418_; 
lean_inc(v_v_1415_);
v_cacheKey_1417_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_1415_);
v___x_1418_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(v_a_1416_, v_cacheKey_1417_);
if (lean_obj_tag(v___x_1418_) == 0)
{
lean_object* v___x_1419_; lean_object* v_fst_1420_; lean_object* v_snd_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1429_; 
v___x_1419_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(v_v_1415_, v_a_1416_);
v_fst_1420_ = lean_ctor_get(v___x_1419_, 0);
v_snd_1421_ = lean_ctor_get(v___x_1419_, 1);
v_isSharedCheck_1429_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1429_ == 0)
{
v___x_1423_ = v___x_1419_;
v_isShared_1424_ = v_isSharedCheck_1429_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_snd_1421_);
lean_inc(v_fst_1420_);
lean_dec(v___x_1419_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1429_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1425_; lean_object* v___x_1427_; 
lean_inc(v_fst_1420_);
v___x_1425_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(v_snd_1421_, v_cacheKey_1417_, v_fst_1420_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 1, v___x_1425_);
v___x_1427_ = v___x_1423_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_fst_1420_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v___x_1425_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
}
else
{
lean_object* v_val_1430_; lean_object* v___x_1431_; 
lean_dec_ref(v_cacheKey_1417_);
lean_dec(v_v_1415_);
v_val_1430_ = lean_ctor_get(v___x_1418_, 0);
lean_inc(v_val_1430_);
lean_dec_ref_known(v___x_1418_, 1);
v___x_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1431_, 0, v_val_1430_);
lean_ctor_set(v___x_1431_, 1, v_a_1416_);
return v___x_1431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go(lean_object* v_00_u03c4_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_){
_start:
{
lean_object* v___x_1435_; 
v___x_1435_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_go___redArg(v_a_1433_, v_a_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized(lean_object* v_00_u03c4_1436_, lean_object* v_v_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_v_1437_, v_a_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0(lean_object* v_00_u03c4_1440_, lean_object* v_00_u03b2_1441_, lean_object* v_m_1442_, lean_object* v_a_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___redArg(v_m_1442_, v_a_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0___boxed(lean_object* v_00_u03c4_1445_, lean_object* v_00_u03b2_1446_, lean_object* v_m_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0(v_00_u03c4_1445_, v_00_u03b2_1446_, v_m_1447_, v_a_1448_);
lean_dec_ref(v_a_1448_);
lean_dec_ref(v_m_1447_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1(lean_object* v_00_u03c4_1450_, lean_object* v_00_u03b2_1451_, lean_object* v_m_1452_, lean_object* v_a_1453_, lean_object* v_b_1454_){
_start:
{
lean_object* v___x_1455_; 
v___x_1455_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1___redArg(v_m_1452_, v_a_1453_, v_b_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1(lean_object* v_00_u03c4_1456_, lean_object* v_00_u03b2_1457_, lean_object* v_a_1458_, lean_object* v_x_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___redArg(v_a_1458_, v_x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1___boxed(lean_object* v_00_u03c4_1461_, lean_object* v_00_u03b2_1462_, lean_object* v_a_1463_, lean_object* v_x_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__0_spec__1(v_00_u03c4_1461_, v_00_u03b2_1462_, v_a_1463_, v_x_1464_);
lean_dec(v_x_1464_);
lean_dec_ref(v_a_1463_);
return v_res_1465_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3(lean_object* v_00_u03c4_1466_, lean_object* v_00_u03b2_1467_, lean_object* v_a_1468_, lean_object* v_x_1469_){
_start:
{
uint8_t v___x_1470_; 
v___x_1470_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___redArg(v_a_1468_, v_x_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3___boxed(lean_object* v_00_u03c4_1471_, lean_object* v_00_u03b2_1472_, lean_object* v_a_1473_, lean_object* v_x_1474_){
_start:
{
uint8_t v_res_1475_; lean_object* v_r_1476_; 
v_res_1475_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__3(v_00_u03c4_1471_, v_00_u03b2_1472_, v_a_1473_, v_x_1474_);
lean_dec(v_x_1474_);
lean_dec_ref(v_a_1473_);
v_r_1476_ = lean_box(v_res_1475_);
return v_r_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4(lean_object* v_00_u03c4_1477_, lean_object* v_00_u03b2_1478_, lean_object* v_data_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4___redArg(v_data_1479_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5(lean_object* v_00_u03c4_1481_, lean_object* v_00_u03b2_1482_, lean_object* v_a_1483_, lean_object* v_b_1484_, lean_object* v_x_1485_){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__5___redArg(v_a_1483_, v_b_1484_, v_x_1485_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5(lean_object* v_00_u03c4_1487_, lean_object* v_00_u03b2_1488_, lean_object* v_i_1489_, lean_object* v_source_1490_, lean_object* v_target_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5___redArg(v_i_1489_, v_source_1490_, v_target_1491_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03c4_1493_, lean_object* v_00_u03b2_1494_, lean_object* v_x_1495_, lean_object* v_x_1496_){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized_spec__1_spec__4_spec__5_spec__6___redArg(v_x_1495_, v_x_1496_);
return v___x_1497_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__0(void){
_start:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1498_ = lean_box(0);
v___x_1499_ = lean_unsigned_to_nat(16u);
v___x_1500_ = lean_mk_array(v___x_1499_, v___x_1498_);
return v___x_1500_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__1(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1501_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___redArg___closed__0, &l_Lean_Fmt_Layouts_isAligned___redArg___closed__0_once, _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__0);
v___x_1502_ = lean_unsigned_to_nat(0u);
v___x_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1502_);
lean_ctor_set(v___x_1503_, 1, v___x_1501_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___redArg(lean_object* v_v_1504_){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v_fst_1507_; 
v___x_1505_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___redArg___closed__1, &l_Lean_Fmt_Layouts_isAligned___redArg___closed__1_once, _init_l_Lean_Fmt_Layouts_isAligned___redArg___closed__1);
v___x_1506_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_v_1504_, v___x_1505_);
v_fst_1507_ = lean_ctor_get(v___x_1506_, 0);
lean_inc(v_fst_1507_);
lean_dec_ref(v___x_1506_);
return v_fst_1507_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_isAligned(lean_object* v_00_u03c4_1508_, lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_v_1511_){
_start:
{
lean_object* v___x_1512_; uint8_t v___x_1513_; 
v___x_1512_ = l_Lean_Fmt_Layouts_isAligned___redArg(v_v_1511_);
v___x_1513_ = lean_unbox(v___x_1512_);
lean_dec(v___x_1512_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___boxed(lean_object* v_00_u03c4_1514_, lean_object* v_inst_1515_, lean_object* v_inst_1516_, lean_object* v_v_1517_){
_start:
{
uint8_t v_res_1518_; lean_object* v_r_1519_; 
v_res_1518_ = l_Lean_Fmt_Layouts_isAligned(v_00_u03c4_1514_, v_inst_1515_, v_inst_1516_, v_v_1517_);
lean_dec_ref(v_inst_1516_);
lean_dec_ref(v_inst_1515_);
v_r_1519_ = lean_box(v_res_1518_);
return v_r_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl(uint8_t v_x_1520_){
_start:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = lean_box(v_x_1520_);
v___x_1522_ = lean_obj_tag_nat(v___x_1521_);
lean_dec(v___x_1521_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl___boxed(lean_object* v_x_1523_){
_start:
{
uint8_t v_x_4__boxed_1524_; lean_object* v_res_1525_; 
v_x_4__boxed_1524_ = lean_unbox(v_x_1523_);
v_res_1525_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorIdx___impl(v_x_4__boxed_1524_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg(lean_object* v_k_1526_){
_start:
{
lean_inc(v_k_1526_);
return v_k_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg___boxed(lean_object* v_k_1527_){
_start:
{
lean_object* v_res_1528_; 
v_res_1528_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___redArg(v_k_1527_);
lean_dec(v_k_1527_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim(lean_object* v_motive_1529_, lean_object* v_ctorIdx_1530_, uint8_t v_t_1531_, lean_object* v_h_1532_, lean_object* v_k_1533_){
_start:
{
lean_inc(v_k_1533_);
return v_k_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim___boxed(lean_object* v_motive_1534_, lean_object* v_ctorIdx_1535_, lean_object* v_t_1536_, lean_object* v_h_1537_, lean_object* v_k_1538_){
_start:
{
uint8_t v_t_boxed_1539_; lean_object* v_res_1540_; 
v_t_boxed_1539_ = lean_unbox(v_t_1536_);
v_res_1540_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_ctorElim(v_motive_1534_, v_ctorIdx_1535_, v_t_boxed_1539_, v_h_1537_, v_k_1538_);
lean_dec(v_k_1538_);
lean_dec(v_ctorIdx_1535_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg(lean_object* v_withoutSpacing_1541_){
_start:
{
lean_inc(v_withoutSpacing_1541_);
return v_withoutSpacing_1541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg___boxed(lean_object* v_withoutSpacing_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___redArg(v_withoutSpacing_1542_);
lean_dec(v_withoutSpacing_1542_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim(lean_object* v_motive_1544_, uint8_t v_t_1545_, lean_object* v_h_1546_, lean_object* v_withoutSpacing_1547_){
_start:
{
lean_inc(v_withoutSpacing_1547_);
return v_withoutSpacing_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim___boxed(lean_object* v_motive_1548_, lean_object* v_t_1549_, lean_object* v_h_1550_, lean_object* v_withoutSpacing_1551_){
_start:
{
uint8_t v_t_boxed_1552_; lean_object* v_res_1553_; 
v_t_boxed_1552_ = lean_unbox(v_t_1549_);
v_res_1553_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacing_elim(v_motive_1548_, v_t_boxed_1552_, v_h_1550_, v_withoutSpacing_1551_);
lean_dec(v_withoutSpacing_1551_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg(lean_object* v_withoutSpacingIfAtomic_1554_){
_start:
{
lean_inc(v_withoutSpacingIfAtomic_1554_);
return v_withoutSpacingIfAtomic_1554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg___boxed(lean_object* v_withoutSpacingIfAtomic_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___redArg(v_withoutSpacingIfAtomic_1555_);
lean_dec(v_withoutSpacingIfAtomic_1555_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim(lean_object* v_motive_1557_, uint8_t v_t_1558_, lean_object* v_h_1559_, lean_object* v_withoutSpacingIfAtomic_1560_){
_start:
{
lean_inc(v_withoutSpacingIfAtomic_1560_);
return v_withoutSpacingIfAtomic_1560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim___boxed(lean_object* v_motive_1561_, lean_object* v_t_1562_, lean_object* v_h_1563_, lean_object* v_withoutSpacingIfAtomic_1564_){
_start:
{
uint8_t v_t_boxed_1565_; lean_object* v_res_1566_; 
v_t_boxed_1565_ = lean_unbox(v_t_1562_);
v_res_1566_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withoutSpacingIfAtomic_elim(v_motive_1561_, v_t_boxed_1565_, v_h_1563_, v_withoutSpacingIfAtomic_1564_);
lean_dec(v_withoutSpacingIfAtomic_1564_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg(lean_object* v_withSpacing_1567_){
_start:
{
lean_inc(v_withSpacing_1567_);
return v_withSpacing_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg___boxed(lean_object* v_withSpacing_1568_){
_start:
{
lean_object* v_res_1569_; 
v_res_1569_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___redArg(v_withSpacing_1568_);
lean_dec(v_withSpacing_1568_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim(lean_object* v_motive_1570_, uint8_t v_t_1571_, lean_object* v_h_1572_, lean_object* v_withSpacing_1573_){
_start:
{
lean_inc(v_withSpacing_1573_);
return v_withSpacing_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim___boxed(lean_object* v_motive_1574_, lean_object* v_t_1575_, lean_object* v_h_1576_, lean_object* v_withSpacing_1577_){
_start:
{
uint8_t v_t_boxed_1578_; lean_object* v_res_1579_; 
v_t_boxed_1578_ = lean_unbox(v_t_1575_);
v_res_1579_ = l_Lean_Fmt_Layouts_Types_PrefixOperatorFormat_withSpacing_elim(v_motive_1574_, v_t_boxed_1578_, v_h_1576_, v_withSpacing_1577_);
lean_dec(v_withSpacing_1577_);
return v_res_1579_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1580_ = lean_box(0);
v___x_1581_ = lean_unsigned_to_nat(16u);
v___x_1582_ = lean_mk_array(v___x_1581_, v___x_1580_);
return v___x_1582_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v___x_1583_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0, &l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0_once, _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__0);
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1584_);
lean_ctor_set(v___x_1585_, 1, v___x_1583_);
return v___x_1585_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(lean_object* v_v_1586_){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v_fst_1589_; uint8_t v___x_1590_; 
v___x_1587_ = lean_obj_once(&l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1, &l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1_once, _init_l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___closed__1);
v___x_1588_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_isAligned_goMemoized___redArg(v_v_1586_, v___x_1587_);
v_fst_1589_ = lean_ctor_get(v___x_1588_, 0);
lean_inc(v_fst_1589_);
lean_dec_ref(v___x_1588_);
v___x_1590_ = lean_unbox(v_fst_1589_);
lean_dec(v_fst_1589_);
return v___x_1590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0___boxed(lean_object* v_v_1591_){
_start:
{
uint8_t v_res_1592_; lean_object* v_r_1593_; 
v_res_1592_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_v_1591_);
v_r_1593_ = lean_box(v_res_1592_);
return v_r_1593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object* v_prefixOperatorTk_1594_, lean_object* v_operand_1595_, uint8_t v_format_1596_){
_start:
{
uint8_t v___x_1597_; lean_object* v___y_1599_; 
v___x_1597_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_prefixOperatorTk_1594_);
if (v___x_1597_ == 0)
{
if (v_format_1596_ == 0)
{
goto v___jp_1610_;
}
else
{
goto v___jp_1619_;
}
}
else
{
lean_dec_ref(v_prefixOperatorTk_1594_);
return v_operand_1595_;
}
v___jp_1598_:
{
lean_object* v_doc_1600_; uint8_t v___x_1601_; 
v_doc_1600_ = lean_ctor_get(v_operand_1595_, 0);
lean_inc(v_doc_1600_);
lean_dec_ref(v_operand_1595_);
v___x_1601_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_1600_);
if (v___x_1601_ == 0)
{
return v___y_1599_;
}
else
{
lean_object* v_doc_1602_; 
v_doc_1602_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___y_1599_, v___x_1597_);
return v_doc_1602_;
}
}
v___jp_1603_:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1604_ = lean_unsigned_to_nat(2u);
v___x_1605_ = lean_mk_empty_array_with_capacity(v___x_1604_);
v___x_1606_ = lean_array_push(v___x_1605_, v_prefixOperatorTk_1594_);
lean_inc_ref(v_operand_1595_);
v___x_1607_ = lean_array_push(v___x_1606_, v_operand_1595_);
v___x_1608_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_1607_);
lean_dec_ref(v___x_1607_);
v___x_1609_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1608_);
v___y_1599_ = v___x_1609_;
goto v___jp_1598_;
}
v___jp_1610_:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1611_ = lean_unsigned_to_nat(2u);
v___x_1612_ = lean_mk_empty_array_with_capacity(v___x_1611_);
v___x_1613_ = lean_array_push(v___x_1612_, v_prefixOperatorTk_1594_);
lean_inc_ref(v_operand_1595_);
v___x_1614_ = lean_array_push(v___x_1613_, v_operand_1595_);
v___x_1615_ = l_Lean_Fmt_Layouts_atomic(v___x_1614_);
lean_dec_ref(v___x_1614_);
v___x_1616_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1615_);
v___y_1599_ = v___x_1616_;
goto v___jp_1598_;
}
v___jp_1617_:
{
uint8_t v___x_1618_; 
lean_inc_ref(v_operand_1595_);
v___x_1618_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_operand_1595_);
if (v___x_1618_ == 0)
{
goto v___jp_1610_;
}
else
{
goto v___jp_1603_;
}
}
v___jp_1619_:
{
if (v_format_1596_ == 1)
{
uint8_t v___x_1620_; 
v___x_1620_ = l_Lean_Fmt_TaggedDoc_isAtomic(v_operand_1595_);
if (v___x_1620_ == 0)
{
uint8_t v___x_1621_; 
lean_inc_ref(v_operand_1595_);
v___x_1621_ = l_Lean_Fmt_TaggedDoc_isSelfDelimited(v_operand_1595_);
if (v___x_1621_ == 0)
{
goto v___jp_1603_;
}
else
{
goto v___jp_1617_;
}
}
else
{
goto v___jp_1617_;
}
}
else
{
goto v___jp_1603_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_prefixOperator___boxed(lean_object* v_prefixOperatorTk_1622_, lean_object* v_operand_1623_, lean_object* v_format_1624_){
_start:
{
uint8_t v_format_boxed_1625_; lean_object* v_res_1626_; 
v_format_boxed_1625_ = lean_unbox(v_format_1624_);
v_res_1626_ = l_Lean_Fmt_Layouts_prefixOperator(v_prefixOperatorTk_1622_, v_operand_1623_, v_format_boxed_1625_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl(uint8_t v_x_1627_){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = lean_box(v_x_1627_);
v___x_1629_ = lean_obj_tag_nat(v___x_1628_);
lean_dec(v___x_1628_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl___boxed(lean_object* v_x_1630_){
_start:
{
uint8_t v_x_4__boxed_1631_; lean_object* v_res_1632_; 
v_x_4__boxed_1631_ = lean_unbox(v_x_1630_);
v_res_1632_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorIdx___impl(v_x_4__boxed_1631_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg(lean_object* v_k_1633_){
_start:
{
lean_inc(v_k_1633_);
return v_k_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg___boxed(lean_object* v_k_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___redArg(v_k_1634_);
lean_dec(v_k_1634_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim(lean_object* v_motive_1636_, lean_object* v_ctorIdx_1637_, uint8_t v_t_1638_, lean_object* v_h_1639_, lean_object* v_k_1640_){
_start:
{
lean_inc(v_k_1640_);
return v_k_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim___boxed(lean_object* v_motive_1641_, lean_object* v_ctorIdx_1642_, lean_object* v_t_1643_, lean_object* v_h_1644_, lean_object* v_k_1645_){
_start:
{
uint8_t v_t_boxed_1646_; lean_object* v_res_1647_; 
v_t_boxed_1646_ = lean_unbox(v_t_1643_);
v_res_1647_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_ctorElim(v_motive_1641_, v_ctorIdx_1642_, v_t_boxed_1646_, v_h_1644_, v_k_1645_);
lean_dec(v_k_1645_);
lean_dec(v_ctorIdx_1642_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg(lean_object* v_withoutSpacing_1648_){
_start:
{
lean_inc(v_withoutSpacing_1648_);
return v_withoutSpacing_1648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg___boxed(lean_object* v_withoutSpacing_1649_){
_start:
{
lean_object* v_res_1650_; 
v_res_1650_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___redArg(v_withoutSpacing_1649_);
lean_dec(v_withoutSpacing_1649_);
return v_res_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim(lean_object* v_motive_1651_, uint8_t v_t_1652_, lean_object* v_h_1653_, lean_object* v_withoutSpacing_1654_){
_start:
{
lean_inc(v_withoutSpacing_1654_);
return v_withoutSpacing_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim___boxed(lean_object* v_motive_1655_, lean_object* v_t_1656_, lean_object* v_h_1657_, lean_object* v_withoutSpacing_1658_){
_start:
{
uint8_t v_t_boxed_1659_; lean_object* v_res_1660_; 
v_t_boxed_1659_ = lean_unbox(v_t_1656_);
v_res_1660_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withoutSpacing_elim(v_motive_1655_, v_t_boxed_1659_, v_h_1657_, v_withoutSpacing_1658_);
lean_dec(v_withoutSpacing_1658_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg(lean_object* v_withSpacing_1661_){
_start:
{
lean_inc(v_withSpacing_1661_);
return v_withSpacing_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg___boxed(lean_object* v_withSpacing_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___redArg(v_withSpacing_1662_);
lean_dec(v_withSpacing_1662_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim(lean_object* v_motive_1664_, uint8_t v_t_1665_, lean_object* v_h_1666_, lean_object* v_withSpacing_1667_){
_start:
{
lean_inc(v_withSpacing_1667_);
return v_withSpacing_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim___boxed(lean_object* v_motive_1668_, lean_object* v_t_1669_, lean_object* v_h_1670_, lean_object* v_withSpacing_1671_){
_start:
{
uint8_t v_t_boxed_1672_; lean_object* v_res_1673_; 
v_t_boxed_1672_ = lean_unbox(v_t_1669_);
v_res_1673_ = l_Lean_Fmt_Layouts_Types_PostfixOperatorFormat_withSpacing_elim(v_motive_1668_, v_t_boxed_1672_, v_h_1670_, v_withSpacing_1671_);
lean_dec(v_withSpacing_1671_);
return v_res_1673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_postfixOperator(lean_object* v_operand_1674_, lean_object* v_postfixOperatorTk_1675_, uint8_t v_format_1676_){
_start:
{
uint8_t v___x_1677_; 
v___x_1677_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_postfixOperatorTk_1675_);
if (v___x_1677_ == 0)
{
if (v_format_1676_ == 0)
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1678_ = lean_unsigned_to_nat(2u);
v___x_1679_ = lean_mk_empty_array_with_capacity(v___x_1678_);
v___x_1680_ = lean_array_push(v___x_1679_, v_operand_1674_);
v___x_1681_ = lean_array_push(v___x_1680_, v_postfixOperatorTk_1675_);
v___x_1682_ = l_Lean_Fmt_Layouts_atomic(v___x_1681_);
lean_dec_ref(v___x_1681_);
v___x_1683_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1682_);
return v___x_1683_;
}
else
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1684_ = lean_unsigned_to_nat(2u);
v___x_1685_ = lean_mk_empty_array_with_capacity(v___x_1684_);
v___x_1686_ = lean_array_push(v___x_1685_, v_operand_1674_);
v___x_1687_ = lean_array_push(v___x_1686_, v_postfixOperatorTk_1675_);
v___x_1688_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_1687_);
lean_dec_ref(v___x_1687_);
v___x_1689_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1688_);
return v___x_1689_;
}
}
else
{
lean_dec_ref(v_postfixOperatorTk_1675_);
return v_operand_1674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_postfixOperator___boxed(lean_object* v_operand_1690_, lean_object* v_postfixOperatorTk_1691_, lean_object* v_format_1692_){
_start:
{
uint8_t v_format_boxed_1693_; lean_object* v_res_1694_; 
v_format_boxed_1693_ = lean_unbox(v_format_1692_);
v_res_1694_ = l_Lean_Fmt_Layouts_postfixOperator(v_operand_1690_, v_postfixOperatorTk_1691_, v_format_boxed_1693_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl(lean_object* v_x_1695_){
_start:
{
lean_object* v___x_1696_; 
v___x_1696_ = lean_obj_tag_nat(v_x_1695_);
return v___x_1696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl___boxed(lean_object* v_x_1697_){
_start:
{
lean_object* v_res_1698_; 
v_res_1698_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorIdx___impl(v_x_1697_);
lean_dec_ref(v_x_1697_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(lean_object* v_t_1699_, lean_object* v_k_1700_){
_start:
{
if (lean_obj_tag(v_t_1699_) == 0)
{
uint8_t v_hardNestedFirstOperand_1701_; uint8_t v_trailingOperator_1702_; uint8_t v_spacing_1703_; uint8_t v_respectPseudoAlignment_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v_hardNestedFirstOperand_1701_ = lean_ctor_get_uint8(v_t_1699_, 0);
v_trailingOperator_1702_ = lean_ctor_get_uint8(v_t_1699_, 1);
v_spacing_1703_ = lean_ctor_get_uint8(v_t_1699_, 2);
v_respectPseudoAlignment_1704_ = lean_ctor_get_uint8(v_t_1699_, 3);
v___x_1705_ = lean_box(v_hardNestedFirstOperand_1701_);
v___x_1706_ = lean_box(v_trailingOperator_1702_);
v___x_1707_ = lean_box(v_spacing_1703_);
v___x_1708_ = lean_box(v_respectPseudoAlignment_1704_);
v___x_1709_ = lean_apply_4(v_k_1700_, v___x_1705_, v___x_1706_, v___x_1707_, v___x_1708_);
return v___x_1709_;
}
else
{
uint8_t v_hardNestedFirstOperand_1710_; uint8_t v_trailingOperator_1711_; uint8_t v_spacing_1712_; uint8_t v_alignedOperators_1713_; uint8_t v_separateFinalOperand_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v_hardNestedFirstOperand_1710_ = lean_ctor_get_uint8(v_t_1699_, 0);
v_trailingOperator_1711_ = lean_ctor_get_uint8(v_t_1699_, 1);
v_spacing_1712_ = lean_ctor_get_uint8(v_t_1699_, 2);
v_alignedOperators_1713_ = lean_ctor_get_uint8(v_t_1699_, 3);
v_separateFinalOperand_1714_ = lean_ctor_get_uint8(v_t_1699_, 4);
v___x_1715_ = lean_box(v_hardNestedFirstOperand_1710_);
v___x_1716_ = lean_box(v_trailingOperator_1711_);
v___x_1717_ = lean_box(v_spacing_1712_);
v___x_1718_ = lean_box(v_alignedOperators_1713_);
v___x_1719_ = lean_box(v_separateFinalOperand_1714_);
v___x_1720_ = lean_apply_5(v_k_1700_, v___x_1715_, v___x_1716_, v___x_1717_, v___x_1718_, v___x_1719_);
return v___x_1720_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg___boxed(lean_object* v_t_1721_, lean_object* v_k_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1721_, v_k_1722_);
lean_dec_ref(v_t_1721_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim(lean_object* v_motive_1724_, lean_object* v_ctorIdx_1725_, lean_object* v_t_1726_, lean_object* v_h_1727_, lean_object* v_k_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1726_, v_k_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___boxed(lean_object* v_motive_1730_, lean_object* v_ctorIdx_1731_, lean_object* v_t_1732_, lean_object* v_h_1733_, lean_object* v_k_1734_){
_start:
{
lean_object* v_res_1735_; 
v_res_1735_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim(v_motive_1730_, v_ctorIdx_1731_, v_t_1732_, v_h_1733_, v_k_1734_);
lean_dec_ref(v_t_1732_);
lean_dec(v_ctorIdx_1731_);
return v_res_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg(lean_object* v_t_1736_, lean_object* v_dense_1737_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1736_, v_dense_1737_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg___boxed(lean_object* v_t_1739_, lean_object* v_dense_1740_){
_start:
{
lean_object* v_res_1741_; 
v_res_1741_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___redArg(v_t_1739_, v_dense_1740_);
lean_dec_ref(v_t_1739_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim(lean_object* v_motive_1742_, lean_object* v_t_1743_, lean_object* v_h_1744_, lean_object* v_dense_1745_){
_start:
{
lean_object* v___x_1746_; 
v___x_1746_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1743_, v_dense_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim___boxed(lean_object* v_motive_1747_, lean_object* v_t_1748_, lean_object* v_h_1749_, lean_object* v_dense_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_dense_elim(v_motive_1747_, v_t_1748_, v_h_1749_, v_dense_1750_);
lean_dec_ref(v_t_1748_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg(lean_object* v_t_1752_, lean_object* v_sparse_1753_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1752_, v_sparse_1753_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg___boxed(lean_object* v_t_1755_, lean_object* v_sparse_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___redArg(v_t_1755_, v_sparse_1756_);
lean_dec_ref(v_t_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim(lean_object* v_motive_1758_, lean_object* v_t_1759_, lean_object* v_h_1760_, lean_object* v_sparse_1761_){
_start:
{
lean_object* v___x_1762_; 
v___x_1762_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_ctorElim___redArg(v_t_1759_, v_sparse_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim___boxed(lean_object* v_motive_1763_, lean_object* v_t_1764_, lean_object* v_h_1765_, lean_object* v_sparse_1766_){
_start:
{
lean_object* v_res_1767_; 
v_res_1767_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_sparse_elim(v_motive_1763_, v_t_1764_, v_h_1765_, v_sparse_1766_);
lean_dec_ref(v_t_1764_);
return v_res_1767_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand(lean_object* v_x_1768_){
_start:
{
uint8_t v_hardNestedFirstOperand_1769_; 
v_hardNestedFirstOperand_1769_ = lean_ctor_get_uint8(v_x_1768_, 0);
return v_hardNestedFirstOperand_1769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand___boxed(lean_object* v_x_1770_){
_start:
{
uint8_t v_res_1771_; lean_object* v_r_1772_; 
v_res_1771_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_hardNestedFirstOperand(v_x_1770_);
lean_dec_ref(v_x_1770_);
v_r_1772_ = lean_box(v_res_1771_);
return v_r_1772_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator(lean_object* v_x_1773_){
_start:
{
uint8_t v_trailingOperator_1774_; 
v_trailingOperator_1774_ = lean_ctor_get_uint8(v_x_1773_, 1);
return v_trailingOperator_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator___boxed(lean_object* v_x_1775_){
_start:
{
uint8_t v_res_1776_; lean_object* v_r_1777_; 
v_res_1776_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_trailingOperator(v_x_1775_);
lean_dec_ref(v_x_1775_);
v_r_1777_ = lean_box(v_res_1776_);
return v_r_1777_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing(lean_object* v_x_1778_){
_start:
{
uint8_t v_spacing_1779_; 
v_spacing_1779_ = lean_ctor_get_uint8(v_x_1778_, 2);
return v_spacing_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing___boxed(lean_object* v_x_1780_){
_start:
{
uint8_t v_res_1781_; lean_object* v_r_1782_; 
v_res_1781_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_spacing(v_x_1780_);
lean_dec_ref(v_x_1780_);
v_r_1782_ = lean_box(v_res_1781_);
return v_r_1782_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(lean_object* v_x_1783_){
_start:
{
if (lean_obj_tag(v_x_1783_) == 0)
{
uint8_t v___x_1784_; 
v___x_1784_ = 0;
return v___x_1784_;
}
else
{
uint8_t v_trailingOperator_1785_; 
v_trailingOperator_1785_ = lean_ctor_get_uint8(v_x_1783_, 1);
if (v_trailingOperator_1785_ == 0)
{
uint8_t v_alignedOperators_1786_; 
v_alignedOperators_1786_ = lean_ctor_get_uint8(v_x_1783_, 3);
return v_alignedOperators_1786_;
}
else
{
uint8_t v___x_1787_; 
v___x_1787_ = 0;
return v___x_1787_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators___boxed(lean_object* v_x_1788_){
_start:
{
uint8_t v_res_1789_; lean_object* v_r_1790_; 
v_res_1789_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(v_x_1788_);
lean_dec_ref(v_x_1788_);
v_r_1790_ = lean_box(v_res_1789_);
return v_r_1790_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(lean_object* v_x_1791_){
_start:
{
if (lean_obj_tag(v_x_1791_) == 0)
{
uint8_t v___x_1792_; 
v___x_1792_ = 0;
return v___x_1792_;
}
else
{
uint8_t v_trailingOperator_1793_; 
v_trailingOperator_1793_ = lean_ctor_get_uint8(v_x_1791_, 1);
if (v_trailingOperator_1793_ == 0)
{
uint8_t v_separateFinalOperand_1794_; 
v_separateFinalOperand_1794_ = lean_ctor_get_uint8(v_x_1791_, 4);
return v_separateFinalOperand_1794_;
}
else
{
uint8_t v___x_1795_; 
v___x_1795_ = 0;
return v___x_1795_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand___boxed(lean_object* v_x_1796_){
_start:
{
uint8_t v_res_1797_; lean_object* v_r_1798_; 
v_res_1797_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(v_x_1796_);
lean_dec_ref(v_x_1796_);
v_r_1798_ = lean_box(v_res_1797_);
return v_r_1798_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(lean_object* v_x_1799_){
_start:
{
if (lean_obj_tag(v_x_1799_) == 0)
{
uint8_t v_respectPseudoAlignment_1800_; 
v_respectPseudoAlignment_1800_ = lean_ctor_get_uint8(v_x_1799_, 3);
return v_respectPseudoAlignment_1800_;
}
else
{
uint8_t v___x_1801_; 
v___x_1801_ = 1;
return v___x_1801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment___boxed(lean_object* v_x_1802_){
_start:
{
uint8_t v_res_1803_; lean_object* v_r_1804_; 
v_res_1803_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(v_x_1802_);
lean_dec_ref(v_x_1802_);
v_r_1804_ = lean_box(v_res_1803_);
return v_r_1804_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_permitDenseLayout(lean_object* v_doc_1805_, uint8_t v_respectPseudoAlignment_1806_){
_start:
{
lean_object* v_pseudoAligned_x3f_1811_; 
lean_inc_ref(v_doc_1805_);
v_pseudoAligned_x3f_1811_ = l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(v_doc_1805_);
if (v_respectPseudoAlignment_1806_ == 0)
{
if (lean_obj_tag(v_pseudoAligned_x3f_1811_) == 0)
{
goto v___jp_1807_;
}
else
{
lean_object* v_val_1812_; uint8_t v___x_1813_; 
v_val_1812_ = lean_ctor_get(v_pseudoAligned_x3f_1811_, 0);
lean_inc(v_val_1812_);
lean_dec_ref_known(v_pseudoAligned_x3f_1811_, 1);
v___x_1813_ = lean_unbox(v_val_1812_);
lean_dec(v_val_1812_);
if (v___x_1813_ == 0)
{
goto v___jp_1807_;
}
else
{
lean_dec_ref(v_doc_1805_);
return v_respectPseudoAlignment_1806_;
}
}
}
else
{
if (lean_obj_tag(v_pseudoAligned_x3f_1811_) == 0)
{
lean_object* v_doc_1814_; uint8_t v___x_1815_; 
v_doc_1814_ = lean_ctor_get(v_doc_1805_, 0);
lean_inc(v_doc_1814_);
lean_dec_ref(v_doc_1805_);
v___x_1815_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_1814_);
if (v___x_1815_ == 0)
{
return v_respectPseudoAlignment_1806_;
}
else
{
uint8_t v___x_1816_; 
v___x_1816_ = 0;
return v___x_1816_;
}
}
else
{
uint8_t v___x_1817_; 
lean_dec_ref_known(v_pseudoAligned_x3f_1811_, 1);
lean_dec_ref(v_doc_1805_);
v___x_1817_ = 0;
return v___x_1817_;
}
}
v___jp_1807_:
{
lean_object* v_doc_1808_; uint8_t v___x_1809_; 
v_doc_1808_ = lean_ctor_get(v_doc_1805_, 0);
lean_inc(v_doc_1808_);
lean_dec_ref(v_doc_1805_);
v___x_1809_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_1808_);
if (v___x_1809_ == 0)
{
uint8_t v___x_1810_; 
v___x_1810_ = 1;
return v___x_1810_;
}
else
{
return v_respectPseudoAlignment_1806_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_permitDenseLayout___boxed(lean_object* v_doc_1818_, lean_object* v_respectPseudoAlignment_1819_){
_start:
{
uint8_t v_respectPseudoAlignment_boxed_1820_; uint8_t v_res_1821_; lean_object* v_r_1822_; 
v_respectPseudoAlignment_boxed_1820_ = lean_unbox(v_respectPseudoAlignment_1819_);
v_res_1821_ = l_Lean_Fmt_Layouts_permitDenseLayout(v_doc_1818_, v_respectPseudoAlignment_boxed_1820_);
v_r_1822_ = lean_box(v_res_1821_);
return v_r_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(lean_object* v_wrap_1823_, lean_object* v_d_1824_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v_doc_1827_; 
v___x_1825_ = l_Lean_Fmt_TaggedDoc_untagged(v_d_1824_);
v___x_1826_ = lean_apply_1(v_wrap_1823_, v___x_1825_);
v_doc_1827_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_doc_1827_);
lean_dec_ref(v___x_1826_);
return v_doc_1827_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_1828_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1829_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__0);
v___x_1830_ = lean_unsigned_to_nat(2u);
v___x_1831_ = lean_mk_empty_array_with_capacity(v___x_1830_);
v___x_1832_ = lean_array_push(v___x_1831_, v___x_1829_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(lean_object* v_wrap_1833_, lean_object* v___y_1834_, lean_object* v_as_1835_, size_t v_sz_1836_, size_t v_i_1837_, lean_object* v_b_1838_){
_start:
{
uint8_t v___x_1839_; 
v___x_1839_ = lean_usize_dec_lt(v_i_1837_, v_sz_1836_);
if (v___x_1839_ == 0)
{
lean_dec(v___y_1834_);
lean_dec_ref(v_wrap_1833_);
return v_b_1838_;
}
else
{
lean_object* v_fst_1840_; lean_object* v_snd_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1878_; 
v_fst_1840_ = lean_ctor_get(v_b_1838_, 0);
v_snd_1841_ = lean_ctor_get(v_b_1838_, 1);
v_isSharedCheck_1878_ = !lean_is_exclusive(v_b_1838_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1843_ = v_b_1838_;
v_isShared_1844_ = v_isSharedCheck_1878_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_snd_1841_);
lean_inc(v_fst_1840_);
lean_dec(v_b_1838_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1878_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v_a_1845_; lean_object* v_doc_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1873_; 
v_a_1845_ = lean_array_uget_borrowed(v_as_1835_, v_i_1837_);
v_doc_1846_ = lean_ctor_get(v_a_1845_, 0);
v___x_1847_ = lean_unsigned_to_nat(2u);
v___x_1848_ = lean_mk_empty_array_with_capacity(v___x_1847_);
v___x_1849_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___closed__1);
v___x_1850_ = lean_array_push(v___x_1849_, v_snd_1841_);
v___x_1851_ = l_Lean_Fmt_Doc_join___redArg(v___x_1850_);
lean_inc_ref_n(v_wrap_1833_, 2);
v___x_1852_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(v_wrap_1833_, v___x_1851_);
lean_inc_n(v_doc_1846_, 2);
v___x_1853_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_doc_1846_);
lean_inc(v___y_1834_);
lean_inc_ref_n(v___x_1848_, 4);
v___x_1854_ = lean_array_push(v___x_1848_, v___y_1834_);
v___x_1855_ = lean_array_push(v___x_1854_, v_fst_1840_);
v___x_1856_ = l_Lean_Fmt_Doc_join___redArg(v___x_1855_);
v___x_1857_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___lam__0(v_wrap_1833_, v___x_1856_);
v___x_1858_ = lean_array_push(v___x_1848_, v___x_1853_);
lean_inc_ref(v___x_1858_);
v___x_1859_ = lean_array_push(v___x_1858_, v___x_1857_);
v___x_1860_ = l_Lean_Fmt_Doc_join___redArg(v___x_1859_);
lean_inc(v___x_1852_);
v___x_1861_ = lean_array_push(v___x_1858_, v___x_1852_);
v___x_1862_ = l_Lean_Fmt_Doc_join___redArg(v___x_1861_);
v___x_1863_ = lean_array_push(v___x_1848_, v___x_1860_);
v___x_1864_ = lean_array_push(v___x_1863_, v___x_1862_);
v___x_1865_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_1864_);
v___x_1866_ = lean_array_push(v___x_1848_, v_doc_1846_);
v___x_1867_ = lean_array_push(v___x_1866_, v___x_1852_);
v___x_1868_ = l_Lean_Fmt_Doc_join___redArg(v___x_1867_);
lean_inc(v___x_1865_);
v___x_1869_ = lean_array_push(v___x_1848_, v___x_1865_);
v___x_1870_ = lean_array_push(v___x_1869_, v___x_1868_);
v___x_1871_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_1870_);
if (v_isShared_1844_ == 0)
{
lean_ctor_set(v___x_1843_, 1, v___x_1871_);
lean_ctor_set(v___x_1843_, 0, v___x_1865_);
v___x_1873_ = v___x_1843_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v___x_1871_);
v___x_1873_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
size_t v___x_1874_; size_t v___x_1875_; 
v___x_1874_ = ((size_t)1ULL);
v___x_1875_ = lean_usize_add(v_i_1837_, v___x_1874_);
v_i_1837_ = v___x_1875_;
v_b_1838_ = v___x_1873_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0___boxed(lean_object* v_wrap_1879_, lean_object* v___y_1880_, lean_object* v_as_1881_, lean_object* v_sz_1882_, lean_object* v_i_1883_, lean_object* v_b_1884_){
_start:
{
size_t v_sz_boxed_1885_; size_t v_i_boxed_1886_; lean_object* v_res_1887_; 
v_sz_boxed_1885_ = lean_unbox_usize(v_sz_1882_);
lean_dec(v_sz_1882_);
v_i_boxed_1886_ = lean_unbox_usize(v_i_1883_);
lean_dec(v_i_1883_);
v_res_1887_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(v_wrap_1879_, v___y_1880_, v_as_1881_, v_sz_boxed_1885_, v_i_boxed_1886_, v_b_1884_);
lean_dec_ref(v_as_1881_);
return v_res_1887_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0(void){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = l_Lean_Fmt_Doc_empty___redArg();
return v___x_1888_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__1));
v___x_1891_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(lean_object* v_format_1892_, lean_object* v_docs_1893_, lean_object* v_wrap_1894_){
_start:
{
lean_object* v___x_1895_; lean_object* v___y_1897_; uint8_t v___y_1919_; lean_object* v___x_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1895_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_1922_ = lean_array_get_size(v_docs_1893_);
v___x_1923_ = lean_unsigned_to_nat(1u);
v___x_1924_ = lean_nat_dec_eq(v___x_1922_, v___x_1923_);
if (v___x_1924_ == 0)
{
uint8_t v_spacing_1925_; 
v_spacing_1925_ = lean_ctor_get_uint8(v_format_1892_, 2);
v___y_1919_ = v_spacing_1925_;
goto v___jp_1918_;
}
else
{
lean_object* v___x_1926_; lean_object* v___x_1927_; 
lean_dec_ref(v_wrap_1894_);
v___x_1926_ = lean_unsigned_to_nat(0u);
v___x_1927_ = lean_array_get(v___x_1895_, v_docs_1893_, v___x_1926_);
lean_dec_ref(v_docs_1893_);
return v___x_1927_;
}
v___jp_1896_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v_doc_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1916_; 
v___x_1898_ = lean_array_get_size(v_docs_1893_);
v___x_1899_ = lean_unsigned_to_nat(1u);
v___x_1900_ = lean_nat_sub(v___x_1898_, v___x_1899_);
v___x_1901_ = lean_array_get(v___x_1895_, v_docs_1893_, v___x_1900_);
lean_dec(v___x_1900_);
v_doc_1902_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1916_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1916_ == 0)
{
lean_object* v_unused_1917_; 
v_unused_1917_ = lean_ctor_get(v___x_1901_, 1);
lean_dec(v_unused_1917_);
v___x_1904_ = v___x_1901_;
v_isShared_1905_ = v_isSharedCheck_1916_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_doc_1902_);
lean_dec(v___x_1901_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1916_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1909_; 
v___x_1906_ = lean_array_pop(v_docs_1893_);
v___x_1907_ = l_Array_reverse___redArg(v___x_1906_);
lean_inc(v_doc_1902_);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 1, v_doc_1902_);
v___x_1909_ = v___x_1904_;
goto v_reusejp_1908_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_doc_1902_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_doc_1902_);
v___x_1909_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1908_;
}
v_reusejp_1908_:
{
size_t v_sz_1910_; size_t v___x_1911_; lean_object* v___x_1912_; lean_object* v_snd_1913_; lean_object* v___x_1914_; 
v_sz_1910_ = lean_array_size(v___x_1907_);
v___x_1911_ = ((size_t)0ULL);
lean_inc(v___y_1897_);
v___x_1912_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline_spec__0(v_wrap_1894_, v___y_1897_, v___x_1907_, v_sz_1910_, v___x_1911_, v___x_1909_);
lean_dec_ref(v___x_1907_);
v_snd_1913_ = lean_ctor_get(v___x_1912_, 1);
lean_inc(v_snd_1913_);
lean_dec_ref(v___x_1912_);
v___x_1914_ = l_Lean_Fmt_TaggedDoc_untagged(v_snd_1913_);
return v___x_1914_;
}
}
}
v___jp_1918_:
{
if (v___y_1919_ == 0)
{
lean_object* v___x_1920_; 
v___x_1920_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__0);
v___y_1897_ = v___x_1920_;
goto v___jp_1896_;
}
else
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___closed__2);
v___y_1897_ = v___x_1921_;
goto v___jp_1896_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline___boxed(lean_object* v_format_1928_, lean_object* v_docs_1929_, lean_object* v_wrap_1930_){
_start:
{
lean_object* v_res_1931_; 
v_res_1931_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(v_format_1928_, v_docs_1929_, v_wrap_1930_);
lean_dec_ref(v_format_1928_);
return v_res_1931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(lean_object* v_format_1932_, lean_object* v_docs_1933_){
_start:
{
uint8_t v___y_1935_; uint8_t v_spacing_1938_; 
v_spacing_1938_ = lean_ctor_get_uint8(v_format_1932_, 2);
v___y_1935_ = v_spacing_1938_;
goto v___jp_1934_;
v___jp_1934_:
{
if (v___y_1935_ == 0)
{
lean_object* v___x_1936_; 
v___x_1936_ = l_Lean_Fmt_Layouts_atomic(v_docs_1933_);
return v___x_1936_;
}
else
{
lean_object* v___x_1937_; 
v___x_1937_ = l_Lean_Fmt_Layouts_spacedAtomic(v_docs_1933_);
return v___x_1937_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat___boxed(lean_object* v_format_1939_, lean_object* v_docs_1940_){
_start:
{
lean_object* v_res_1941_; 
v_res_1941_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_1939_, v_docs_1940_);
lean_dec_ref(v_docs_1940_);
lean_dec_ref(v_format_1939_);
return v_res_1941_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(lean_object* v_msg_1942_){
_start:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1943_ = l_Lean_Fmt_TaggedDoc_instInhabitedSticky_default;
v___x_1944_ = lean_panic_fn_borrowed(v___x_1943_, v_msg_1942_);
return v___x_1944_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(uint8_t v_a_1945_, lean_object* v_as_1946_, size_t v_i_1947_, size_t v_stop_1948_){
_start:
{
uint8_t v___x_1949_; 
v___x_1949_ = lean_usize_dec_eq(v_i_1947_, v_stop_1948_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; uint8_t v___x_1951_; uint8_t v___x_1952_; 
v___x_1950_ = lean_array_uget_borrowed(v_as_1946_, v_i_1947_);
v___x_1951_ = lean_unbox(v___x_1950_);
v___x_1952_ = l_Lean_Fmt_TaggedDoc_instBEqStickynessKind_beq(v_a_1945_, v___x_1951_);
if (v___x_1952_ == 0)
{
size_t v___x_1953_; size_t v___x_1954_; 
v___x_1953_ = ((size_t)1ULL);
v___x_1954_ = lean_usize_add(v_i_1947_, v___x_1953_);
v_i_1947_ = v___x_1954_;
goto _start;
}
else
{
return v___x_1952_;
}
}
else
{
uint8_t v___x_1956_; 
v___x_1956_ = 0;
return v___x_1956_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0___boxed(lean_object* v_a_1957_, lean_object* v_as_1958_, lean_object* v_i_1959_, lean_object* v_stop_1960_){
_start:
{
uint8_t v_a_boxed_1961_; size_t v_i_boxed_1962_; size_t v_stop_boxed_1963_; uint8_t v_res_1964_; lean_object* v_r_1965_; 
v_a_boxed_1961_ = lean_unbox(v_a_1957_);
v_i_boxed_1962_ = lean_unbox_usize(v_i_1959_);
lean_dec(v_i_1959_);
v_stop_boxed_1963_ = lean_unbox_usize(v_stop_1960_);
lean_dec(v_stop_1960_);
v_res_1964_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(v_a_boxed_1961_, v_as_1958_, v_i_boxed_1962_, v_stop_boxed_1963_);
lean_dec_ref(v_as_1958_);
v_r_1965_ = lean_box(v_res_1964_);
return v_r_1965_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(lean_object* v_as_1966_, uint8_t v_a_1967_){
_start:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1968_ = lean_unsigned_to_nat(0u);
v___x_1969_ = lean_array_get_size(v_as_1966_);
v___x_1970_ = lean_nat_dec_lt(v___x_1968_, v___x_1969_);
if (v___x_1970_ == 0)
{
return v___x_1970_;
}
else
{
size_t v___x_1971_; size_t v___x_1972_; uint8_t v___x_1973_; 
v___x_1971_ = ((size_t)0ULL);
v___x_1972_ = lean_usize_of_nat(v___x_1969_);
v___x_1973_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0_spec__0(v_a_1967_, v_as_1966_, v___x_1971_, v___x_1972_);
return v___x_1973_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0___boxed(lean_object* v_as_1974_, lean_object* v_a_1975_){
_start:
{
uint8_t v_a_boxed_1976_; uint8_t v_res_1977_; lean_object* v_r_1978_; 
v_a_boxed_1976_ = lean_unbox(v_a_1975_);
v_res_1977_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(v_as_1974_, v_a_boxed_1976_);
lean_dec_ref(v_as_1974_);
v_r_1978_ = lean_box(v_res_1977_);
return v_r_1978_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4(void){
_start:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1983_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__3));
v___x_1984_ = lean_unsigned_to_nat(14u);
v___x_1985_ = lean_unsigned_to_nat(22u);
v___x_1986_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__2));
v___x_1987_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__1));
v___x_1988_ = l_mkPanicMessageWithDecl(v___x_1987_, v___x_1986_, v___x_1985_, v___x_1984_, v___x_1983_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(lean_object* v_format_1989_, lean_object* v_doc_1990_, lean_object* v_lastOperand_1991_, uint8_t v_isTailless_1992_, lean_object* v_combinedChain_1993_, lean_object* v_eligibleKinds_1994_){
_start:
{
uint8_t v___y_1996_; lean_object* v___y_1997_; lean_object* v___y_1998_; uint8_t v___y_2005_; lean_object* v___y_2006_; uint8_t v___y_2024_; uint8_t v_trailingOperator_2037_; 
v_trailingOperator_2037_ = lean_ctor_get_uint8(v_format_1989_, 1);
v___y_2024_ = v_trailingOperator_2037_;
goto v___jp_2023_;
v___jp_1995_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v___x_1999_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_2000_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrappingLastInline(v_format_1989_, v___y_1998_, v___x_1999_);
v___x_2001_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v___y_1997_, v___y_1996_);
lean_dec_ref(v___y_1997_);
v___x_2002_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_doc_1990_, v___x_2000_, v___x_2001_);
lean_dec(v___x_2001_);
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
return v___x_2003_;
}
v___jp_2004_:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; uint8_t v___x_2012_; 
lean_inc_ref(v_combinedChain_1993_);
v___x_2007_ = lean_array_pop(v_combinedChain_1993_);
v___x_2008_ = lean_array_get_size(v_combinedChain_1993_);
lean_dec_ref(v_combinedChain_1993_);
v___x_2009_ = lean_unsigned_to_nat(2u);
v___x_2010_ = lean_nat_sub(v___x_2008_, v___x_2009_);
v___x_2011_ = lean_array_get_size(v___x_2007_);
v___x_2012_ = lean_nat_dec_lt(v___x_2010_, v___x_2011_);
if (v___x_2012_ == 0)
{
lean_dec(v___x_2010_);
v___y_1996_ = v___y_2005_;
v___y_1997_ = v___y_2006_;
v___y_1998_ = v___x_2007_;
goto v___jp_1995_;
}
else
{
lean_object* v_stickyVariant_2013_; lean_object* v_v_2014_; lean_object* v___x_2015_; lean_object* v_xs_x27_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v_stickyVariant_2013_ = lean_ctor_get(v___y_2006_, 0);
v_v_2014_ = lean_array_fget(v___x_2007_, v___x_2010_);
v___x_2015_ = lean_box(0);
v_xs_x27_2016_ = lean_array_fset(v___x_2007_, v___x_2010_, v___x_2015_);
v___x_2017_ = l_Lean_Fmt_TaggedDoc_flattened(v_v_2014_);
v___x_2018_ = lean_mk_empty_array_with_capacity(v___x_2009_);
v___x_2019_ = lean_array_push(v___x_2018_, v___x_2017_);
lean_inc_ref(v_stickyVariant_2013_);
v___x_2020_ = lean_array_push(v___x_2019_, v_stickyVariant_2013_);
v___x_2021_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_1989_, v___x_2020_);
lean_dec_ref(v___x_2020_);
v___x_2022_ = lean_array_fset(v_xs_x27_2016_, v___x_2010_, v___x_2021_);
lean_dec(v___x_2010_);
v___y_1996_ = v___y_2005_;
v___y_1997_ = v___y_2006_;
v___y_1998_ = v___x_2022_;
goto v___jp_1995_;
}
}
v___jp_2023_:
{
if (v___y_2024_ == 0)
{
lean_object* v___x_2025_; 
lean_dec_ref(v_combinedChain_1993_);
lean_dec_ref(v_lastOperand_1991_);
lean_dec_ref(v_doc_1990_);
v___x_2025_ = lean_box(0);
return v___x_2025_;
}
else
{
if (v_isTailless_1992_ == 0)
{
lean_object* v___x_2026_; 
lean_inc_ref(v_lastOperand_1991_);
v___x_2026_ = l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(v_lastOperand_1991_);
if (lean_obj_tag(v___x_2026_) == 0)
{
lean_object* v___x_2027_; 
lean_dec_ref(v_combinedChain_1993_);
lean_dec_ref(v_lastOperand_1991_);
lean_dec_ref(v_doc_1990_);
v___x_2027_ = lean_box(0);
return v___x_2027_;
}
else
{
lean_object* v_val_2028_; uint8_t v___x_2029_; uint8_t v___x_2030_; 
v_val_2028_ = lean_ctor_get(v___x_2026_, 0);
lean_inc(v_val_2028_);
lean_dec_ref_known(v___x_2026_, 1);
v___x_2029_ = lean_unbox(v_val_2028_);
lean_dec(v_val_2028_);
v___x_2030_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(v_eligibleKinds_1994_, v___x_2029_);
if (v___x_2030_ == 0)
{
lean_object* v___x_2031_; 
lean_dec_ref(v_combinedChain_1993_);
lean_dec_ref(v_lastOperand_1991_);
lean_dec_ref(v_doc_1990_);
v___x_2031_ = lean_box(0);
return v___x_2031_;
}
else
{
lean_object* v___x_2032_; 
v___x_2032_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_lastOperand_1991_);
if (lean_obj_tag(v___x_2032_) == 0)
{
lean_object* v___x_2033_; lean_object* v___x_2034_; 
v___x_2033_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4);
v___x_2034_ = l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(v___x_2033_);
v___y_2005_ = v___x_2030_;
v___y_2006_ = v___x_2034_;
goto v___jp_2004_;
}
else
{
lean_object* v_val_2035_; 
v_val_2035_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_val_2035_);
lean_dec_ref_known(v___x_2032_, 1);
v___y_2005_ = v___x_2030_;
v___y_2006_ = v_val_2035_;
goto v___jp_2004_;
}
}
}
}
else
{
lean_object* v___x_2036_; 
lean_dec_ref(v_combinedChain_1993_);
lean_dec_ref(v_lastOperand_1991_);
lean_dec_ref(v_doc_1990_);
v___x_2036_ = lean_box(0);
return v___x_2036_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___boxed(lean_object* v_format_2038_, lean_object* v_doc_2039_, lean_object* v_lastOperand_2040_, lean_object* v_isTailless_2041_, lean_object* v_combinedChain_2042_, lean_object* v_eligibleKinds_2043_){
_start:
{
uint8_t v_isTailless_boxed_2044_; lean_object* v_res_2045_; 
v_isTailless_boxed_2044_ = lean_unbox(v_isTailless_2041_);
v_res_2045_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(v_format_2038_, v_doc_2039_, v_lastOperand_2040_, v_isTailless_boxed_2044_, v_combinedChain_2042_, v_eligibleKinds_2043_);
lean_dec_ref(v_eligibleKinds_2043_);
lean_dec_ref(v_format_2038_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(lean_object* v_format_2046_, lean_object* v_doc_2047_, lean_object* v_lastOperand_2048_, uint8_t v_isTailless_2049_, lean_object* v_combinedChain_2050_){
_start:
{
if (lean_obj_tag(v_format_2046_) == 0)
{
if (v_isTailless_2049_ == 0)
{
uint8_t v_trailingOperator_2051_; lean_object* v___x_2052_; 
v_trailingOperator_2051_ = lean_ctor_get_uint8(v_format_2046_, 1);
v___x_2052_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
if (v_trailingOperator_2051_ == 0)
{
lean_object* v___x_2071_; lean_object* v___x_2072_; uint8_t v___x_2073_; 
v___x_2071_ = lean_array_get_size(v_combinedChain_2050_);
v___x_2072_ = lean_unsigned_to_nat(2u);
v___x_2073_ = lean_nat_dec_eq(v___x_2071_, v___x_2072_);
if (v___x_2073_ == 0)
{
lean_object* v___x_2074_; 
lean_dec_ref(v_combinedChain_2050_);
lean_dec_ref(v_lastOperand_2048_);
lean_dec_ref(v_doc_2047_);
v___x_2074_ = lean_box(0);
return v___x_2074_;
}
else
{
goto v___jp_2053_;
}
}
else
{
goto v___jp_2053_;
}
v___jp_2053_:
{
uint8_t v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_respectPseudoAlignment(v_format_2046_);
v___x_2055_ = l_Lean_Fmt_Layouts_permitDenseLayout(v_lastOperand_2048_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; 
lean_dec_ref(v_combinedChain_2050_);
lean_dec_ref(v_doc_2047_);
v___x_2056_ = lean_box(0);
return v___x_2056_;
}
else
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; 
lean_inc_ref(v_combinedChain_2050_);
v___x_2057_ = lean_array_pop(v_combinedChain_2050_);
v___x_2058_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2046_, v___x_2057_);
lean_dec_ref(v___x_2057_);
v___x_2059_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_2058_);
v___x_2060_ = lean_array_get_size(v_combinedChain_2050_);
v___x_2061_ = lean_unsigned_to_nat(1u);
v___x_2062_ = lean_nat_sub(v___x_2060_, v___x_2061_);
v___x_2063_ = lean_array_get(v___x_2052_, v_combinedChain_2050_, v___x_2062_);
lean_dec(v___x_2062_);
lean_dec_ref(v_combinedChain_2050_);
v___x_2064_ = lean_unsigned_to_nat(2u);
v___x_2065_ = lean_mk_empty_array_with_capacity(v___x_2064_);
v___x_2066_ = lean_array_push(v___x_2065_, v___x_2059_);
v___x_2067_ = lean_array_push(v___x_2066_, v___x_2063_);
v___x_2068_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2046_, v___x_2067_);
lean_dec_ref(v___x_2067_);
v___x_2069_ = l_Lean_Fmt_TaggedDoc_fallbackOnHeight(v_doc_2047_, v___x_2068_);
v___x_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
return v___x_2070_;
}
}
}
else
{
lean_object* v___x_2075_; 
lean_dec_ref(v_combinedChain_2050_);
lean_dec_ref(v_lastOperand_2048_);
lean_dec_ref(v_doc_2047_);
v___x_2075_ = lean_box(0);
return v___x_2075_;
}
}
else
{
lean_object* v___x_2076_; 
lean_dec_ref(v_combinedChain_2050_);
lean_dec_ref(v_lastOperand_2048_);
lean_dec_ref(v_doc_2047_);
v___x_2076_ = lean_box(0);
return v___x_2076_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f___boxed(lean_object* v_format_2077_, lean_object* v_doc_2078_, lean_object* v_lastOperand_2079_, lean_object* v_isTailless_2080_, lean_object* v_combinedChain_2081_){
_start:
{
uint8_t v_isTailless_boxed_2082_; lean_object* v_res_2083_; 
v_isTailless_boxed_2082_ = lean_unbox(v_isTailless_2080_);
v_res_2083_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(v_format_2077_, v_doc_2078_, v_lastOperand_2079_, v_isTailless_boxed_2082_, v_combinedChain_2081_);
lean_dec_ref(v_format_2077_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(lean_object* v_snd_2084_, lean_object* v___x_2085_, lean_object* v_____r_2086_, lean_object* v_normalized_2087_){
_start:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; 
v___x_2088_ = lean_nat_add(v_snd_2084_, v___x_2085_);
v___x_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2089_, 0, v_normalized_2087_);
lean_ctor_set(v___x_2089_, 1, v___x_2088_);
v___x_2090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
return v___x_2090_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0___boxed(lean_object* v_snd_2091_, lean_object* v___x_2092_, lean_object* v_____r_2093_, lean_object* v_normalized_2094_){
_start:
{
lean_object* v_res_2095_; 
v_res_2095_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2091_, v___x_2092_, v_____r_2093_, v_normalized_2094_);
lean_dec(v___x_2092_);
lean_dec(v_snd_2091_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(lean_object* v___x_2096_, lean_object* v_chain_2097_, lean_object* v_a_2098_){
_start:
{
lean_object* v___y_2100_; lean_object* v_fst_2104_; lean_object* v_snd_2105_; lean_object* v___x_2107_; uint8_t v_isShared_2108_; uint8_t v_isSharedCheck_2132_; 
v_fst_2104_ = lean_ctor_get(v_a_2098_, 0);
v_snd_2105_ = lean_ctor_get(v_a_2098_, 1);
v_isSharedCheck_2132_ = !lean_is_exclusive(v_a_2098_);
if (v_isSharedCheck_2132_ == 0)
{
v___x_2107_ = v_a_2098_;
v_isShared_2108_ = v_isSharedCheck_2132_;
goto v_resetjp_2106_;
}
else
{
lean_inc(v_snd_2105_);
lean_inc(v_fst_2104_);
lean_dec(v_a_2098_);
v___x_2107_ = lean_box(0);
v_isShared_2108_ = v_isSharedCheck_2132_;
goto v_resetjp_2106_;
}
v___jp_2099_:
{
if (lean_obj_tag(v___y_2100_) == 0)
{
lean_object* v_a_2101_; 
v_a_2101_ = lean_ctor_get(v___y_2100_, 0);
lean_inc(v_a_2101_);
lean_dec_ref_known(v___y_2100_, 1);
return v_a_2101_;
}
else
{
lean_object* v_a_2102_; 
v_a_2102_ = lean_ctor_get(v___y_2100_, 0);
lean_inc(v_a_2102_);
lean_dec_ref_known(v___y_2100_, 1);
v_a_2098_ = v_a_2102_;
goto _start;
}
}
v_resetjp_2106_:
{
uint8_t v___x_2109_; 
v___x_2109_ = lean_nat_dec_lt(v_snd_2105_, v___x_2096_);
if (v___x_2109_ == 0)
{
lean_object* v___x_2111_; 
if (v_isShared_2108_ == 0)
{
v___x_2111_ = v___x_2107_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v_fst_2104_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v_snd_2105_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
else
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; 
v___x_2113_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2114_ = lean_array_get_borrowed(v___x_2113_, v_chain_2097_, v_snd_2105_);
v___x_2115_ = lean_unsigned_to_nat(1u);
v___x_2116_ = lean_nat_add(v_snd_2105_, v___x_2115_);
v___x_2117_ = lean_array_get_size(v_chain_2097_);
v___x_2118_ = lean_nat_dec_lt(v___x_2116_, v___x_2117_);
if (v___x_2118_ == 0)
{
lean_object* v___x_2119_; lean_object* v___x_2121_; 
lean_dec(v___x_2116_);
lean_inc(v___x_2114_);
v___x_2119_ = lean_array_push(v_fst_2104_, v___x_2114_);
if (v_isShared_2108_ == 0)
{
lean_ctor_set(v___x_2107_, 0, v___x_2119_);
v___x_2121_ = v___x_2107_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v___x_2119_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v_snd_2105_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; uint8_t v___x_2125_; 
lean_del_object(v___x_2107_);
v___x_2123_ = lean_unsigned_to_nat(2u);
v___x_2124_ = lean_array_fget_borrowed(v_chain_2097_, v___x_2116_);
lean_dec(v___x_2116_);
v___x_2125_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_2124_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
lean_inc(v___x_2114_);
v___x_2126_ = lean_array_push(v_fst_2104_, v___x_2114_);
lean_inc(v___x_2124_);
v___x_2127_ = lean_array_push(v___x_2126_, v___x_2124_);
v___x_2128_ = lean_box(0);
v___x_2129_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2105_, v___x_2123_, v___x_2128_, v___x_2127_);
lean_dec(v_snd_2105_);
v___y_2100_ = v___x_2129_;
goto v___jp_2099_;
}
else
{
lean_object* v___x_2130_; lean_object* v___x_2131_; 
v___x_2130_ = lean_box(0);
v___x_2131_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2105_, v___x_2123_, v___x_2130_, v_fst_2104_);
lean_dec(v_snd_2105_);
v___y_2100_ = v___x_2131_;
goto v___jp_2099_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg___boxed(lean_object* v___x_2133_, lean_object* v_chain_2134_, lean_object* v_a_2135_){
_start:
{
lean_object* v_res_2136_; 
v_res_2136_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(v___x_2133_, v_chain_2134_, v_a_2135_);
lean_dec_ref(v_chain_2134_);
lean_dec(v___x_2133_);
return v_res_2136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(lean_object* v___x_2137_, lean_object* v_chain_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v___y_2141_; lean_object* v_fst_2145_; lean_object* v_snd_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2173_; 
v_fst_2145_ = lean_ctor_get(v_a_2139_, 0);
v_snd_2146_ = lean_ctor_get(v_a_2139_, 1);
v_isSharedCheck_2173_ = !lean_is_exclusive(v_a_2139_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2148_ = v_a_2139_;
v_isShared_2149_ = v_isSharedCheck_2173_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_snd_2146_);
lean_inc(v_fst_2145_);
lean_dec(v_a_2139_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2173_;
goto v_resetjp_2147_;
}
v___jp_2140_:
{
if (lean_obj_tag(v___y_2141_) == 0)
{
lean_object* v_a_2142_; 
v_a_2142_ = lean_ctor_get(v___y_2141_, 0);
lean_inc(v_a_2142_);
lean_dec_ref_known(v___y_2141_, 1);
return v_a_2142_;
}
else
{
lean_object* v_a_2143_; 
v_a_2143_ = lean_ctor_get(v___y_2141_, 0);
lean_inc(v_a_2143_);
lean_dec_ref_known(v___y_2141_, 1);
v_a_2139_ = v_a_2143_;
goto _start;
}
}
v_resetjp_2147_:
{
uint8_t v___x_2150_; 
v___x_2150_ = lean_nat_dec_lt(v_snd_2146_, v___x_2137_);
if (v___x_2150_ == 0)
{
lean_object* v___x_2152_; 
if (v_isShared_2149_ == 0)
{
v___x_2152_ = v___x_2148_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v_fst_2145_);
lean_ctor_set(v_reuseFailAlloc_2153_, 1, v_snd_2146_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
else
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v___x_2154_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2155_ = lean_array_get_borrowed(v___x_2154_, v_chain_2138_, v_snd_2146_);
v___x_2156_ = lean_unsigned_to_nat(1u);
v___x_2157_ = lean_nat_add(v_snd_2146_, v___x_2156_);
v___x_2158_ = lean_array_get_size(v_chain_2138_);
v___x_2159_ = lean_nat_dec_lt(v___x_2157_, v___x_2158_);
if (v___x_2159_ == 0)
{
lean_object* v___x_2160_; lean_object* v___x_2162_; 
lean_dec(v___x_2157_);
lean_inc(v___x_2155_);
v___x_2160_ = lean_array_push(v_fst_2145_, v___x_2155_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 0, v___x_2160_);
v___x_2162_ = v___x_2148_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v___x_2160_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v_snd_2146_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
else
{
lean_object* v___x_2164_; uint8_t v___x_2165_; 
lean_del_object(v___x_2148_);
v___x_2164_ = lean_unsigned_to_nat(2u);
v___x_2165_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_2155_);
if (v___x_2165_ == 0)
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2166_ = lean_array_fget_borrowed(v_chain_2138_, v___x_2157_);
lean_dec(v___x_2157_);
lean_inc(v___x_2155_);
v___x_2167_ = lean_array_push(v_fst_2145_, v___x_2155_);
lean_inc(v___x_2166_);
v___x_2168_ = lean_array_push(v___x_2167_, v___x_2166_);
v___x_2169_ = lean_box(0);
v___x_2170_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2146_, v___x_2164_, v___x_2169_, v___x_2168_);
lean_dec(v_snd_2146_);
v___y_2141_ = v___x_2170_;
goto v___jp_2140_;
}
else
{
lean_object* v___x_2171_; lean_object* v___x_2172_; 
lean_dec(v___x_2157_);
v___x_2171_ = lean_box(0);
v___x_2172_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___lam__0(v_snd_2146_, v___x_2164_, v___x_2171_, v_fst_2145_);
lean_dec(v_snd_2146_);
v___y_2141_ = v___x_2172_;
goto v___jp_2140_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg___boxed(lean_object* v___x_2174_, lean_object* v_chain_2175_, lean_object* v_a_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(v___x_2174_, v_chain_2175_, v_a_2176_);
lean_dec_ref(v_chain_2175_);
lean_dec(v___x_2174_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(lean_object* v_format_2186_, lean_object* v_chain_2187_){
_start:
{
lean_object* v___y_2189_; uint8_t v___y_2190_; lean_object* v___y_2191_; uint8_t v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2210_; uint8_t v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; uint8_t v___y_2214_; lean_object* v___y_2215_; lean_object* v___f_2230_; lean_object* v___x_2231_; lean_object* v_chainSizeBeforeSuffixTrim_2232_; lean_object* v_chain_2233_; lean_object* v_chainSizeBeforePrefixTrim_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___y_2240_; uint8_t v___y_2241_; lean_object* v___y_2242_; uint8_t v___y_2243_; uint8_t v___y_2244_; lean_object* v___y_2256_; uint8_t v___y_2257_; lean_object* v___y_2258_; uint8_t v___y_2259_; uint8_t v___y_2264_; uint8_t v___x_2274_; 
v___f_2230_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__0));
v___x_2231_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_chainSizeBeforeSuffixTrim_2232_ = lean_array_get_size(v_chain_2187_);
v_chain_2233_ = l_Array_popWhile___redArg(v___f_2230_, v_chain_2187_);
v_chainSizeBeforePrefixTrim_2234_ = lean_array_get_size(v_chain_2233_);
v___x_2235_ = lean_nat_sub(v_chainSizeBeforeSuffixTrim_2232_, v_chainSizeBeforePrefixTrim_2234_);
v___x_2236_ = lean_unsigned_to_nat(2u);
v___x_2237_ = lean_nat_mod(v___x_2235_, v___x_2236_);
lean_dec(v___x_2235_);
v___x_2238_ = lean_unsigned_to_nat(0u);
v___x_2274_ = lean_nat_dec_eq(v___x_2237_, v___x_2238_);
lean_dec(v___x_2237_);
if (v___x_2274_ == 0)
{
uint8_t v___x_2275_; 
v___x_2275_ = 1;
v___y_2264_ = v___x_2275_;
goto v___jp_2263_;
}
else
{
uint8_t v___x_2276_; 
v___x_2276_ = 0;
v___y_2264_ = v___x_2276_;
goto v___jp_2263_;
}
v___jp_2188_:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v_fst_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2207_; 
v___x_2195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___y_2193_);
lean_ctor_set(v___x_2195_, 1, v___y_2194_);
v___x_2196_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(v___y_2191_, v___y_2189_, v___x_2195_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2191_);
v_fst_2197_ = lean_ctor_get(v___x_2196_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2196_);
if (v_isSharedCheck_2207_ == 0)
{
lean_object* v_unused_2208_; 
v_unused_2208_ = lean_ctor_get(v___x_2196_, 1);
lean_dec(v_unused_2208_);
v___x_2199_ = v___x_2196_;
v_isShared_2200_ = v_isSharedCheck_2207_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_fst_2197_);
lean_dec(v___x_2196_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2207_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2201_ = lean_box(v___y_2192_);
v___x_2202_ = lean_box(v___y_2190_);
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 1, v___x_2202_);
lean_ctor_set(v___x_2199_, 0, v___x_2201_);
v___x_2204_ = v___x_2199_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v___x_2201_);
lean_ctor_set(v_reuseFailAlloc_2206_, 1, v___x_2202_);
v___x_2204_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2205_, 0, v_fst_2197_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
return v___x_2205_;
}
}
}
v___jp_2209_:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v_fst_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2228_; 
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___y_2213_);
lean_ctor_set(v___x_2216_, 1, v___y_2215_);
v___x_2217_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(v___y_2212_, v___y_2210_, v___x_2216_);
lean_dec_ref(v___y_2210_);
lean_dec(v___y_2212_);
v_fst_2218_ = lean_ctor_get(v___x_2217_, 0);
v_isSharedCheck_2228_ = !lean_is_exclusive(v___x_2217_);
if (v_isSharedCheck_2228_ == 0)
{
lean_object* v_unused_2229_; 
v_unused_2229_ = lean_ctor_get(v___x_2217_, 1);
lean_dec(v_unused_2229_);
v___x_2220_ = v___x_2217_;
v_isShared_2221_ = v_isSharedCheck_2228_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_fst_2218_);
lean_dec(v___x_2217_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2228_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2225_; 
v___x_2222_ = lean_box(v___y_2214_);
v___x_2223_ = lean_box(v___y_2211_);
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 1, v___x_2223_);
lean_ctor_set(v___x_2220_, 0, v___x_2222_);
v___x_2225_ = v___x_2220_;
goto v_reusejp_2224_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2227_, 1, v___x_2223_);
v___x_2225_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2224_;
}
v_reusejp_2224_:
{
lean_object* v___x_2226_; 
v___x_2226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2226_, 0, v_fst_2218_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
return v___x_2226_;
}
}
}
v___jp_2239_:
{
if (v___y_2244_ == 0)
{
if (v___y_2243_ == 0)
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
v___x_2245_ = lean_array_get_borrowed(v___x_2231_, v___y_2240_, v___x_2238_);
v___x_2246_ = lean_unsigned_to_nat(1u);
v___x_2247_ = lean_mk_empty_array_with_capacity(v___x_2246_);
lean_inc(v___x_2245_);
v___x_2248_ = lean_array_push(v___x_2247_, v___x_2245_);
v___y_2210_ = v___y_2240_;
v___y_2211_ = v___y_2241_;
v___y_2212_ = v___y_2242_;
v___y_2213_ = v___x_2248_;
v___y_2214_ = v___y_2243_;
v___y_2215_ = v___x_2246_;
goto v___jp_2209_;
}
else
{
lean_object* v___x_2249_; 
v___x_2249_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2210_ = v___y_2240_;
v___y_2211_ = v___y_2241_;
v___y_2212_ = v___y_2242_;
v___y_2213_ = v___x_2249_;
v___y_2214_ = v___y_2243_;
v___y_2215_ = v___x_2238_;
goto v___jp_2209_;
}
}
else
{
if (v___y_2243_ == 0)
{
lean_object* v___x_2250_; 
v___x_2250_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2189_ = v___y_2240_;
v___y_2190_ = v___y_2241_;
v___y_2191_ = v___y_2242_;
v___y_2192_ = v___y_2243_;
v___y_2193_ = v___x_2250_;
v___y_2194_ = v___x_2238_;
goto v___jp_2188_;
}
else
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2251_ = lean_array_get_borrowed(v___x_2231_, v___y_2240_, v___x_2238_);
v___x_2252_ = lean_unsigned_to_nat(1u);
v___x_2253_ = lean_mk_empty_array_with_capacity(v___x_2252_);
lean_inc(v___x_2251_);
v___x_2254_ = lean_array_push(v___x_2253_, v___x_2251_);
v___y_2189_ = v___y_2240_;
v___y_2190_ = v___y_2241_;
v___y_2191_ = v___y_2242_;
v___y_2192_ = v___y_2243_;
v___y_2193_ = v___x_2254_;
v___y_2194_ = v___x_2252_;
goto v___jp_2188_;
}
}
}
v___jp_2255_:
{
uint8_t v___x_2260_; 
v___x_2260_ = lean_nat_dec_eq(v___y_2258_, v___x_2238_);
if (v___x_2260_ == 0)
{
uint8_t v_trailingOperator_2261_; 
v_trailingOperator_2261_ = lean_ctor_get_uint8(v_format_2186_, 1);
v___y_2240_ = v___y_2256_;
v___y_2241_ = v___y_2257_;
v___y_2242_ = v___y_2258_;
v___y_2243_ = v___y_2259_;
v___y_2244_ = v_trailingOperator_2261_;
goto v___jp_2239_;
}
else
{
lean_object* v___x_2262_; 
lean_dec(v___y_2258_);
lean_dec_ref(v___y_2256_);
v___x_2262_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___closed__2));
return v___x_2262_;
}
}
v___jp_2263_:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v_chain_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; uint8_t v___x_2271_; 
v___x_2265_ = l_Array_reverse___redArg(v_chain_2233_);
v___x_2266_ = l_Array_popWhile___redArg(v___f_2230_, v___x_2265_);
v_chain_2267_ = l_Array_reverse___redArg(v___x_2266_);
v___x_2268_ = lean_array_get_size(v_chain_2267_);
v___x_2269_ = lean_nat_sub(v_chainSizeBeforePrefixTrim_2234_, v___x_2268_);
v___x_2270_ = lean_nat_mod(v___x_2269_, v___x_2236_);
lean_dec(v___x_2269_);
v___x_2271_ = lean_nat_dec_eq(v___x_2270_, v___x_2238_);
lean_dec(v___x_2270_);
if (v___x_2271_ == 0)
{
uint8_t v___x_2272_; 
v___x_2272_ = 1;
v___y_2256_ = v_chain_2267_;
v___y_2257_ = v___y_2264_;
v___y_2258_ = v___x_2268_;
v___y_2259_ = v___x_2272_;
goto v___jp_2255_;
}
else
{
uint8_t v___x_2273_; 
v___x_2273_ = 0;
v___y_2256_ = v_chain_2267_;
v___y_2257_ = v___y_2264_;
v___y_2258_ = v___x_2268_;
v___y_2259_ = v___x_2273_;
goto v___jp_2255_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize___boxed(lean_object* v_format_2277_, lean_object* v_chain_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(v_format_2277_, v_chain_2278_);
lean_dec_ref(v_format_2277_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0(lean_object* v___x_2280_, lean_object* v_chain_2281_, lean_object* v_inst_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v___x_2284_; 
v___x_2284_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___redArg(v___x_2280_, v_chain_2281_, v_a_2283_);
return v___x_2284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0___boxed(lean_object* v___x_2285_, lean_object* v_chain_2286_, lean_object* v_inst_2287_, lean_object* v_a_2288_){
_start:
{
lean_object* v_res_2289_; 
v_res_2289_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__0(v___x_2285_, v_chain_2286_, v_inst_2287_, v_a_2288_);
lean_dec_ref(v_chain_2286_);
lean_dec(v___x_2285_);
return v_res_2289_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1(lean_object* v___x_2290_, lean_object* v_chain_2291_, lean_object* v_inst_2292_, lean_object* v_a_2293_){
_start:
{
lean_object* v___x_2294_; 
v___x_2294_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___redArg(v___x_2290_, v_chain_2291_, v_a_2293_);
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1___boxed(lean_object* v___x_2295_, lean_object* v_chain_2296_, lean_object* v_inst_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize_spec__1(v___x_2295_, v_chain_2296_, v_inst_2297_, v_a_2298_);
lean_dec_ref(v_chain_2296_);
lean_dec(v___x_2295_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(lean_object* v_chain_2300_, lean_object* v_format_2301_, lean_object* v_a_2302_){
_start:
{
lean_object* v_fst_2303_; lean_object* v_snd_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2334_; 
v_fst_2303_ = lean_ctor_get(v_a_2302_, 0);
v_snd_2304_ = lean_ctor_get(v_a_2302_, 1);
v_isSharedCheck_2334_ = !lean_is_exclusive(v_a_2302_);
if (v_isSharedCheck_2334_ == 0)
{
v___x_2306_ = v_a_2302_;
v_isShared_2307_ = v_isSharedCheck_2334_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_snd_2304_);
lean_inc(v_fst_2303_);
lean_dec(v_a_2302_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2334_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v___x_2308_; uint8_t v___x_2309_; 
v___x_2308_ = lean_array_get_size(v_chain_2300_);
v___x_2309_ = lean_nat_dec_lt(v_snd_2304_, v___x_2308_);
if (v___x_2309_ == 0)
{
lean_object* v___x_2311_; 
if (v_isShared_2307_ == 0)
{
v___x_2311_ = v___x_2306_;
goto v_reusejp_2310_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v_fst_2303_);
lean_ctor_set(v_reuseFailAlloc_2312_, 1, v_snd_2304_);
v___x_2311_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2310_;
}
v_reusejp_2310_:
{
return v___x_2311_;
}
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___y_2316_; lean_object* v___x_2329_; lean_object* v___x_2330_; uint8_t v___x_2331_; 
v___x_2313_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2314_ = lean_array_get_borrowed(v___x_2313_, v_chain_2300_, v_snd_2304_);
v___x_2329_ = lean_unsigned_to_nat(1u);
v___x_2330_ = lean_nat_add(v_snd_2304_, v___x_2329_);
v___x_2331_ = lean_nat_dec_lt(v___x_2330_, v___x_2308_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; 
lean_dec(v___x_2330_);
v___x_2332_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_2316_ = v___x_2332_;
goto v___jp_2315_;
}
else
{
lean_object* v___x_2333_; 
v___x_2333_ = lean_array_fget_borrowed(v_chain_2300_, v___x_2330_);
lean_dec(v___x_2330_);
lean_inc(v___x_2333_);
v___y_2316_ = v___x_2333_;
goto v___jp_2315_;
}
v___jp_2315_:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2326_; 
v___x_2317_ = l_Lean_Fmt_TaggedDoc_nested(v___y_2316_);
v___x_2318_ = lean_unsigned_to_nat(2u);
v___x_2319_ = lean_mk_empty_array_with_capacity(v___x_2318_);
lean_inc(v___x_2314_);
v___x_2320_ = lean_array_push(v___x_2319_, v___x_2314_);
v___x_2321_ = lean_array_push(v___x_2320_, v___x_2317_);
v___x_2322_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2301_, v___x_2321_);
lean_dec_ref(v___x_2321_);
v___x_2323_ = lean_array_push(v_fst_2303_, v___x_2322_);
v___x_2324_ = lean_nat_add(v_snd_2304_, v___x_2318_);
lean_dec(v_snd_2304_);
if (v_isShared_2307_ == 0)
{
lean_ctor_set(v___x_2306_, 1, v___x_2324_);
lean_ctor_set(v___x_2306_, 0, v___x_2323_);
v___x_2326_ = v___x_2306_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2328_; 
v_reuseFailAlloc_2328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2328_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2328_, 1, v___x_2324_);
v___x_2326_ = v_reuseFailAlloc_2328_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
v_a_2302_ = v___x_2326_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg___boxed(lean_object* v_chain_2335_, lean_object* v_format_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_res_2338_; 
v_res_2338_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(v_chain_2335_, v_format_2336_, v_a_2337_);
lean_dec_ref(v_format_2336_);
lean_dec_ref(v_chain_2335_);
return v_res_2338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(lean_object* v_chain_2339_, lean_object* v_format_2340_, lean_object* v_a_2341_){
_start:
{
lean_object* v_fst_2342_; lean_object* v_snd_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2373_; 
v_fst_2342_ = lean_ctor_get(v_a_2341_, 0);
v_snd_2343_ = lean_ctor_get(v_a_2341_, 1);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_a_2341_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2345_ = v_a_2341_;
v_isShared_2346_ = v_isSharedCheck_2373_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_snd_2343_);
lean_inc(v_fst_2342_);
lean_dec(v_a_2341_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2373_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2347_; uint8_t v___x_2348_; 
v___x_2347_ = lean_array_get_size(v_chain_2339_);
v___x_2348_ = lean_nat_dec_lt(v_snd_2343_, v___x_2347_);
if (v___x_2348_ == 0)
{
lean_object* v___x_2350_; 
if (v_isShared_2346_ == 0)
{
v___x_2350_ = v___x_2345_;
goto v_reusejp_2349_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v_fst_2342_);
lean_ctor_set(v_reuseFailAlloc_2351_, 1, v_snd_2343_);
v___x_2350_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2349_;
}
v_reusejp_2349_:
{
return v___x_2350_;
}
}
else
{
lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___y_2355_; lean_object* v___x_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v___x_2352_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2353_ = lean_array_get_borrowed(v___x_2352_, v_chain_2339_, v_snd_2343_);
v___x_2368_ = lean_unsigned_to_nat(1u);
v___x_2369_ = lean_nat_add(v_snd_2343_, v___x_2368_);
v___x_2370_ = lean_nat_dec_lt(v___x_2369_, v___x_2347_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2371_; 
lean_dec(v___x_2369_);
v___x_2371_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_2355_ = v___x_2371_;
goto v___jp_2354_;
}
else
{
lean_object* v___x_2372_; 
v___x_2372_ = lean_array_fget_borrowed(v_chain_2339_, v___x_2369_);
lean_dec(v___x_2369_);
lean_inc(v___x_2372_);
v___y_2355_ = v___x_2372_;
goto v___jp_2354_;
}
v___jp_2354_:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2365_; 
lean_inc(v___x_2353_);
v___x_2356_ = l_Lean_Fmt_TaggedDoc_nested(v___x_2353_);
v___x_2357_ = lean_unsigned_to_nat(2u);
v___x_2358_ = lean_mk_empty_array_with_capacity(v___x_2357_);
v___x_2359_ = lean_array_push(v___x_2358_, v___x_2356_);
v___x_2360_ = lean_array_push(v___x_2359_, v___y_2355_);
v___x_2361_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2340_, v___x_2360_);
lean_dec_ref(v___x_2360_);
v___x_2362_ = lean_array_push(v_fst_2342_, v___x_2361_);
v___x_2363_ = lean_nat_add(v_snd_2343_, v___x_2357_);
lean_dec(v_snd_2343_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 1, v___x_2363_);
lean_ctor_set(v___x_2345_, 0, v___x_2362_);
v___x_2365_ = v___x_2345_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v___x_2362_);
lean_ctor_set(v_reuseFailAlloc_2367_, 1, v___x_2363_);
v___x_2365_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
v_a_2341_ = v___x_2365_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg___boxed(lean_object* v_chain_2374_, lean_object* v_format_2375_, lean_object* v_a_2376_){
_start:
{
lean_object* v_res_2377_; 
v_res_2377_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(v_chain_2374_, v_format_2375_, v_a_2376_);
lean_dec_ref(v_format_2375_);
lean_dec_ref(v_chain_2374_);
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(lean_object* v_format_2378_, lean_object* v_chain_2379_, uint8_t v_isHeadless_2380_){
_start:
{
lean_object* v___y_2382_; lean_object* v___y_2383_; lean_object* v___y_2388_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2398_; lean_object* v___x_2401_; uint8_t v___y_2403_; uint8_t v_trailingOperator_2416_; 
v___x_2401_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_trailingOperator_2416_ = lean_ctor_get_uint8(v_format_2378_, 1);
v___y_2403_ = v_trailingOperator_2416_;
goto v___jp_2402_;
v___jp_2381_:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v_fst_2386_; 
v___x_2384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2384_, 0, v___y_2382_);
lean_ctor_set(v___x_2384_, 1, v___y_2383_);
v___x_2385_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(v_chain_2379_, v_format_2378_, v___x_2384_);
v_fst_2386_ = lean_ctor_get(v___x_2385_, 0);
lean_inc(v_fst_2386_);
lean_dec_ref(v___x_2385_);
return v_fst_2386_;
}
v___jp_2387_:
{
if (v_isHeadless_2380_ == 0)
{
lean_object* v___x_2389_; 
v___x_2389_ = lean_unsigned_to_nat(0u);
v___y_2382_ = v___y_2388_;
v___y_2383_ = v___x_2389_;
goto v___jp_2381_;
}
else
{
lean_object* v___x_2390_; 
v___x_2390_ = lean_unsigned_to_nat(1u);
v___y_2382_ = v___y_2388_;
v___y_2383_ = v___x_2390_;
goto v___jp_2381_;
}
}
v___jp_2391_:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v_fst_2396_; 
v___x_2394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2394_, 0, v___y_2392_);
lean_ctor_set(v___x_2394_, 1, v___y_2393_);
v___x_2395_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(v_chain_2379_, v_format_2378_, v___x_2394_);
v_fst_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_fst_2396_);
lean_dec_ref(v___x_2395_);
return v_fst_2396_;
}
v___jp_2397_:
{
if (v_isHeadless_2380_ == 0)
{
lean_object* v___x_2399_; 
v___x_2399_ = lean_unsigned_to_nat(1u);
v___y_2392_ = v___y_2398_;
v___y_2393_ = v___x_2399_;
goto v___jp_2391_;
}
else
{
lean_object* v___x_2400_; 
v___x_2400_ = lean_unsigned_to_nat(0u);
v___y_2392_ = v___y_2398_;
v___y_2393_ = v___x_2400_;
goto v___jp_2391_;
}
}
v___jp_2402_:
{
if (v___y_2403_ == 0)
{
if (v_isHeadless_2380_ == 0)
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2404_ = lean_unsigned_to_nat(0u);
v___x_2405_ = lean_array_get_borrowed(v___x_2401_, v_chain_2379_, v___x_2404_);
v___x_2406_ = lean_unsigned_to_nat(1u);
v___x_2407_ = lean_mk_empty_array_with_capacity(v___x_2406_);
lean_inc(v___x_2405_);
v___x_2408_ = lean_array_push(v___x_2407_, v___x_2405_);
v___y_2398_ = v___x_2408_;
goto v___jp_2397_;
}
else
{
lean_object* v___x_2409_; 
v___x_2409_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2398_ = v___x_2409_;
goto v___jp_2397_;
}
}
else
{
if (v_isHeadless_2380_ == 0)
{
lean_object* v___x_2410_; 
v___x_2410_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___y_2388_ = v___x_2410_;
goto v___jp_2387_;
}
else
{
lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2411_ = lean_unsigned_to_nat(0u);
v___x_2412_ = lean_array_get_borrowed(v___x_2401_, v_chain_2379_, v___x_2411_);
v___x_2413_ = lean_unsigned_to_nat(1u);
v___x_2414_ = lean_mk_empty_array_with_capacity(v___x_2413_);
lean_inc(v___x_2412_);
v___x_2415_ = lean_array_push(v___x_2414_, v___x_2412_);
v___y_2388_ = v___x_2415_;
goto v___jp_2387_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain___boxed(lean_object* v_format_2417_, lean_object* v_chain_2418_, lean_object* v_isHeadless_2419_){
_start:
{
uint8_t v_isHeadless_boxed_2420_; lean_object* v_res_2421_; 
v_isHeadless_boxed_2420_ = lean_unbox(v_isHeadless_2419_);
v_res_2421_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(v_format_2417_, v_chain_2418_, v_isHeadless_boxed_2420_);
lean_dec_ref(v_chain_2418_);
lean_dec_ref(v_format_2417_);
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0(lean_object* v_chain_2422_, lean_object* v_format_2423_, lean_object* v_inst_2424_, lean_object* v_a_2425_){
_start:
{
lean_object* v___x_2426_; 
v___x_2426_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___redArg(v_chain_2422_, v_format_2423_, v_a_2425_);
return v___x_2426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0___boxed(lean_object* v_chain_2427_, lean_object* v_format_2428_, lean_object* v_inst_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v_res_2431_; 
v_res_2431_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__0(v_chain_2427_, v_format_2428_, v_inst_2429_, v_a_2430_);
lean_dec_ref(v_format_2428_);
lean_dec_ref(v_chain_2427_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1(lean_object* v_chain_2432_, lean_object* v_format_2433_, lean_object* v_inst_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___redArg(v_chain_2432_, v_format_2433_, v_a_2435_);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1___boxed(lean_object* v_chain_2437_, lean_object* v_format_2438_, lean_object* v_inst_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v_res_2441_; 
v_res_2441_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain_spec__1(v_chain_2437_, v_format_2438_, v_inst_2439_, v_a_2440_);
lean_dec_ref(v_format_2438_);
lean_dec_ref(v_chain_2437_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(lean_object* v_format_2442_, lean_object* v_docs_2443_){
_start:
{
uint8_t v___y_2445_; uint8_t v___x_2448_; 
v___x_2448_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_alignedOperators(v_format_2442_);
if (v___x_2448_ == 0)
{
uint8_t v___x_2449_; 
v___x_2449_ = l_Lean_Fmt_Layouts_Types_InfixOperatorFormat_separateFinalOperand(v_format_2442_);
if (v___x_2449_ == 0)
{
uint8_t v_spacing_2450_; 
v_spacing_2450_ = lean_ctor_get_uint8(v_format_2442_, 2);
v___y_2445_ = v_spacing_2450_;
goto v___jp_2444_;
}
else
{
lean_object* v___x_2451_; uint8_t v___y_2453_; uint8_t v_spacing_2480_; 
v___x_2451_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_spacing_2480_ = lean_ctor_get_uint8(v_format_2442_, 2);
v___y_2453_ = v_spacing_2480_;
goto v___jp_2452_;
v___jp_2452_:
{
if (v___y_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2454_ = lean_unsigned_to_nat(0u);
v___x_2455_ = lean_array_get_size(v_docs_2443_);
v___x_2456_ = lean_unsigned_to_nat(1u);
v___x_2457_ = lean_nat_sub(v___x_2455_, v___x_2456_);
lean_inc(v___x_2457_);
lean_inc_ref(v_docs_2443_);
v___x_2458_ = l_Array_toSubarray___redArg(v_docs_2443_, v___x_2454_, v___x_2457_);
v___x_2459_ = l_Subarray_copy___redArg(v___x_2458_);
v___x_2460_ = l_Lean_Fmt_TaggedDoc_fill(v___x_2459_);
v___x_2461_ = lean_array_get(v___x_2451_, v_docs_2443_, v___x_2457_);
lean_dec(v___x_2457_);
lean_dec_ref(v_docs_2443_);
v___x_2462_ = lean_unsigned_to_nat(2u);
v___x_2463_ = lean_mk_empty_array_with_capacity(v___x_2462_);
v___x_2464_ = lean_array_push(v___x_2463_, v___x_2460_);
v___x_2465_ = lean_array_push(v___x_2464_, v___x_2461_);
v___x_2466_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_2465_, v___y_2453_);
lean_dec_ref(v___x_2465_);
return v___x_2466_;
}
else
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2467_ = lean_unsigned_to_nat(0u);
v___x_2468_ = lean_array_get_size(v_docs_2443_);
v___x_2469_ = lean_unsigned_to_nat(1u);
v___x_2470_ = lean_nat_sub(v___x_2468_, v___x_2469_);
lean_inc(v___x_2470_);
lean_inc_ref(v_docs_2443_);
v___x_2471_ = l_Array_toSubarray___redArg(v_docs_2443_, v___x_2467_, v___x_2470_);
v___x_2472_ = l_Subarray_copy___redArg(v___x_2471_);
v___x_2473_ = l_Lean_Fmt_TaggedDoc_fillUsingSpace(v___x_2472_);
v___x_2474_ = lean_array_get(v___x_2451_, v_docs_2443_, v___x_2470_);
lean_dec(v___x_2470_);
lean_dec_ref(v_docs_2443_);
v___x_2475_ = lean_unsigned_to_nat(2u);
v___x_2476_ = lean_mk_empty_array_with_capacity(v___x_2475_);
v___x_2477_ = lean_array_push(v___x_2476_, v___x_2473_);
v___x_2478_ = lean_array_push(v___x_2477_, v___x_2474_);
v___x_2479_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_2478_, v___x_2449_);
lean_dec_ref(v___x_2478_);
return v___x_2479_;
}
}
}
}
else
{
lean_object* v___x_2481_; 
v___x_2481_ = l_Lean_Fmt_Layouts_lines(v_docs_2443_);
lean_dec_ref(v_docs_2443_);
return v___x_2481_;
}
v___jp_2444_:
{
if (v___y_2445_ == 0)
{
lean_object* v___x_2446_; 
v___x_2446_ = l_Lean_Fmt_TaggedDoc_fill(v_docs_2443_);
return v___x_2446_;
}
else
{
lean_object* v___x_2447_; 
v___x_2447_ = l_Lean_Fmt_TaggedDoc_fillUsingSpace(v_docs_2443_);
return v___x_2447_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill___boxed(lean_object* v_format_2482_, lean_object* v_docs_2483_){
_start:
{
lean_object* v_res_2484_; 
v_res_2484_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(v_format_2482_, v_docs_2483_);
lean_dec_ref(v_format_2482_);
return v_res_2484_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0(lean_object* v_columnPos_2485_, lean_object* v_indentation_2486_, lean_object* v_nonCumulativeIndentation_2487_){
_start:
{
lean_object* v___x_2488_; uint8_t v___x_2489_; 
v___x_2488_ = lean_nat_add(v_indentation_2486_, v_nonCumulativeIndentation_2487_);
v___x_2489_ = lean_nat_dec_le(v_columnPos_2485_, v___x_2488_);
lean_dec(v___x_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0___boxed(lean_object* v_columnPos_2490_, lean_object* v_indentation_2491_, lean_object* v_nonCumulativeIndentation_2492_){
_start:
{
uint8_t v_res_2493_; lean_object* v_r_2494_; 
v_res_2493_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion___lam__0(v_columnPos_2490_, v_indentation_2491_, v_nonCumulativeIndentation_2492_);
lean_dec(v_nonCumulativeIndentation_2492_);
lean_dec(v_indentation_2491_);
lean_dec(v_columnPos_2490_);
v_r_2494_ = lean_box(v_res_2493_);
return v_r_2494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(lean_object* v_format_2511_, lean_object* v_combinedChain_2512_){
_start:
{
lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v_firstOperand_2515_; lean_object* v___y_2517_; uint8_t v___y_2537_; uint8_t v_hardNestedFirstOperand_2544_; 
v___x_2513_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2514_ = lean_unsigned_to_nat(0u);
v_firstOperand_2515_ = lean_array_get_borrowed(v___x_2513_, v_combinedChain_2512_, v___x_2514_);
v_hardNestedFirstOperand_2544_ = lean_ctor_get_uint8(v_format_2511_, 0);
v___y_2537_ = v_hardNestedFirstOperand_2544_;
goto v___jp_2536_;
v___jp_2516_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v_compactFirstOperation_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v_compactedChain_2531_; lean_object* v___x_2532_; 
v___x_2518_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperationAssertion));
v___x_2519_ = l_Lean_Fmt_TaggedDoc_guarded(v___x_2518_, v___y_2517_);
v___x_2520_ = lean_unsigned_to_nat(2u);
v___x_2521_ = lean_mk_empty_array_with_capacity(v___x_2520_);
lean_inc(v_firstOperand_2515_);
v___x_2522_ = lean_array_push(v___x_2521_, v_firstOperand_2515_);
v___x_2523_ = lean_array_push(v___x_2522_, v___x_2519_);
v_compactFirstOperation_2524_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineFlat(v_format_2511_, v___x_2523_);
lean_dec_ref(v___x_2523_);
v___x_2525_ = lean_unsigned_to_nat(1u);
v___x_2526_ = lean_mk_empty_array_with_capacity(v___x_2525_);
v___x_2527_ = lean_array_push(v___x_2526_, v_compactFirstOperation_2524_);
v___x_2528_ = lean_array_get_size(v_combinedChain_2512_);
v___x_2529_ = l_Array_toSubarray___redArg(v_combinedChain_2512_, v___x_2520_, v___x_2528_);
v___x_2530_ = l_Subarray_copy___redArg(v___x_2529_);
v_compactedChain_2531_ = l_Array_append___redArg(v___x_2527_, v___x_2530_);
lean_dec_ref(v___x_2530_);
v___x_2532_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(v_format_2511_, v_compactedChain_2531_);
return v___x_2532_;
}
v___jp_2533_:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
v___x_2534_ = lean_unsigned_to_nat(1u);
v___x_2535_ = lean_array_get_borrowed(v___x_2513_, v_combinedChain_2512_, v___x_2534_);
lean_inc(v___x_2535_);
v___y_2517_ = v___x_2535_;
goto v___jp_2516_;
}
v___jp_2536_:
{
if (v___y_2537_ == 0)
{
goto v___jp_2533_;
}
else
{
lean_object* v___x_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; 
v___x_2538_ = lean_unsigned_to_nat(2u);
v___x_2539_ = lean_array_get_size(v_combinedChain_2512_);
v___x_2540_ = lean_nat_dec_lt(v___x_2538_, v___x_2539_);
if (v___x_2540_ == 0)
{
goto v___jp_2533_;
}
else
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; 
v___x_2541_ = lean_unsigned_to_nat(1u);
v___x_2542_ = lean_array_get_borrowed(v___x_2513_, v_combinedChain_2512_, v___x_2541_);
lean_inc(v___x_2542_);
v___x_2543_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_2542_);
v___y_2517_ = v___x_2543_;
goto v___jp_2516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation___boxed(lean_object* v_format_2545_, lean_object* v_combinedChain_2546_){
_start:
{
lean_object* v_res_2547_; 
v_res_2547_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(v_format_2545_, v_combinedChain_2546_);
lean_dec_ref(v_format_2545_);
return v_res_2547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(lean_object* v_format_2548_, lean_object* v_docs_2549_, lean_object* v_wrap_2550_){
_start:
{
uint8_t v___y_2552_; uint8_t v_spacing_2555_; 
v_spacing_2555_ = lean_ctor_get_uint8(v_format_2548_, 2);
v___y_2552_ = v_spacing_2555_;
goto v___jp_2551_;
v___jp_2551_:
{
if (v___y_2552_ == 0)
{
lean_object* v___x_2553_; 
v___x_2553_ = l_Lean_Fmt_TaggedDoc_fillWrapping(v_docs_2549_, v_wrap_2550_);
return v___x_2553_;
}
else
{
lean_object* v___x_2554_; 
v___x_2554_ = l_Lean_Fmt_TaggedDoc_fillUsingSpaceWrapping(v_docs_2549_, v_wrap_2550_);
return v___x_2554_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping___boxed(lean_object* v_format_2556_, lean_object* v_docs_2557_, lean_object* v_wrap_2558_){
_start:
{
lean_object* v_res_2559_; 
v_res_2559_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(v_format_2556_, v_docs_2557_, v_wrap_2558_);
lean_dec_ref(v_format_2556_);
return v_res_2559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(lean_object* v___x_2560_, size_t v_sz_2561_, size_t v_i_2562_, lean_object* v_bs_2563_){
_start:
{
uint8_t v___x_2564_; 
v___x_2564_ = lean_usize_dec_lt(v_i_2562_, v_sz_2561_);
if (v___x_2564_ == 0)
{
return v_bs_2563_;
}
else
{
lean_object* v___x_2565_; lean_object* v_v_2566_; lean_object* v___x_2567_; lean_object* v_bs_x27_2568_; lean_object* v___y_2570_; lean_object* v___x_2575_; lean_object* v___x_2576_; uint8_t v___x_2577_; 
v___x_2565_ = lean_unsigned_to_nat(1u);
v_v_2566_ = lean_array_uget(v_bs_2563_, v_i_2562_);
v___x_2567_ = lean_unsigned_to_nat(0u);
v_bs_x27_2568_ = lean_array_uset(v_bs_2563_, v_i_2562_, v___x_2567_);
v___x_2575_ = lean_usize_to_nat(v_i_2562_);
v___x_2576_ = lean_nat_sub(v___x_2560_, v___x_2565_);
v___x_2577_ = lean_nat_dec_lt(v___x_2575_, v___x_2576_);
lean_dec(v___x_2576_);
lean_dec(v___x_2575_);
if (v___x_2577_ == 0)
{
v___y_2570_ = v_v_2566_;
goto v___jp_2569_;
}
else
{
lean_object* v___x_2578_; 
v___x_2578_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_2566_);
v___y_2570_ = v___x_2578_;
goto v___jp_2569_;
}
v___jp_2569_:
{
size_t v___x_2571_; size_t v___x_2572_; lean_object* v___x_2573_; 
v___x_2571_ = ((size_t)1ULL);
v___x_2572_ = lean_usize_add(v_i_2562_, v___x_2571_);
v___x_2573_ = lean_array_uset(v_bs_x27_2568_, v_i_2562_, v___y_2570_);
v_i_2562_ = v___x_2572_;
v_bs_2563_ = v___x_2573_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg___boxed(lean_object* v___x_2579_, lean_object* v_sz_2580_, lean_object* v_i_2581_, lean_object* v_bs_2582_){
_start:
{
size_t v_sz_boxed_2583_; size_t v_i_boxed_2584_; lean_object* v_res_2585_; 
v_sz_boxed_2583_ = lean_unbox_usize(v_sz_2580_);
lean_dec(v_sz_2580_);
v_i_boxed_2584_ = lean_unbox_usize(v_i_2581_);
lean_dec(v_i_2581_);
v_res_2585_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(v___x_2579_, v_sz_boxed_2583_, v_i_boxed_2584_, v_bs_2582_);
lean_dec(v___x_2579_);
return v_res_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object* v_chain_2599_, lean_object* v_format_2600_){
_start:
{
lean_object* v___x_2601_; lean_object* v_snd_2602_; lean_object* v_fst_2603_; lean_object* v_fst_2604_; lean_object* v_snd_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v___x_2608_; 
v___x_2601_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_normalize(v_format_2600_, v_chain_2599_);
v_snd_2602_ = lean_ctor_get(v___x_2601_, 1);
lean_inc(v_snd_2602_);
v_fst_2603_ = lean_ctor_get(v___x_2601_, 0);
lean_inc(v_fst_2603_);
lean_dec_ref(v___x_2601_);
v_fst_2604_ = lean_ctor_get(v_snd_2602_, 0);
lean_inc(v_fst_2604_);
v_snd_2605_ = lean_ctor_get(v_snd_2602_, 1);
lean_inc(v_snd_2605_);
lean_dec(v_snd_2602_);
v___x_2606_ = lean_array_get_size(v_fst_2603_);
v___x_2607_ = lean_unsigned_to_nat(0u);
v___x_2608_ = lean_nat_dec_eq(v___x_2606_, v___x_2607_);
if (v___x_2608_ == 0)
{
lean_object* v___x_2609_; uint8_t v___y_2611_; lean_object* v_doc_2612_; uint8_t v___x_2619_; lean_object* v_combinedChain_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___y_2624_; uint8_t v___y_2625_; lean_object* v_doc_2626_; lean_object* v___y_2641_; uint8_t v___y_2642_; lean_object* v___y_2643_; uint8_t v___x_2651_; lean_object* v___y_2653_; uint8_t v___y_2654_; lean_object* v_combinedChain_2660_; uint8_t v___y_2663_; uint8_t v___y_2670_; uint8_t v___y_2671_; uint8_t v___y_2679_; 
v___x_2609_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_2619_ = lean_unbox(v_fst_2604_);
v_combinedChain_2620_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_combineChain(v_format_2600_, v_fst_2603_, v___x_2619_);
v___x_2621_ = lean_array_get_size(v_combinedChain_2620_);
v___x_2622_ = lean_unsigned_to_nat(1u);
v___x_2651_ = lean_nat_dec_eq(v___x_2621_, v___x_2622_);
if (v___x_2651_ == 0)
{
uint8_t v_trailingOperator_2681_; 
v_trailingOperator_2681_ = lean_ctor_get_uint8(v_format_2600_, 1);
v___y_2679_ = v_trailingOperator_2681_;
goto v___jp_2678_;
}
else
{
lean_object* v___x_2682_; 
lean_dec(v_snd_2605_);
lean_dec(v_fst_2604_);
lean_dec(v_fst_2603_);
v___x_2682_ = lean_array_get(v___x_2609_, v_combinedChain_2620_, v___x_2607_);
lean_dec_ref(v_combinedChain_2620_);
return v___x_2682_;
}
v___jp_2610_:
{
if (v___y_2611_ == 0)
{
lean_object* v___x_2613_; 
lean_dec(v_fst_2603_);
v___x_2613_ = l_Lean_Fmt_TaggedDoc_nested(v_doc_2612_);
return v___x_2613_;
}
else
{
lean_object* v___x_2614_; lean_object* v_doc_2615_; uint8_t v___x_2616_; lean_object* v_doc_2617_; lean_object* v___x_2618_; 
v___x_2614_ = lean_array_get(v___x_2609_, v_fst_2603_, v___x_2607_);
lean_dec(v_fst_2603_);
v_doc_2615_ = lean_ctor_get(v___x_2614_, 0);
lean_inc(v_doc_2615_);
lean_dec(v___x_2614_);
v___x_2616_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_2615_);
v_doc_2617_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_2612_, v___x_2616_);
v___x_2618_ = l_Lean_Fmt_TaggedDoc_nested(v_doc_2617_);
return v___x_2618_;
}
}
v___jp_2623_:
{
lean_object* v___x_2627_; lean_object* v_lastOperand_2628_; lean_object* v___x_2629_; uint8_t v___x_2630_; lean_object* v___x_2631_; 
v___x_2627_ = lean_nat_sub(v___x_2606_, v___x_2622_);
v_lastOperand_2628_ = lean_array_get_borrowed(v___x_2609_, v_fst_2603_, v___x_2627_);
lean_dec(v___x_2627_);
v___x_2629_ = ((lean_object*)(l_Lean_Fmt_Layouts_infixOperator___closed__0));
v___x_2630_ = lean_unbox(v_snd_2605_);
lean_inc_ref(v___y_2624_);
lean_inc(v_lastOperand_2628_);
lean_inc_ref(v_doc_2626_);
v___x_2631_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(v_format_2600_, v_doc_2626_, v_lastOperand_2628_, v___x_2630_, v___y_2624_, v___x_2629_);
if (lean_obj_tag(v___x_2631_) == 0)
{
uint8_t v___x_2632_; lean_object* v___x_2633_; 
v___x_2632_ = lean_unbox(v_snd_2605_);
lean_inc_ref(v___y_2624_);
lean_inc(v_lastOperand_2628_);
lean_inc_ref(v_doc_2626_);
v___x_2633_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addDenseAlt_x3f(v_format_2600_, v_doc_2626_, v_lastOperand_2628_, v___x_2632_, v___y_2624_);
if (lean_obj_tag(v___x_2633_) == 0)
{
lean_object* v___x_2634_; uint8_t v___x_2635_; lean_object* v___x_2636_; 
v___x_2634_ = ((lean_object*)(l_Lean_Fmt_Layouts_infixOperator___closed__1));
v___x_2635_ = lean_unbox(v_snd_2605_);
lean_dec(v_snd_2605_);
lean_inc(v_lastOperand_2628_);
lean_inc_ref(v_doc_2626_);
v___x_2636_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f(v_format_2600_, v_doc_2626_, v_lastOperand_2628_, v___x_2635_, v___y_2624_, v___x_2634_);
if (lean_obj_tag(v___x_2636_) == 0)
{
v___y_2611_ = v___y_2625_;
v_doc_2612_ = v_doc_2626_;
goto v___jp_2610_;
}
else
{
lean_object* v_val_2637_; 
lean_dec_ref(v_doc_2626_);
v_val_2637_ = lean_ctor_get(v___x_2636_, 0);
lean_inc(v_val_2637_);
lean_dec_ref_known(v___x_2636_, 1);
v___y_2611_ = v___y_2625_;
v_doc_2612_ = v_val_2637_;
goto v___jp_2610_;
}
}
else
{
lean_object* v_val_2638_; 
lean_dec_ref(v_doc_2626_);
lean_dec_ref(v___y_2624_);
lean_dec(v_snd_2605_);
v_val_2638_ = lean_ctor_get(v___x_2633_, 0);
lean_inc(v_val_2638_);
lean_dec_ref_known(v___x_2633_, 1);
v___y_2611_ = v___y_2625_;
v_doc_2612_ = v_val_2638_;
goto v___jp_2610_;
}
}
else
{
lean_object* v_val_2639_; 
lean_dec_ref(v_doc_2626_);
lean_dec_ref(v___y_2624_);
lean_dec(v_snd_2605_);
v_val_2639_ = lean_ctor_get(v___x_2631_, 0);
lean_inc(v_val_2639_);
lean_dec_ref_known(v___x_2631_, 1);
v___y_2611_ = v___y_2625_;
v_doc_2612_ = v_val_2639_;
goto v___jp_2610_;
}
}
v___jp_2640_:
{
uint8_t v___x_2644_; 
v___x_2644_ = lean_unbox(v_fst_2604_);
lean_dec(v_fst_2604_);
if (v___x_2644_ == 0)
{
if (v___y_2642_ == 0)
{
v___y_2624_ = v___y_2641_;
v___y_2625_ = v___y_2642_;
v_doc_2626_ = v___y_2643_;
goto v___jp_2623_;
}
else
{
lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v_doc_2650_; 
lean_inc_ref(v___y_2641_);
v___x_2645_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_compactFirstOperation(v_format_2600_, v___y_2641_);
v___x_2646_ = lean_unsigned_to_nat(2u);
v___x_2647_ = lean_mk_empty_array_with_capacity(v___x_2646_);
v___x_2648_ = lean_array_push(v___x_2647_, v___x_2645_);
v___x_2649_ = lean_array_push(v___x_2648_, v___y_2643_);
v_doc_2650_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_2649_);
v___y_2624_ = v___y_2641_;
v___y_2625_ = v___y_2642_;
v_doc_2626_ = v_doc_2650_;
goto v___jp_2623_;
}
}
else
{
v___y_2624_ = v___y_2641_;
v___y_2625_ = v___y_2642_;
v_doc_2626_ = v___y_2643_;
goto v___jp_2623_;
}
}
v___jp_2652_:
{
if (v___y_2654_ == 0)
{
uint8_t v___x_2655_; lean_object* v___x_2656_; 
v___x_2655_ = 1;
lean_inc_ref(v___y_2653_);
v___x_2656_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fill(v_format_2600_, v___y_2653_);
v___y_2641_ = v___y_2653_;
v___y_2642_ = v___x_2655_;
v___y_2643_ = v___x_2656_;
goto v___jp_2640_;
}
else
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
lean_inc_ref(v___y_2653_);
v___x_2658_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_fillWrapping(v_format_2600_, v___y_2653_, v___x_2657_);
v___y_2641_ = v___y_2653_;
v___y_2642_ = v___x_2651_;
v___y_2643_ = v___x_2658_;
goto v___jp_2640_;
}
}
v___jp_2659_:
{
uint8_t v_trailingOperator_2661_; 
v_trailingOperator_2661_ = lean_ctor_get_uint8(v_format_2600_, 1);
v___y_2653_ = v_combinedChain_2660_;
v___y_2654_ = v_trailingOperator_2661_;
goto v___jp_2652_;
}
v___jp_2662_:
{
if (v___y_2663_ == 0)
{
v_combinedChain_2660_ = v_combinedChain_2620_;
goto v___jp_2659_;
}
else
{
size_t v_sz_2664_; size_t v___x_2665_; lean_object* v_combinedChain_2666_; 
v_sz_2664_ = lean_array_size(v_combinedChain_2620_);
v___x_2665_ = ((size_t)0ULL);
v_combinedChain_2666_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(v___x_2621_, v_sz_2664_, v___x_2665_, v_combinedChain_2620_);
v_combinedChain_2660_ = v_combinedChain_2666_;
goto v___jp_2659_;
}
}
v___jp_2667_:
{
uint8_t v_hardNestedFirstOperand_2668_; 
v_hardNestedFirstOperand_2668_ = lean_ctor_get_uint8(v_format_2600_, 0);
v___y_2663_ = v_hardNestedFirstOperand_2668_;
goto v___jp_2662_;
}
v___jp_2669_:
{
if (v___y_2671_ == 0)
{
if (v___y_2670_ == 0)
{
v_combinedChain_2660_ = v_combinedChain_2620_;
goto v___jp_2659_;
}
else
{
goto v___jp_2667_;
}
}
else
{
uint8_t v___x_2672_; 
v___x_2672_ = lean_nat_dec_lt(v___x_2607_, v___x_2621_);
if (v___x_2672_ == 0)
{
v_combinedChain_2660_ = v_combinedChain_2620_;
goto v___jp_2659_;
}
else
{
lean_object* v_v_2673_; lean_object* v___x_2674_; lean_object* v_xs_x27_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; 
v_v_2673_ = lean_array_fget(v_combinedChain_2620_, v___x_2607_);
v___x_2674_ = lean_box(0);
v_xs_x27_2675_ = lean_array_fset(v_combinedChain_2620_, v___x_2607_, v___x_2674_);
v___x_2676_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_2673_);
v___x_2677_ = lean_array_fset(v_xs_x27_2675_, v___x_2607_, v___x_2676_);
v_combinedChain_2660_ = v___x_2677_;
goto v___jp_2659_;
}
}
}
v___jp_2678_:
{
if (v___y_2679_ == 0)
{
uint8_t v_hardNestedFirstOperand_2680_; 
v_hardNestedFirstOperand_2680_ = lean_ctor_get_uint8(v_format_2600_, 0);
v___y_2670_ = v___y_2679_;
v___y_2671_ = v_hardNestedFirstOperand_2680_;
goto v___jp_2669_;
}
else
{
goto v___jp_2667_;
}
}
}
else
{
lean_object* v___x_2683_; 
lean_dec(v_snd_2605_);
lean_dec(v_fst_2604_);
lean_dec(v_fst_2603_);
v___x_2683_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_2683_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_infixOperator___boxed(lean_object* v_chain_2684_, lean_object* v_format_2685_){
_start:
{
lean_object* v_res_2686_; 
v_res_2686_ = l_Lean_Fmt_Layouts_infixOperator(v_chain_2684_, v_format_2685_);
lean_dec_ref(v_format_2685_);
return v_res_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0(lean_object* v___x_2687_, lean_object* v_as_2688_, size_t v_sz_2689_, size_t v_i_2690_, lean_object* v_bs_2691_){
_start:
{
lean_object* v___x_2692_; 
v___x_2692_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___redArg(v___x_2687_, v_sz_2689_, v_i_2690_, v_bs_2691_);
return v___x_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0___boxed(lean_object* v___x_2693_, lean_object* v_as_2694_, lean_object* v_sz_2695_, lean_object* v_i_2696_, lean_object* v_bs_2697_){
_start:
{
size_t v_sz_boxed_2698_; size_t v_i_boxed_2699_; lean_object* v_res_2700_; 
v_sz_boxed_2698_ = lean_unbox_usize(v_sz_2695_);
lean_dec(v_sz_2695_);
v_i_boxed_2699_ = lean_unbox_usize(v_i_2696_);
lean_dec(v_i_2696_);
v_res_2700_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_infixOperator_spec__0(v___x_2693_, v_as_2694_, v_sz_boxed_2698_, v_i_boxed_2699_, v_bs_2697_);
lean_dec_ref(v_as_2694_);
lean_dec(v___x_2693_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object* v_lhs_2701_, lean_object* v_typeAscriptionTk_2702_, lean_object* v_rhs_2703_, lean_object* v_format_2704_){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2705_ = lean_unsigned_to_nat(3u);
v___x_2706_ = lean_mk_empty_array_with_capacity(v___x_2705_);
v___x_2707_ = lean_array_push(v___x_2706_, v_lhs_2701_);
v___x_2708_ = lean_array_push(v___x_2707_, v_typeAscriptionTk_2702_);
v___x_2709_ = lean_array_push(v___x_2708_, v_rhs_2703_);
v___x_2710_ = l_Lean_Fmt_Layouts_infixOperator(v___x_2709_, v_format_2704_);
return v___x_2710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_typeAscription___boxed(lean_object* v_lhs_2711_, lean_object* v_typeAscriptionTk_2712_, lean_object* v_rhs_2713_, lean_object* v_format_2714_){
_start:
{
lean_object* v_res_2715_; 
v_res_2715_ = l_Lean_Fmt_Layouts_typeAscription(v_lhs_2711_, v_typeAscriptionTk_2712_, v_rhs_2713_, v_format_2714_);
lean_dec_ref(v_format_2714_);
return v_res_2715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl(lean_object* v_x_2716_){
_start:
{
lean_object* v___x_2717_; 
v___x_2717_ = lean_obj_tag_nat(v_x_2716_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl___boxed(lean_object* v_x_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorIdx___impl(v_x_2718_);
lean_dec_ref(v_x_2718_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(lean_object* v_t_2720_, lean_object* v_k_2721_){
_start:
{
if (lean_obj_tag(v_t_2720_) == 0)
{
uint8_t v_spacing_2722_; uint8_t v_alwaysPropagateStickiness_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; 
v_spacing_2722_ = lean_ctor_get_uint8(v_t_2720_, 0);
v_alwaysPropagateStickiness_2723_ = lean_ctor_get_uint8(v_t_2720_, 1);
lean_dec_ref_known(v_t_2720_, 0);
v___x_2724_ = lean_box(v_spacing_2722_);
v___x_2725_ = lean_box(v_alwaysPropagateStickiness_2723_);
v___x_2726_ = lean_apply_2(v_k_2721_, v___x_2724_, v___x_2725_);
return v___x_2726_;
}
else
{
lean_object* v_sep_2727_; uint8_t v_unindentedRb_2728_; uint8_t v_stickynessKind_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v_sep_2727_ = lean_ctor_get(v_t_2720_, 0);
lean_inc_ref(v_sep_2727_);
v_unindentedRb_2728_ = lean_ctor_get_uint8(v_t_2720_, sizeof(void*)*1);
v_stickynessKind_2729_ = lean_ctor_get_uint8(v_t_2720_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_t_2720_, 1);
v___x_2730_ = lean_box(v_unindentedRb_2728_);
v___x_2731_ = lean_box(v_stickynessKind_2729_);
v___x_2732_ = lean_apply_3(v_k_2721_, v_sep_2727_, v___x_2730_, v___x_2731_);
return v___x_2732_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim(lean_object* v_motive_2733_, lean_object* v_ctorIdx_2734_, lean_object* v_t_2735_, lean_object* v_h_2736_, lean_object* v_k_2737_){
_start:
{
lean_object* v___x_2738_; 
v___x_2738_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2735_, v_k_2737_);
return v___x_2738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___boxed(lean_object* v_motive_2739_, lean_object* v_ctorIdx_2740_, lean_object* v_t_2741_, lean_object* v_h_2742_, lean_object* v_k_2743_){
_start:
{
lean_object* v_res_2744_; 
v_res_2744_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim(v_motive_2739_, v_ctorIdx_2740_, v_t_2741_, v_h_2742_, v_k_2743_);
lean_dec(v_ctorIdx_2740_);
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_dense_elim___redArg(lean_object* v_t_2745_, lean_object* v_dense_2746_){
_start:
{
lean_object* v___x_2747_; 
v___x_2747_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2745_, v_dense_2746_);
return v___x_2747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_dense_elim(lean_object* v_motive_2748_, lean_object* v_t_2749_, lean_object* v_h_2750_, lean_object* v_dense_2751_){
_start:
{
lean_object* v___x_2752_; 
v___x_2752_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2749_, v_dense_2751_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_sparse_elim___redArg(lean_object* v_t_2753_, lean_object* v_sparse_2754_){
_start:
{
lean_object* v___x_2755_; 
v___x_2755_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2753_, v_sparse_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_BracketFormat_sparse_elim(lean_object* v_motive_2756_, lean_object* v_t_2757_, lean_object* v_h_2758_, lean_object* v_sparse_2759_){
_start:
{
lean_object* v___x_2760_; 
v___x_2760_ = l_Lean_Fmt_Layouts_Types_BracketFormat_ctorElim___redArg(v_t_2757_, v_sparse_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed___lam__0(lean_object* v_lb_2761_, lean_object* v_rb_2762_, uint8_t v_isBodyAligned_2763_, lean_object* v_bodyPseudoAligned_x3f_2764_, uint8_t v___x_2765_, lean_object* v_body_2766_){
_start:
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v_doc_2773_; 
v___x_2767_ = l_Lean_Fmt_TaggedDoc_nested(v_body_2766_);
v___x_2768_ = lean_unsigned_to_nat(3u);
v___x_2769_ = lean_mk_empty_array_with_capacity(v___x_2768_);
v___x_2770_ = lean_array_push(v___x_2769_, v_lb_2761_);
v___x_2771_ = lean_array_push(v___x_2770_, v___x_2767_);
v___x_2772_ = lean_array_push(v___x_2771_, v_rb_2762_);
v_doc_2773_ = l_Lean_Fmt_Layouts_atomic(v___x_2772_);
lean_dec_ref(v___x_2772_);
if (v_isBodyAligned_2763_ == 0)
{
if (lean_obj_tag(v_bodyPseudoAligned_x3f_2764_) == 0)
{
lean_object* v___x_2774_; 
v___x_2774_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_2773_, v___x_2765_);
return v___x_2774_;
}
else
{
lean_object* v_val_2775_; uint8_t v___x_2776_; lean_object* v_doc_2777_; lean_object* v___x_2778_; 
v_val_2775_ = lean_ctor_get(v_bodyPseudoAligned_x3f_2764_, 0);
v___x_2776_ = lean_unbox(v_val_2775_);
v_doc_2777_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_2773_, v___x_2776_);
v___x_2778_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_2777_, v___x_2765_);
return v___x_2778_;
}
}
else
{
lean_object* v_doc_2779_; lean_object* v___x_2780_; 
v_doc_2779_ = l_Lean_Fmt_TaggedDoc_aligned(v_doc_2773_);
v___x_2780_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v_doc_2779_, v___x_2765_);
return v___x_2780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed___lam__0___boxed(lean_object* v_lb_2781_, lean_object* v_rb_2782_, lean_object* v_isBodyAligned_2783_, lean_object* v_bodyPseudoAligned_x3f_2784_, lean_object* v___x_2785_, lean_object* v_body_2786_){
_start:
{
uint8_t v_isBodyAligned_boxed_2787_; uint8_t v___x_702__boxed_2788_; lean_object* v_res_2789_; 
v_isBodyAligned_boxed_2787_ = lean_unbox(v_isBodyAligned_2783_);
v___x_702__boxed_2788_ = lean_unbox(v___x_2785_);
v_res_2789_ = l_Lean_Fmt_Layouts_bracketed___lam__0(v_lb_2781_, v_rb_2782_, v_isBodyAligned_boxed_2787_, v_bodyPseudoAligned_x3f_2784_, v___x_702__boxed_2788_, v_body_2786_);
lean_dec(v_bodyPseudoAligned_x3f_2784_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object* v_lb_2793_, lean_object* v_body_2794_, lean_object* v_rb_2795_, lean_object* v_format_2796_){
_start:
{
uint8_t v___x_2797_; 
v___x_2797_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_body_2794_);
if (v___x_2797_ == 0)
{
lean_object* v_doc_2798_; uint8_t v___x_2799_; 
v_doc_2798_ = lean_ctor_get(v_body_2794_, 0);
v___x_2799_ = 1;
if (lean_obj_tag(v_format_2796_) == 0)
{
uint8_t v_spacing_2800_; 
v_spacing_2800_ = lean_ctor_get_uint8(v_format_2796_, 0);
if (v_spacing_2800_ == 0)
{
uint8_t v_alwaysPropagateStickiness_2801_; uint8_t v_isBodyAligned_2802_; lean_object* v_bodyPseudoAligned_x3f_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v_f_2806_; 
v_alwaysPropagateStickiness_2801_ = lean_ctor_get_uint8(v_format_2796_, 1);
lean_dec_ref_known(v_format_2796_, 0);
lean_inc(v_doc_2798_);
v_isBodyAligned_2802_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_2798_);
lean_inc_ref(v_body_2794_);
v_bodyPseudoAligned_x3f_2803_ = l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(v_body_2794_);
v___x_2804_ = lean_box(v_isBodyAligned_2802_);
v___x_2805_ = lean_box(v___x_2799_);
lean_inc(v_bodyPseudoAligned_x3f_2803_);
lean_inc_ref(v_rb_2795_);
lean_inc_ref(v_lb_2793_);
v_f_2806_ = lean_alloc_closure((void*)(l_Lean_Fmt_Layouts_bracketed___lam__0___boxed), 6, 5);
lean_closure_set(v_f_2806_, 0, v_lb_2793_);
lean_closure_set(v_f_2806_, 1, v_rb_2795_);
lean_closure_set(v_f_2806_, 2, v___x_2804_);
lean_closure_set(v_f_2806_, 3, v_bodyPseudoAligned_x3f_2803_);
lean_closure_set(v_f_2806_, 4, v___x_2805_);
if (v_alwaysPropagateStickiness_2801_ == 0)
{
uint8_t v___x_2810_; 
lean_inc_ref(v_body_2794_);
v___x_2810_ = l_Lean_Fmt_TaggedDoc_isBracketed(v_body_2794_);
if (v___x_2810_ == 0)
{
lean_object* v___x_2811_; 
lean_dec_ref(v_f_2806_);
v___x_2811_ = l_Lean_Fmt_Layouts_bracketed___lam__0(v_lb_2793_, v_rb_2795_, v_isBodyAligned_2802_, v_bodyPseudoAligned_x3f_2803_, v___x_2799_, v_body_2794_);
lean_dec(v_bodyPseudoAligned_x3f_2803_);
return v___x_2811_;
}
else
{
lean_dec(v_bodyPseudoAligned_x3f_2803_);
lean_dec_ref(v_rb_2795_);
lean_dec_ref(v_lb_2793_);
goto v___jp_2807_;
}
}
else
{
lean_dec(v_bodyPseudoAligned_x3f_2803_);
lean_dec_ref(v_rb_2795_);
lean_dec_ref(v_lb_2793_);
goto v___jp_2807_;
}
v___jp_2807_:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = ((lean_object*)(l_Lean_Fmt_Layouts_bracketed___closed__0));
v___x_2809_ = l_Lean_Fmt_TaggedDoc_propagateStickyness(v_body_2794_, v_f_2806_, v___x_2808_);
return v___x_2809_;
}
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
lean_dec_ref_known(v_format_2796_, 0);
v___x_2812_ = l_Lean_Fmt_TaggedDoc_nested(v_body_2794_);
v___x_2813_ = lean_unsigned_to_nat(3u);
v___x_2814_ = lean_mk_empty_array_with_capacity(v___x_2813_);
v___x_2815_ = lean_array_push(v___x_2814_, v_lb_2793_);
v___x_2816_ = lean_array_push(v___x_2815_, v___x_2812_);
v___x_2817_ = lean_array_push(v___x_2816_, v_rb_2795_);
v___x_2818_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_2817_);
lean_dec_ref(v___x_2817_);
return v___x_2818_;
}
}
else
{
lean_object* v_sep_2819_; uint8_t v_unindentedRb_2820_; uint8_t v_stickynessKind_2821_; lean_object* v_sparse_2823_; lean_object* v___y_2834_; lean_object* v___y_2837_; lean_object* v___y_2849_; lean_object* v___y_2861_; lean_object* v_body_2873_; uint8_t v___x_2874_; 
v_sep_2819_ = lean_ctor_get(v_format_2796_, 0);
lean_inc_ref(v_sep_2819_);
v_unindentedRb_2820_ = lean_ctor_get_uint8(v_format_2796_, sizeof(void*)*1);
v_stickynessKind_2821_ = lean_ctor_get_uint8(v_format_2796_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_format_2796_, 1);
v_body_2873_ = l_Lean_Fmt_TaggedDoc_aligned(v_body_2794_);
v___x_2874_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_sep_2819_);
if (v___x_2874_ == 0)
{
uint8_t v___x_2875_; 
v___x_2875_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_body_2873_);
if (v___x_2875_ == 0)
{
lean_object* v_doc_2876_; lean_object* v_doc_2877_; uint8_t v___x_2878_; 
v_doc_2876_ = lean_ctor_get(v_sep_2819_, 0);
v_doc_2877_ = lean_ctor_get(v_body_2873_, 0);
lean_inc(v_doc_2877_);
lean_dec_ref(v_body_2873_);
v___x_2878_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2876_);
if (v___x_2878_ == 0)
{
uint8_t v___x_2879_; 
v___x_2879_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2877_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
lean_inc(v_doc_2876_);
v___x_2880_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2876_, v_doc_2877_);
v___x_2881_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2880_);
v___y_2861_ = v___x_2881_;
goto v___jp_2860_;
}
else
{
lean_object* v___x_2882_; 
lean_dec(v_doc_2877_);
lean_inc(v_doc_2876_);
v___x_2882_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2876_);
v___y_2861_ = v___x_2882_;
goto v___jp_2860_;
}
}
else
{
lean_object* v___x_2883_; 
v___x_2883_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2877_);
v___y_2861_ = v___x_2883_;
goto v___jp_2860_;
}
}
else
{
lean_dec_ref(v_body_2873_);
lean_inc_ref(v_sep_2819_);
v___y_2861_ = v_sep_2819_;
goto v___jp_2860_;
}
}
else
{
v___y_2861_ = v_body_2873_;
goto v___jp_2860_;
}
v___jp_2822_:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v_stickyVariant_2830_; lean_object* v_nonStickyVariant_2831_; lean_object* v___x_2832_; 
lean_inc_ref(v_sparse_2823_);
v___x_2824_ = l_Lean_Fmt_TaggedDoc_aligned(v_sparse_2823_);
v___x_2825_ = lean_unsigned_to_nat(2u);
v___x_2826_ = lean_mk_empty_array_with_capacity(v___x_2825_);
v___x_2827_ = lean_array_push(v___x_2826_, v_sparse_2823_);
v___x_2828_ = lean_array_push(v___x_2827_, v___x_2824_);
v___x_2829_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_2828_);
v_stickyVariant_2830_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_2829_, v___x_2799_);
lean_inc_ref(v_stickyVariant_2830_);
v_nonStickyVariant_2831_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_stickyVariant_2830_);
v___x_2832_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyVariant_2831_, v_stickyVariant_2830_, v_stickynessKind_2821_);
return v___x_2832_;
}
v___jp_2833_:
{
if (v_unindentedRb_2820_ == 0)
{
v_sparse_2823_ = v___y_2834_;
goto v___jp_2822_;
}
else
{
lean_object* v_sparse_2835_; 
v_sparse_2835_ = l_Lean_Fmt_TaggedDoc_unindented(v___y_2834_, v___x_2799_);
v_sparse_2823_ = v_sparse_2835_;
goto v___jp_2822_;
}
}
v___jp_2836_:
{
uint8_t v___x_2838_; 
v___x_2838_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_2837_);
if (v___x_2838_ == 0)
{
uint8_t v___x_2839_; 
v___x_2839_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_rb_2795_);
if (v___x_2839_ == 0)
{
lean_object* v_doc_2840_; lean_object* v_doc_2841_; uint8_t v___x_2842_; 
v_doc_2840_ = lean_ctor_get(v___y_2837_, 0);
lean_inc(v_doc_2840_);
lean_dec_ref(v___y_2837_);
v_doc_2841_ = lean_ctor_get(v_rb_2795_, 0);
lean_inc(v_doc_2841_);
lean_dec_ref(v_rb_2795_);
v___x_2842_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2840_);
if (v___x_2842_ == 0)
{
uint8_t v___x_2843_; 
v___x_2843_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2841_);
if (v___x_2843_ == 0)
{
lean_object* v___x_2844_; lean_object* v___x_2845_; 
v___x_2844_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2840_, v_doc_2841_);
v___x_2845_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2844_);
v___y_2834_ = v___x_2845_;
goto v___jp_2833_;
}
else
{
lean_object* v___x_2846_; 
lean_dec(v_doc_2841_);
v___x_2846_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2840_);
v___y_2834_ = v___x_2846_;
goto v___jp_2833_;
}
}
else
{
lean_object* v___x_2847_; 
lean_dec(v_doc_2840_);
v___x_2847_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2841_);
v___y_2834_ = v___x_2847_;
goto v___jp_2833_;
}
}
else
{
lean_dec_ref(v_rb_2795_);
v___y_2834_ = v___y_2837_;
goto v___jp_2833_;
}
}
else
{
lean_dec_ref(v___y_2837_);
v___y_2834_ = v_rb_2795_;
goto v___jp_2833_;
}
}
v___jp_2848_:
{
uint8_t v___x_2850_; 
v___x_2850_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_2849_);
if (v___x_2850_ == 0)
{
uint8_t v___x_2851_; 
v___x_2851_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_sep_2819_);
if (v___x_2851_ == 0)
{
lean_object* v_doc_2852_; lean_object* v_doc_2853_; uint8_t v___x_2854_; 
v_doc_2852_ = lean_ctor_get(v___y_2849_, 0);
lean_inc(v_doc_2852_);
lean_dec_ref(v___y_2849_);
v_doc_2853_ = lean_ctor_get(v_sep_2819_, 0);
lean_inc(v_doc_2853_);
lean_dec_ref(v_sep_2819_);
v___x_2854_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2852_);
if (v___x_2854_ == 0)
{
uint8_t v___x_2855_; 
v___x_2855_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2853_);
if (v___x_2855_ == 0)
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2852_, v_doc_2853_);
v___x_2857_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2856_);
v___y_2837_ = v___x_2857_;
goto v___jp_2836_;
}
else
{
lean_object* v___x_2858_; 
lean_dec(v_doc_2853_);
v___x_2858_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2852_);
v___y_2837_ = v___x_2858_;
goto v___jp_2836_;
}
}
else
{
lean_object* v___x_2859_; 
lean_dec(v_doc_2852_);
v___x_2859_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2853_);
v___y_2837_ = v___x_2859_;
goto v___jp_2836_;
}
}
else
{
lean_dec_ref(v_sep_2819_);
v___y_2837_ = v___y_2849_;
goto v___jp_2836_;
}
}
else
{
lean_dec_ref(v___y_2849_);
v___y_2837_ = v_sep_2819_;
goto v___jp_2836_;
}
}
v___jp_2860_:
{
lean_object* v___x_2862_; uint8_t v___x_2863_; 
v___x_2862_ = l_Lean_Fmt_TaggedDoc_hardNested(v___y_2861_);
v___x_2863_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_lb_2793_);
if (v___x_2863_ == 0)
{
uint8_t v___x_2864_; 
v___x_2864_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_2862_);
if (v___x_2864_ == 0)
{
lean_object* v_doc_2865_; lean_object* v_doc_2866_; uint8_t v___x_2867_; 
v_doc_2865_ = lean_ctor_get(v_lb_2793_, 0);
lean_inc(v_doc_2865_);
lean_dec_ref(v_lb_2793_);
v_doc_2866_ = lean_ctor_get(v___x_2862_, 0);
lean_inc(v_doc_2866_);
lean_dec_ref(v___x_2862_);
v___x_2867_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2865_);
if (v___x_2867_ == 0)
{
uint8_t v___x_2868_; 
v___x_2868_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_2866_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2869_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_2865_, v_doc_2866_);
v___x_2870_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2869_);
v___y_2849_ = v___x_2870_;
goto v___jp_2848_;
}
else
{
lean_object* v___x_2871_; 
lean_dec(v_doc_2866_);
v___x_2871_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2865_);
v___y_2849_ = v___x_2871_;
goto v___jp_2848_;
}
}
else
{
lean_object* v___x_2872_; 
lean_dec(v_doc_2865_);
v___x_2872_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_2866_);
v___y_2849_ = v___x_2872_;
goto v___jp_2848_;
}
}
else
{
lean_dec_ref(v___x_2862_);
v___y_2849_ = v_lb_2793_;
goto v___jp_2848_;
}
}
else
{
lean_dec_ref(v_lb_2793_);
v___y_2849_ = v___x_2862_;
goto v___jp_2848_;
}
}
}
}
else
{
lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; 
lean_dec_ref(v_format_2796_);
lean_dec_ref(v_body_2794_);
v___x_2884_ = lean_unsigned_to_nat(2u);
v___x_2885_ = lean_mk_empty_array_with_capacity(v___x_2884_);
v___x_2886_ = lean_array_push(v___x_2885_, v_lb_2793_);
v___x_2887_ = lean_array_push(v___x_2886_, v_rb_2795_);
v___x_2888_ = l_Lean_Fmt_Layouts_atomic(v___x_2887_);
lean_dec_ref(v___x_2887_);
return v___x_2888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_parens(lean_object* v_lbTk_2892_, lean_object* v_body_2893_, lean_object* v_rbTk_2894_){
_start:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; 
v___x_2895_ = ((lean_object*)(l_Lean_Fmt_Layouts_parens___closed__0));
v___x_2896_ = l_Lean_Fmt_Layouts_bracketed(v_lbTk_2892_, v_body_2893_, v_rbTk_2894_, v___x_2895_);
return v___x_2896_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0(void){
_start:
{
uint8_t v___x_2897_; uint8_t v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2897_ = 1;
v___x_2898_ = 1;
v___x_2899_ = l_Lean_Fmt_TaggedDoc_break;
v___x_2900_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
lean_ctor_set_uint8(v___x_2900_, sizeof(void*)*1, v___x_2898_);
lean_ctor_set_uint8(v___x_2900_, sizeof(void*)*1 + 1, v___x_2897_);
return v___x_2900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_parenthesizedSeq(lean_object* v_lbTk_2901_, lean_object* v_seq_2902_, lean_object* v_rbTk_2903_){
_start:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2904_ = lean_obj_once(&l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0, &l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_parenthesizedSeq___closed__0);
v___x_2905_ = l_Lean_Fmt_Layouts_bracketed(v_lbTk_2901_, v_seq_2902_, v_rbTk_2903_, v___x_2904_);
return v___x_2905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(uint8_t v_isComplex_2906_, lean_object* v_subAlts_2907_){
_start:
{
if (v_isComplex_2906_ == 0)
{
uint8_t v___x_2908_; lean_object* v___x_2909_; 
v___x_2908_ = 1;
v___x_2909_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_subAlts_2907_, v___x_2908_);
return v___x_2909_;
}
else
{
lean_object* v___x_2910_; 
v___x_2910_ = l_Lean_Fmt_Layouts_lines(v_subAlts_2907_);
return v___x_2910_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts___boxed(lean_object* v_isComplex_2911_, lean_object* v_subAlts_2912_){
_start:
{
uint8_t v_isComplex_boxed_2913_; lean_object* v_res_2914_; 
v_isComplex_boxed_2913_ = lean_unbox(v_isComplex_2911_);
v_res_2914_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(v_isComplex_boxed_2913_, v_subAlts_2912_);
lean_dec_ref(v_subAlts_2912_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(size_t v_sz_2915_, size_t v_i_2916_, lean_object* v_bs_2917_){
_start:
{
uint8_t v___x_2918_; 
v___x_2918_ = lean_usize_dec_lt(v_i_2916_, v_sz_2915_);
if (v___x_2918_ == 0)
{
return v_bs_2917_;
}
else
{
lean_object* v_v_2919_; lean_object* v___x_2920_; lean_object* v_bs_x27_2921_; lean_object* v___x_2922_; size_t v___x_2923_; size_t v___x_2924_; lean_object* v___x_2925_; 
v_v_2919_ = lean_array_uget(v_bs_2917_, v_i_2916_);
v___x_2920_ = lean_unsigned_to_nat(0u);
v_bs_x27_2921_ = lean_array_uset(v_bs_2917_, v_i_2916_, v___x_2920_);
v___x_2922_ = l_Lean_Fmt_TaggedDoc_nested(v_v_2919_);
v___x_2923_ = ((size_t)1ULL);
v___x_2924_ = lean_usize_add(v_i_2916_, v___x_2923_);
v___x_2925_ = lean_array_uset(v_bs_x27_2921_, v_i_2916_, v___x_2922_);
v_i_2916_ = v___x_2924_;
v_bs_2917_ = v___x_2925_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0___boxed(lean_object* v_sz_2927_, lean_object* v_i_2928_, lean_object* v_bs_2929_){
_start:
{
size_t v_sz_boxed_2930_; size_t v_i_boxed_2931_; lean_object* v_res_2932_; 
v_sz_boxed_2930_ = lean_unbox_usize(v_sz_2927_);
lean_dec(v_sz_2927_);
v_i_boxed_2931_ = lean_unbox_usize(v_i_2928_);
lean_dec(v_i_2928_);
v_res_2932_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(v_sz_boxed_2930_, v_i_boxed_2931_, v_bs_2929_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alt(lean_object* v_subAlts_2933_, lean_object* v_arrowTk_2934_, lean_object* v_rhs_2935_, uint8_t v_isComplex_2936_){
_start:
{
uint8_t v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; uint8_t v___y_2980_; uint8_t v___x_2994_; 
v___x_2994_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_arrowTk_2934_);
if (v___x_2994_ == 0)
{
v___y_2980_ = v___x_2994_;
goto v___jp_2979_;
}
else
{
uint8_t v___x_2995_; 
v___x_2995_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_rhs_2935_);
if (v___x_2995_ == 0)
{
v___y_2980_ = v___x_2995_;
goto v___jp_2979_;
}
else
{
lean_object* v_subAlts_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; 
lean_dec_ref(v_rhs_2935_);
lean_dec_ref(v_arrowTk_2934_);
v_subAlts_2996_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(v_isComplex_2936_, v_subAlts_2933_);
lean_dec_ref(v_subAlts_2933_);
lean_inc_ref(v_subAlts_2996_);
v___x_2997_ = l_Lean_Fmt_TaggedDoc_flattened(v_subAlts_2996_);
v___x_2998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2998_, 0, v___x_2997_);
lean_ctor_set(v___x_2998_, 1, v_subAlts_2996_);
return v___x_2998_;
}
}
v___jp_2937_:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v_lhs_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v_nonStickyDoc_2956_; lean_object* v_flat_2957_; lean_object* v___x_2958_; 
v___x_2941_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_alt_combineSubAlts(v_isComplex_2936_, v___y_2940_);
lean_dec_ref(v___y_2940_);
v___x_2942_ = lean_unsigned_to_nat(2u);
v___x_2943_ = lean_mk_empty_array_with_capacity(v___x_2942_);
lean_inc_ref_n(v___x_2943_, 2);
v___x_2944_ = lean_array_push(v___x_2943_, v___x_2941_);
v___x_2945_ = lean_array_push(v___x_2944_, v_arrowTk_2934_);
v_lhs_2946_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_2945_);
lean_dec_ref(v___x_2945_);
v___x_2947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2947_, 0, v_lhs_2946_);
v___x_2948_ = l_Lean_Fmt_TaggedDoc_nl;
lean_inc_ref(v___y_2939_);
v___x_2949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v___y_2939_);
lean_inc_ref(v___x_2947_);
v___x_2950_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_2947_, v___x_2949_);
v___x_2951_ = lean_box(0);
lean_inc_ref(v_rhs_2935_);
v___x_2952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2952_, 0, v_rhs_2935_);
v___x_2953_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2951_);
lean_ctor_set(v___x_2953_, 1, v___x_2952_);
lean_ctor_set(v___x_2953_, 2, v___x_2951_);
v___x_2954_ = lean_array_push(v___x_2943_, v___x_2950_);
v___x_2955_ = lean_array_push(v___x_2954_, v___x_2953_);
v_nonStickyDoc_2956_ = l_Lean_Fmt_TaggedDoc_combine(v___x_2955_);
lean_dec_ref(v___x_2955_);
lean_inc_ref(v_nonStickyDoc_2956_);
v_flat_2957_ = l_Lean_Fmt_TaggedDoc_flattened(v_nonStickyDoc_2956_);
v___x_2958_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_rhs_2935_);
if (lean_obj_tag(v___x_2958_) == 0)
{
lean_object* v___x_2959_; 
lean_dec_ref_known(v___x_2947_, 1);
lean_dec_ref(v___x_2943_);
v___x_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2959_, 0, v_flat_2957_);
lean_ctor_set(v___x_2959_, 1, v_nonStickyDoc_2956_);
return v___x_2959_;
}
else
{
lean_object* v_val_2960_; lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_2978_; 
v_val_2960_ = lean_ctor_get(v___x_2958_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2958_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2962_ = v___x_2958_;
v_isShared_2963_ = v_isSharedCheck_2978_;
goto v_resetjp_2961_;
}
else
{
lean_inc(v_val_2960_);
lean_dec(v___x_2958_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_2978_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v_stickyVariant_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2969_; 
v_stickyVariant_2964_ = lean_ctor_get(v_val_2960_, 0);
v___x_2965_ = l_Lean_Fmt_TaggedDoc_space;
lean_inc_ref(v___y_2939_);
v___x_2966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2965_);
lean_ctor_set(v___x_2966_, 1, v___y_2939_);
v___x_2967_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_2947_, v___x_2966_);
lean_inc_ref(v_stickyVariant_2964_);
if (v_isShared_2963_ == 0)
{
lean_ctor_set(v___x_2962_, 0, v_stickyVariant_2964_);
v___x_2969_ = v___x_2962_;
goto v_reusejp_2968_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v_stickyVariant_2964_);
v___x_2969_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2968_;
}
v_reusejp_2968_:
{
lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v_stickyDoc_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; 
v___x_2970_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2970_, 0, v___x_2951_);
lean_ctor_set(v___x_2970_, 1, v___x_2969_);
lean_ctor_set(v___x_2970_, 2, v___x_2951_);
v___x_2971_ = lean_array_push(v___x_2943_, v___x_2967_);
v___x_2972_ = lean_array_push(v___x_2971_, v___x_2970_);
v_stickyDoc_2973_ = l_Lean_Fmt_TaggedDoc_combine(v___x_2972_);
lean_dec_ref(v___x_2972_);
v___x_2974_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v_val_2960_, v___y_2938_);
lean_dec(v_val_2960_);
v___x_2975_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_nonStickyDoc_2956_, v_stickyDoc_2973_, v___x_2974_);
lean_dec(v___x_2974_);
v___x_2976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2976_, 0, v_flat_2957_);
lean_ctor_set(v___x_2976_, 1, v___x_2975_);
return v___x_2976_;
}
}
}
}
v___jp_2979_:
{
lean_object* v___x_2981_; size_t v_sz_2982_; size_t v___x_2983_; lean_object* v_subAlts_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; uint8_t v___x_2988_; 
v___x_2981_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v_sz_2982_ = lean_array_size(v_subAlts_2933_);
v___x_2983_ = ((size_t)0ULL);
v_subAlts_2984_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alt_spec__0(v_sz_2982_, v___x_2983_, v_subAlts_2933_);
v___x_2985_ = lean_array_get_size(v_subAlts_2984_);
v___x_2986_ = lean_unsigned_to_nat(1u);
v___x_2987_ = lean_nat_sub(v___x_2985_, v___x_2986_);
v___x_2988_ = lean_nat_dec_lt(v___x_2987_, v___x_2985_);
if (v___x_2988_ == 0)
{
lean_dec(v___x_2987_);
v___y_2938_ = v___y_2980_;
v___y_2939_ = v___x_2981_;
v___y_2940_ = v_subAlts_2984_;
goto v___jp_2937_;
}
else
{
lean_object* v_v_2989_; lean_object* v___x_2990_; lean_object* v_xs_x27_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; 
v_v_2989_ = lean_array_fget(v_subAlts_2984_, v___x_2987_);
v___x_2990_ = lean_box(0);
v_xs_x27_2991_ = lean_array_fset(v_subAlts_2984_, v___x_2987_, v___x_2990_);
v___x_2992_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_2989_);
v___x_2993_ = lean_array_fset(v_xs_x27_2991_, v___x_2987_, v___x_2992_);
lean_dec(v___x_2987_);
v___y_2938_ = v___y_2980_;
v___y_2939_ = v___x_2981_;
v___y_2940_ = v___x_2993_;
goto v___jp_2937_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alt___boxed(lean_object* v_subAlts_2999_, lean_object* v_arrowTk_3000_, lean_object* v_rhs_3001_, lean_object* v_isComplex_3002_){
_start:
{
uint8_t v_isComplex_boxed_3003_; lean_object* v_res_3004_; 
v_isComplex_boxed_3003_ = lean_unbox(v_isComplex_3002_);
v_res_3004_ = l_Lean_Fmt_Layouts_alt(v_subAlts_2999_, v_arrowTk_3000_, v_rhs_3001_, v_isComplex_boxed_3003_);
return v_res_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(size_t v_sz_3005_, size_t v_i_3006_, lean_object* v_bs_3007_){
_start:
{
uint8_t v___x_3008_; 
v___x_3008_ = lean_usize_dec_lt(v_i_3006_, v_sz_3005_);
if (v___x_3008_ == 0)
{
return v_bs_3007_;
}
else
{
lean_object* v_v_3009_; lean_object* v_nonFlat_3010_; lean_object* v___x_3011_; lean_object* v_bs_x27_3012_; size_t v___x_3013_; size_t v___x_3014_; lean_object* v___x_3015_; 
v_v_3009_ = lean_array_uget_borrowed(v_bs_3007_, v_i_3006_);
v_nonFlat_3010_ = lean_ctor_get(v_v_3009_, 1);
lean_inc_ref(v_nonFlat_3010_);
v___x_3011_ = lean_unsigned_to_nat(0u);
v_bs_x27_3012_ = lean_array_uset(v_bs_3007_, v_i_3006_, v___x_3011_);
v___x_3013_ = ((size_t)1ULL);
v___x_3014_ = lean_usize_add(v_i_3006_, v___x_3013_);
v___x_3015_ = lean_array_uset(v_bs_x27_3012_, v_i_3006_, v_nonFlat_3010_);
v_i_3006_ = v___x_3014_;
v_bs_3007_ = v___x_3015_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0___boxed(lean_object* v_sz_3017_, lean_object* v_i_3018_, lean_object* v_bs_3019_){
_start:
{
size_t v_sz_boxed_3020_; size_t v_i_boxed_3021_; lean_object* v_res_3022_; 
v_sz_boxed_3020_ = lean_unbox_usize(v_sz_3017_);
lean_dec(v_sz_3017_);
v_i_boxed_3021_ = lean_unbox_usize(v_i_3018_);
lean_dec(v_i_3018_);
v_res_3022_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(v_sz_boxed_3020_, v_i_boxed_3021_, v_bs_3019_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(lean_object* v_as_3023_, size_t v_sz_3024_, size_t v_i_3025_, lean_object* v_b_3026_){
_start:
{
uint8_t v___x_3027_; 
v___x_3027_ = lean_usize_dec_lt(v_i_3025_, v_sz_3024_);
if (v___x_3027_ == 0)
{
return v_b_3026_;
}
else
{
lean_object* v_snd_3028_; lean_object* v_fst_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3074_; 
v_snd_3028_ = lean_ctor_get(v_b_3026_, 1);
v_fst_3029_ = lean_ctor_get(v_b_3026_, 0);
v_isSharedCheck_3074_ = !lean_is_exclusive(v_b_3026_);
if (v_isSharedCheck_3074_ == 0)
{
v___x_3031_ = v_b_3026_;
v_isShared_3032_ = v_isSharedCheck_3074_;
goto v_resetjp_3030_;
}
else
{
lean_inc(v_snd_3028_);
lean_inc(v_fst_3029_);
lean_dec(v_b_3026_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3074_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v_fst_3033_; lean_object* v_snd_3034_; lean_object* v___x_3036_; uint8_t v_isShared_3037_; uint8_t v_isSharedCheck_3073_; 
v_fst_3033_ = lean_ctor_get(v_snd_3028_, 0);
v_snd_3034_ = lean_ctor_get(v_snd_3028_, 1);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_snd_3028_);
if (v_isSharedCheck_3073_ == 0)
{
v___x_3036_ = v_snd_3028_;
v_isShared_3037_ = v_isSharedCheck_3073_;
goto v_resetjp_3035_;
}
else
{
lean_inc(v_snd_3034_);
lean_inc(v_fst_3033_);
lean_dec(v_snd_3028_);
v___x_3036_ = lean_box(0);
v_isShared_3037_ = v_isSharedCheck_3073_;
goto v_resetjp_3035_;
}
v_resetjp_3035_:
{
lean_object* v_a_3038_; lean_object* v___y_3040_; 
v_a_3038_ = lean_array_uget_borrowed(v_as_3023_, v_i_3025_);
if (lean_obj_tag(v_fst_3033_) == 0)
{
lean_object* v_flatSuffix_3066_; 
v_flatSuffix_3066_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_3040_ = v_flatSuffix_3066_;
goto v___jp_3039_;
}
else
{
lean_object* v_val_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v_val_3067_ = lean_ctor_get(v_fst_3033_, 0);
lean_inc(v_val_3067_);
lean_dec_ref_known(v_fst_3033_, 1);
v___x_3068_ = lean_unsigned_to_nat(2u);
v___x_3069_ = lean_mk_empty_array_with_capacity(v___x_3068_);
v___x_3070_ = lean_array_push(v___x_3069_, v_val_3067_);
lean_inc(v_fst_3029_);
v___x_3071_ = lean_array_push(v___x_3070_, v_fst_3029_);
v___x_3072_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3071_);
v___y_3040_ = v___x_3072_;
goto v___jp_3039_;
}
v___jp_3039_:
{
lean_object* v_flat_3041_; lean_object* v_nonFlat_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3058_; 
v_flat_3041_ = lean_ctor_get(v_a_3038_, 0);
v_nonFlat_3042_ = lean_ctor_get(v_a_3038_, 1);
v___x_3043_ = lean_unsigned_to_nat(2u);
v___x_3044_ = lean_mk_empty_array_with_capacity(v___x_3043_);
lean_inc_ref(v_nonFlat_3042_);
lean_inc_ref_n(v___x_3044_, 2);
v___x_3045_ = lean_array_push(v___x_3044_, v_nonFlat_3042_);
v___x_3046_ = lean_array_push(v___x_3045_, v___y_3040_);
v___x_3047_ = l_Lean_Fmt_Layouts_lines(v___x_3046_);
lean_dec_ref(v___x_3046_);
lean_inc_ref(v_flat_3041_);
v___x_3048_ = lean_array_push(v___x_3044_, v_flat_3041_);
lean_inc_ref(v___x_3048_);
v___x_3049_ = lean_array_push(v___x_3048_, v_snd_3034_);
v___x_3050_ = l_Lean_Fmt_Layouts_lines(v___x_3049_);
lean_dec_ref(v___x_3049_);
v___x_3051_ = lean_array_push(v___x_3044_, v___x_3050_);
lean_inc_ref(v___x_3047_);
v___x_3052_ = lean_array_push(v___x_3051_, v___x_3047_);
v___x_3053_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3052_);
v___x_3054_ = lean_array_push(v___x_3048_, v_fst_3029_);
v___x_3055_ = l_Lean_Fmt_Layouts_lines(v___x_3054_);
lean_dec_ref(v___x_3054_);
v___x_3056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3056_, 0, v___x_3047_);
if (v_isShared_3037_ == 0)
{
lean_ctor_set(v___x_3036_, 1, v___x_3053_);
lean_ctor_set(v___x_3036_, 0, v___x_3056_);
v___x_3058_ = v___x_3036_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v___x_3053_);
v___x_3058_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
lean_object* v___x_3060_; 
if (v_isShared_3032_ == 0)
{
lean_ctor_set(v___x_3031_, 1, v___x_3058_);
lean_ctor_set(v___x_3031_, 0, v___x_3055_);
v___x_3060_ = v___x_3031_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v___x_3055_);
lean_ctor_set(v_reuseFailAlloc_3064_, 1, v___x_3058_);
v___x_3060_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
size_t v___x_3061_; size_t v___x_3062_; 
v___x_3061_ = ((size_t)1ULL);
v___x_3062_ = lean_usize_add(v_i_3025_, v___x_3061_);
v_i_3025_ = v___x_3062_;
v_b_3026_ = v___x_3060_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1___boxed(lean_object* v_as_3075_, lean_object* v_sz_3076_, lean_object* v_i_3077_, lean_object* v_b_3078_){
_start:
{
size_t v_sz_boxed_3079_; size_t v_i_boxed_3080_; lean_object* v_res_3081_; 
v_sz_boxed_3079_ = lean_unbox_usize(v_sz_3076_);
lean_dec(v_sz_3076_);
v_i_boxed_3080_ = lean_unbox_usize(v_i_3077_);
lean_dec(v_i_3077_);
v_res_3081_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(v_as_3075_, v_sz_boxed_3079_, v_i_boxed_3080_, v_b_3078_);
lean_dec_ref(v_as_3075_);
return v_res_3081_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_alts___closed__0(void){
_start:
{
lean_object* v_flatSuffix_3082_; lean_object* v_middle_x3f_3083_; lean_object* v___x_3084_; 
v_flatSuffix_3082_ = l_Lean_Fmt_TaggedDoc_empty;
v_middle_x3f_3083_ = lean_box(0);
v___x_3084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3084_, 0, v_middle_x3f_3083_);
lean_ctor_set(v___x_3084_, 1, v_flatSuffix_3082_);
return v___x_3084_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_alts___closed__1(void){
_start:
{
lean_object* v___x_3085_; lean_object* v_flatSuffix_3086_; lean_object* v___x_3087_; 
v___x_3085_ = lean_obj_once(&l_Lean_Fmt_Layouts_alts___closed__0, &l_Lean_Fmt_Layouts_alts___closed__0_once, _init_l_Lean_Fmt_Layouts_alts___closed__0);
v_flatSuffix_3086_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_3087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3087_, 0, v_flatSuffix_3086_);
lean_ctor_set(v___x_3087_, 1, v___x_3085_);
return v___x_3087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alts(lean_object* v_alts_3088_, uint8_t v_allowFlattenedAlts_3089_){
_start:
{
if (v_allowFlattenedAlts_3089_ == 0)
{
size_t v_sz_3090_; size_t v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
v_sz_3090_ = lean_array_size(v_alts_3088_);
v___x_3091_ = ((size_t)0ULL);
v___x_3092_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_alts_spec__0(v_sz_3090_, v___x_3091_, v_alts_3088_);
v___x_3093_ = l_Lean_Fmt_Layouts_lines(v___x_3092_);
lean_dec_ref(v___x_3092_);
v___x_3094_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_3093_);
return v___x_3094_;
}
else
{
lean_object* v___x_3095_; lean_object* v___x_3096_; size_t v_sz_3097_; size_t v___x_3098_; lean_object* v___x_3099_; lean_object* v_snd_3100_; lean_object* v_snd_3101_; lean_object* v___x_3102_; 
v___x_3095_ = l_Array_reverse___redArg(v_alts_3088_);
v___x_3096_ = lean_obj_once(&l_Lean_Fmt_Layouts_alts___closed__1, &l_Lean_Fmt_Layouts_alts___closed__1_once, _init_l_Lean_Fmt_Layouts_alts___closed__1);
v_sz_3097_ = lean_array_size(v___x_3095_);
v___x_3098_ = ((size_t)0ULL);
v___x_3099_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Layouts_alts_spec__1(v___x_3095_, v_sz_3097_, v___x_3098_, v___x_3096_);
lean_dec_ref(v___x_3095_);
v_snd_3100_ = lean_ctor_get(v___x_3099_, 1);
lean_inc(v_snd_3100_);
lean_dec_ref(v___x_3099_);
v_snd_3101_ = lean_ctor_get(v_snd_3100_, 1);
lean_inc(v_snd_3101_);
lean_dec(v_snd_3100_);
v___x_3102_ = l_Lean_Fmt_TaggedDoc_withPosition(v_snd_3101_);
return v___x_3102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_alts___boxed(lean_object* v_alts_3103_, lean_object* v_allowFlattenedAlts_3104_){
_start:
{
uint8_t v_allowFlattenedAlts_boxed_3105_; lean_object* v_res_3106_; 
v_allowFlattenedAlts_boxed_3105_ = lean_unbox(v_allowFlattenedAlts_3104_);
v_res_3106_ = l_Lean_Fmt_Layouts_alts(v_alts_3103_, v_allowFlattenedAlts_boxed_3105_);
return v_res_3106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl(uint8_t v_x_3107_){
_start:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; 
v___x_3108_ = lean_box(v_x_3107_);
v___x_3109_ = lean_obj_tag_nat(v___x_3108_);
lean_dec(v___x_3108_);
return v___x_3109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl___boxed(lean_object* v_x_3110_){
_start:
{
uint8_t v_x_4__boxed_3111_; lean_object* v_res_3112_; 
v_x_4__boxed_3111_ = lean_unbox(v_x_3110_);
v_res_3112_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorIdx___impl(v_x_4__boxed_3111_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg(lean_object* v_k_3113_){
_start:
{
lean_inc(v_k_3113_);
return v_k_3113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg___boxed(lean_object* v_k_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___redArg(v_k_3114_);
lean_dec(v_k_3114_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim(lean_object* v_motive_3116_, lean_object* v_ctorIdx_3117_, uint8_t v_t_3118_, lean_object* v_h_3119_, lean_object* v_k_3120_){
_start:
{
lean_inc(v_k_3120_);
return v_k_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim___boxed(lean_object* v_motive_3121_, lean_object* v_ctorIdx_3122_, lean_object* v_t_3123_, lean_object* v_h_3124_, lean_object* v_k_3125_){
_start:
{
uint8_t v_t_boxed_3126_; lean_object* v_res_3127_; 
v_t_boxed_3126_ = lean_unbox(v_t_3123_);
v_res_3127_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_ctorElim(v_motive_3121_, v_ctorIdx_3122_, v_t_boxed_3126_, v_h_3124_, v_k_3125_);
lean_dec(v_k_3125_);
lean_dec(v_ctorIdx_3122_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg(lean_object* v_sticky_3128_){
_start:
{
lean_inc(v_sticky_3128_);
return v_sticky_3128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3129_){
_start:
{
lean_object* v_res_3130_; 
v_res_3130_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___redArg(v_sticky_3129_);
lean_dec(v_sticky_3129_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim(lean_object* v_motive_3131_, uint8_t v_t_3132_, lean_object* v_h_3133_, lean_object* v_sticky_3134_){
_start:
{
lean_inc(v_sticky_3134_);
return v_sticky_3134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim___boxed(lean_object* v_motive_3135_, lean_object* v_t_3136_, lean_object* v_h_3137_, lean_object* v_sticky_3138_){
_start:
{
uint8_t v_t_boxed_3139_; lean_object* v_res_3140_; 
v_t_boxed_3139_ = lean_unbox(v_t_3136_);
v_res_3140_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_sticky_elim(v_motive_3135_, v_t_boxed_3139_, v_h_3137_, v_sticky_3138_);
lean_dec(v_sticky_3138_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3141_){
_start:
{
lean_inc(v_nonSticky_3141_);
return v_nonSticky_3141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3142_){
_start:
{
lean_object* v_res_3143_; 
v_res_3143_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___redArg(v_nonSticky_3142_);
lean_dec(v_nonSticky_3142_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim(lean_object* v_motive_3144_, uint8_t v_t_3145_, lean_object* v_h_3146_, lean_object* v_nonSticky_3147_){
_start:
{
lean_inc(v_nonSticky_3147_);
return v_nonSticky_3147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim___boxed(lean_object* v_motive_3148_, lean_object* v_t_3149_, lean_object* v_h_3150_, lean_object* v_nonSticky_3151_){
_start:
{
uint8_t v_t_boxed_3152_; lean_object* v_res_3153_; 
v_t_boxed_3152_ = lean_unbox(v_t_3149_);
v_res_3153_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSeqFormat_nonSticky_elim(v_motive_3148_, v_t_boxed_3152_, v_h_3150_, v_nonSticky_3151_);
lean_dec(v_nonSticky_3151_);
return v_res_3153_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0(void){
_start:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3154_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_3155_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_3156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3156_, 0, v___x_3155_);
lean_ctor_set(v___x_3156_, 1, v___x_3154_);
return v___x_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object* v_keywordTk_3157_, lean_object* v_seq_3158_, uint8_t v_format_3159_){
_start:
{
lean_object* v___x_3160_; uint8_t v___x_3161_; lean_object* v_doc_3162_; 
v___x_3160_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3161_ = 1;
v_doc_3162_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_keywordTk_3157_, v___x_3160_, v_seq_3158_, v___x_3161_);
if (v_format_3159_ == 0)
{
lean_object* v___x_3163_; uint8_t v___x_3164_; lean_object* v___x_3165_; 
lean_inc_ref(v_doc_3162_);
v___x_3163_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_doc_3162_);
v___x_3164_ = 1;
v___x_3165_ = l_Lean_Fmt_TaggedDoc_sticky(v___x_3163_, v_doc_3162_, v___x_3164_);
return v___x_3165_;
}
else
{
lean_object* v___x_3166_; 
v___x_3166_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_doc_3162_);
return v___x_3166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq___boxed(lean_object* v_keywordTk_3167_, lean_object* v_seq_3168_, lean_object* v_format_3169_){
_start:
{
uint8_t v_format_boxed_3170_; lean_object* v_res_3171_; 
v_format_boxed_3170_ = lean_unbox(v_format_3169_);
v_res_3171_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_keywordTk_3167_, v_seq_3168_, v_format_boxed_3170_);
return v_res_3171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl(uint8_t v_x_3172_){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3173_ = lean_box(v_x_3172_);
v___x_3174_ = lean_obj_tag_nat(v___x_3173_);
lean_dec(v___x_3173_);
return v___x_3174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl___boxed(lean_object* v_x_3175_){
_start:
{
uint8_t v_x_4__boxed_3176_; lean_object* v_res_3177_; 
v_x_4__boxed_3176_ = lean_unbox(v_x_3175_);
v_res_3177_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorIdx___impl(v_x_4__boxed_3176_);
return v_res_3177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg(lean_object* v_k_3178_){
_start:
{
lean_inc(v_k_3178_);
return v_k_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg___boxed(lean_object* v_k_3179_){
_start:
{
lean_object* v_res_3180_; 
v_res_3180_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___redArg(v_k_3179_);
lean_dec(v_k_3179_);
return v_res_3180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim(lean_object* v_motive_3181_, lean_object* v_ctorIdx_3182_, uint8_t v_t_3183_, lean_object* v_h_3184_, lean_object* v_k_3185_){
_start:
{
lean_inc(v_k_3185_);
return v_k_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim___boxed(lean_object* v_motive_3186_, lean_object* v_ctorIdx_3187_, lean_object* v_t_3188_, lean_object* v_h_3189_, lean_object* v_k_3190_){
_start:
{
uint8_t v_t_boxed_3191_; lean_object* v_res_3192_; 
v_t_boxed_3191_ = lean_unbox(v_t_3188_);
v_res_3192_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_ctorElim(v_motive_3186_, v_ctorIdx_3187_, v_t_boxed_3191_, v_h_3189_, v_k_3190_);
lean_dec(v_k_3190_);
lean_dec(v_ctorIdx_3187_);
return v_res_3192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg(lean_object* v_sticky_3193_){
_start:
{
lean_inc(v_sticky_3193_);
return v_sticky_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___redArg(v_sticky_3194_);
lean_dec(v_sticky_3194_);
return v_res_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim(lean_object* v_motive_3196_, uint8_t v_t_3197_, lean_object* v_h_3198_, lean_object* v_sticky_3199_){
_start:
{
lean_inc(v_sticky_3199_);
return v_sticky_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim___boxed(lean_object* v_motive_3200_, lean_object* v_t_3201_, lean_object* v_h_3202_, lean_object* v_sticky_3203_){
_start:
{
uint8_t v_t_boxed_3204_; lean_object* v_res_3205_; 
v_t_boxed_3204_ = lean_unbox(v_t_3201_);
v_res_3205_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_sticky_elim(v_motive_3200_, v_t_boxed_3204_, v_h_3202_, v_sticky_3203_);
lean_dec(v_sticky_3203_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3206_){
_start:
{
lean_inc(v_nonSticky_3206_);
return v_nonSticky_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3207_){
_start:
{
lean_object* v_res_3208_; 
v_res_3208_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___redArg(v_nonSticky_3207_);
lean_dec(v_nonSticky_3207_);
return v_res_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim(lean_object* v_motive_3209_, uint8_t v_t_3210_, lean_object* v_h_3211_, lean_object* v_nonSticky_3212_){
_start:
{
lean_inc(v_nonSticky_3212_);
return v_nonSticky_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim___boxed(lean_object* v_motive_3213_, lean_object* v_t_3214_, lean_object* v_h_3215_, lean_object* v_nonSticky_3216_){
_start:
{
uint8_t v_t_boxed_3217_; lean_object* v_res_3218_; 
v_t_boxed_3217_ = lean_unbox(v_t_3214_);
v_res_3218_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedTermFormat_nonSticky_elim(v_motive_3213_, v_t_boxed_3217_, v_h_3215_, v_nonSticky_3216_);
lean_dec(v_nonSticky_3216_);
return v_res_3218_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0(void){
_start:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3219_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_3220_ = l_Lean_Fmt_TaggedDoc_space;
v___x_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
lean_ctor_set(v___x_3221_, 1, v___x_3219_);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object* v_keyword_3222_, lean_object* v_term_3223_, uint8_t v_format_3224_){
_start:
{
uint8_t v___x_3225_; 
v___x_3225_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_term_3223_);
if (v___x_3225_ == 0)
{
uint8_t v___x_3226_; lean_object* v___y_3228_; uint8_t v___x_3260_; 
v___x_3226_ = 1;
lean_inc_ref(v_term_3223_);
v___x_3260_ = l_Lean_Fmt_Layouts_permitDenseLayout(v_term_3223_, v___x_3225_);
if (v___x_3260_ == 0)
{
lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
lean_inc_ref(v_keyword_3222_);
v___x_3261_ = l_Lean_Fmt_TaggedDoc_hardNested(v_keyword_3222_);
v___x_3262_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
lean_inc_ref(v_term_3223_);
v___x_3263_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3261_, v___x_3262_, v_term_3223_, v___x_3226_);
v___x_3264_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3263_);
v___y_3228_ = v___x_3264_;
goto v___jp_3227_;
}
else
{
lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; 
lean_inc_ref(v_keyword_3222_);
v___x_3265_ = l_Lean_Fmt_TaggedDoc_hardNested(v_keyword_3222_);
v___x_3266_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0);
lean_inc_ref(v_term_3223_);
v___x_3267_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3265_, v___x_3266_, v_term_3223_, v___x_3226_);
v___y_3228_ = v___x_3267_;
goto v___jp_3227_;
}
v___jp_3227_:
{
if (v_format_3224_ == 0)
{
lean_object* v___x_3229_; 
lean_inc_ref(v_term_3223_);
v___x_3229_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_term_3223_);
if (lean_obj_tag(v___x_3229_) == 0)
{
lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; uint8_t v___x_3233_; lean_object* v___x_3234_; 
v___x_3230_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3222_);
v___x_3231_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3232_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3230_, v___x_3231_, v_term_3223_, v___x_3226_);
v___x_3233_ = 0;
v___x_3234_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_3228_, v___x_3232_, v___x_3233_);
return v___x_3234_;
}
else
{
lean_object* v_val_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3259_; 
v_val_3235_ = lean_ctor_get(v___x_3229_, 0);
v_isSharedCheck_3259_ = !lean_is_exclusive(v___x_3229_);
if (v_isSharedCheck_3259_ == 0)
{
v___x_3237_ = v___x_3229_;
v_isShared_3238_ = v_isSharedCheck_3259_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_val_3235_);
lean_dec(v___x_3229_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3259_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
uint8_t v_kind_3239_; 
v_kind_3239_ = lean_ctor_get_uint8(v_val_3235_, sizeof(void*)*1);
lean_dec(v_val_3235_);
if (v_kind_3239_ == 1)
{
lean_object* v___x_3240_; lean_object* v___x_3242_; 
v___x_3240_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3222_);
if (v_isShared_3238_ == 0)
{
lean_ctor_set(v___x_3237_, 0, v___x_3240_);
v___x_3242_ = v___x_3237_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v___x_3240_);
v___x_3242_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3243_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3244_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3242_, v___x_3243_);
v___x_3245_ = lean_box(0);
v___x_3246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3246_, 0, v_term_3223_);
v___x_3247_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3245_);
lean_ctor_set(v___x_3247_, 1, v___x_3246_);
lean_ctor_set(v___x_3247_, 2, v___x_3245_);
v___x_3248_ = lean_unsigned_to_nat(2u);
v___x_3249_ = lean_mk_empty_array_with_capacity(v___x_3248_);
v___x_3250_ = lean_array_push(v___x_3249_, v___x_3244_);
v___x_3251_ = lean_array_push(v___x_3250_, v___x_3247_);
v___x_3252_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3251_);
lean_dec_ref(v___x_3251_);
v___x_3253_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_3228_, v___x_3252_, v_kind_3239_);
return v___x_3253_;
}
}
else
{
lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; 
lean_del_object(v___x_3237_);
v___x_3255_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3222_);
v___x_3256_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3257_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_3255_, v___x_3256_, v_term_3223_, v___x_3226_);
v___x_3258_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_3228_, v___x_3257_, v_kind_3239_);
return v___x_3258_;
}
}
}
}
else
{
lean_dec_ref(v_term_3223_);
lean_dec_ref(v_keyword_3222_);
return v___y_3228_;
}
}
}
else
{
uint8_t v___x_3268_; 
lean_dec_ref(v_term_3223_);
v___x_3268_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_keyword_3222_);
if (v___x_3268_ == 0)
{
if (v_format_3224_ == 0)
{
lean_object* v___x_3269_; uint8_t v___x_3270_; lean_object* v___x_3271_; 
lean_inc_ref(v_keyword_3222_);
v___x_3269_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3222_);
v___x_3270_ = 0;
v___x_3271_ = l_Lean_Fmt_TaggedDoc_sticky(v_keyword_3222_, v___x_3269_, v___x_3270_);
return v___x_3271_;
}
else
{
return v_keyword_3222_;
}
}
else
{
lean_object* v___x_3272_; 
lean_dec_ref(v_keyword_3222_);
v___x_3272_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_3272_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm___boxed(lean_object* v_keyword_3273_, lean_object* v_term_3274_, lean_object* v_format_3275_){
_start:
{
uint8_t v_format_boxed_3276_; lean_object* v_res_3277_; 
v_format_boxed_3276_ = lean_unbox(v_format_3275_);
v_res_3277_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_keyword_3273_, v_term_3274_, v_format_boxed_3276_);
return v_res_3277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl(uint8_t v_x_3278_){
_start:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; 
v___x_3279_ = lean_box(v_x_3278_);
v___x_3280_ = lean_obj_tag_nat(v___x_3279_);
lean_dec(v___x_3279_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl___boxed(lean_object* v_x_3281_){
_start:
{
uint8_t v_x_4__boxed_3282_; lean_object* v_res_3283_; 
v_x_4__boxed_3282_ = lean_unbox(v_x_3281_);
v_res_3283_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorIdx___impl(v_x_4__boxed_3282_);
return v_res_3283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg(lean_object* v_k_3284_){
_start:
{
lean_inc(v_k_3284_);
return v_k_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg___boxed(lean_object* v_k_3285_){
_start:
{
lean_object* v_res_3286_; 
v_res_3286_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___redArg(v_k_3285_);
lean_dec(v_k_3285_);
return v_res_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim(lean_object* v_motive_3287_, lean_object* v_ctorIdx_3288_, uint8_t v_t_3289_, lean_object* v_h_3290_, lean_object* v_k_3291_){
_start:
{
lean_inc(v_k_3291_);
return v_k_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim___boxed(lean_object* v_motive_3292_, lean_object* v_ctorIdx_3293_, lean_object* v_t_3294_, lean_object* v_h_3295_, lean_object* v_k_3296_){
_start:
{
uint8_t v_t_boxed_3297_; lean_object* v_res_3298_; 
v_t_boxed_3297_ = lean_unbox(v_t_3294_);
v_res_3298_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_ctorElim(v_motive_3292_, v_ctorIdx_3293_, v_t_boxed_3297_, v_h_3295_, v_k_3296_);
lean_dec(v_k_3296_);
lean_dec(v_ctorIdx_3293_);
return v_res_3298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg(lean_object* v_sticky_3299_){
_start:
{
lean_inc(v_sticky_3299_);
return v_sticky_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3300_){
_start:
{
lean_object* v_res_3301_; 
v_res_3301_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___redArg(v_sticky_3300_);
lean_dec(v_sticky_3300_);
return v_res_3301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim(lean_object* v_motive_3302_, uint8_t v_t_3303_, lean_object* v_h_3304_, lean_object* v_sticky_3305_){
_start:
{
lean_inc(v_sticky_3305_);
return v_sticky_3305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim___boxed(lean_object* v_motive_3306_, lean_object* v_t_3307_, lean_object* v_h_3308_, lean_object* v_sticky_3309_){
_start:
{
uint8_t v_t_boxed_3310_; lean_object* v_res_3311_; 
v_t_boxed_3310_ = lean_unbox(v_t_3307_);
v_res_3311_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_sticky_elim(v_motive_3306_, v_t_boxed_3310_, v_h_3308_, v_sticky_3309_);
lean_dec(v_sticky_3309_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3312_){
_start:
{
lean_inc(v_nonSticky_3312_);
return v_nonSticky_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3313_){
_start:
{
lean_object* v_res_3314_; 
v_res_3314_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___redArg(v_nonSticky_3313_);
lean_dec(v_nonSticky_3313_);
return v_res_3314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim(lean_object* v_motive_3315_, uint8_t v_t_3316_, lean_object* v_h_3317_, lean_object* v_nonSticky_3318_){
_start:
{
lean_inc(v_nonSticky_3318_);
return v_nonSticky_3318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim___boxed(lean_object* v_motive_3319_, lean_object* v_t_3320_, lean_object* v_h_3321_, lean_object* v_nonSticky_3322_){
_start:
{
uint8_t v_t_boxed_3323_; lean_object* v_res_3324_; 
v_t_boxed_3323_ = lean_unbox(v_t_3320_);
v_res_3324_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedAltsFormat_nonSticky_elim(v_motive_3319_, v_t_boxed_3323_, v_h_3321_, v_nonSticky_3322_);
lean_dec(v_nonSticky_3322_);
return v_res_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts(lean_object* v_keyword_3325_, lean_object* v_alts_3326_, uint8_t v_format_3327_){
_start:
{
uint8_t v___x_3328_; lean_object* v_alts_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v_nonStickyDoc_3334_; 
v___x_3328_ = 1;
v_alts_3329_ = l_Lean_Fmt_Layouts_alts(v_alts_3326_, v___x_3328_);
v___x_3330_ = lean_unsigned_to_nat(2u);
v___x_3331_ = lean_mk_empty_array_with_capacity(v___x_3330_);
lean_inc_ref(v_keyword_3325_);
lean_inc_ref(v___x_3331_);
v___x_3332_ = lean_array_push(v___x_3331_, v_keyword_3325_);
lean_inc_ref(v_alts_3329_);
v___x_3333_ = lean_array_push(v___x_3332_, v_alts_3329_);
v_nonStickyDoc_3334_ = l_Lean_Fmt_Layouts_lines(v___x_3333_);
lean_dec_ref(v___x_3333_);
if (v_format_3327_ == 0)
{
lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v_stickyDoc_3338_; uint8_t v___x_3339_; lean_object* v___x_3340_; 
v___x_3335_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3325_);
v___x_3336_ = lean_array_push(v___x_3331_, v___x_3335_);
v___x_3337_ = lean_array_push(v___x_3336_, v_alts_3329_);
v_stickyDoc_3338_ = l_Lean_Fmt_Layouts_lines(v___x_3337_);
lean_dec_ref(v___x_3337_);
v___x_3339_ = 0;
v___x_3340_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyDoc_3334_, v_stickyDoc_3338_, v___x_3339_);
return v___x_3340_;
}
else
{
lean_dec_ref(v___x_3331_);
lean_dec_ref(v_alts_3329_);
lean_dec_ref(v_keyword_3325_);
return v_nonStickyDoc_3334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts___boxed(lean_object* v_keyword_3341_, lean_object* v_alts_3342_, lean_object* v_format_3343_){
_start:
{
uint8_t v_format_boxed_3344_; lean_object* v_res_3345_; 
v_format_boxed_3344_ = lean_unbox(v_format_3343_);
v_res_3345_ = l_Lean_Fmt_Layouts_keywordPrefixedAlts(v_keyword_3341_, v_alts_3342_, v_format_boxed_3344_);
return v_res_3345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl(lean_object* v_x_3346_){
_start:
{
lean_object* v___x_3347_; 
v___x_3347_ = lean_obj_tag_nat(v_x_3346_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl___boxed(lean_object* v_x_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorIdx___impl(v_x_3348_);
lean_dec_ref(v_x_3348_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(lean_object* v_t_3350_, lean_object* v_k_3351_){
_start:
{
lean_object* v_sepArrayFormat_3352_; lean_object* v___x_3353_; 
v_sepArrayFormat_3352_ = lean_ctor_get(v_t_3350_, 0);
lean_inc_ref(v_sepArrayFormat_3352_);
lean_dec_ref(v_t_3350_);
v___x_3353_ = lean_apply_1(v_k_3351_, v_sepArrayFormat_3352_);
return v___x_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim(lean_object* v_motive_3354_, lean_object* v_ctorIdx_3355_, lean_object* v_t_3356_, lean_object* v_h_3357_, lean_object* v_k_3358_){
_start:
{
lean_object* v___x_3359_; 
v___x_3359_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3356_, v_k_3358_);
return v___x_3359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___boxed(lean_object* v_motive_3360_, lean_object* v_ctorIdx_3361_, lean_object* v_t_3362_, lean_object* v_h_3363_, lean_object* v_k_3364_){
_start:
{
lean_object* v_res_3365_; 
v_res_3365_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim(v_motive_3360_, v_ctorIdx_3361_, v_t_3362_, v_h_3363_, v_k_3364_);
lean_dec(v_ctorIdx_3361_);
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sticky_elim___redArg(lean_object* v_t_3366_, lean_object* v_sticky_3367_){
_start:
{
lean_object* v___x_3368_; 
v___x_3368_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3366_, v_sticky_3367_);
return v___x_3368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sticky_elim(lean_object* v_motive_3369_, lean_object* v_t_3370_, lean_object* v_h_3371_, lean_object* v_sticky_3372_){
_start:
{
lean_object* v___x_3373_; 
v___x_3373_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3370_, v_sticky_3372_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_nonSticky_elim___redArg(lean_object* v_t_3374_, lean_object* v_nonSticky_3375_){
_start:
{
lean_object* v___x_3376_; 
v___x_3376_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3374_, v_nonSticky_3375_);
return v___x_3376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_nonSticky_elim(lean_object* v_motive_3377_, lean_object* v_t_3378_, lean_object* v_h_3379_, lean_object* v_nonSticky_3380_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_ctorElim___redArg(v_t_3378_, v_nonSticky_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(lean_object* v_x_3382_){
_start:
{
if (lean_obj_tag(v_x_3382_) == 0)
{
uint8_t v___x_3383_; 
v___x_3383_ = 1;
return v___x_3383_;
}
else
{
uint8_t v___x_3384_; 
v___x_3384_ = 0;
return v___x_3384_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky___boxed(lean_object* v_x_3385_){
_start:
{
uint8_t v_res_3386_; lean_object* v_r_3387_; 
v_res_3386_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(v_x_3385_);
lean_dec_ref(v_x_3385_);
v_r_3387_ = lean_box(v_res_3386_);
return v_r_3387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat(lean_object* v_x_3388_){
_start:
{
lean_object* v_sepArrayFormat_3389_; 
v_sepArrayFormat_3389_ = lean_ctor_get(v_x_3388_, 0);
lean_inc_ref(v_sepArrayFormat_3389_);
return v_sepArrayFormat_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat___boxed(lean_object* v_x_3390_){
_start:
{
lean_object* v_res_3391_; 
v_res_3391_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_sepArrayFormat(v_x_3390_);
lean_dec_ref(v_x_3390_);
return v_res_3391_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0(void){
_start:
{
lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; 
v___x_3392_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v___x_3393_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_3394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3393_);
lean_ctor_set(v___x_3394_, 1, v___x_3392_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray(lean_object* v_sep_3395_, lean_object* v_keyword_3396_, lean_object* v_sepArray_3397_, lean_object* v_format_3398_){
_start:
{
lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___x_3437_; lean_object* v___y_3439_; uint8_t v___y_3440_; lean_object* v___y_3445_; uint8_t v___y_3446_; lean_object* v___y_3462_; lean_object* v_sepArrayFormat_3466_; 
v___x_3437_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v_sepArrayFormat_3466_ = lean_ctor_get(v_format_3398_, 0);
lean_inc_ref(v_sepArrayFormat_3466_);
v___y_3462_ = v_sepArrayFormat_3466_;
goto v___jp_3461_;
v___jp_3399_:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v_nonStickyDoc_3426_; uint8_t v___x_3427_; 
lean_inc_ref(v_keyword_3396_);
v___x_3403_ = l_Lean_Fmt_TaggedDoc_hardNested(v_keyword_3396_);
v___x_3404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3403_);
v___x_3405_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedTerm___closed__0);
lean_inc_ref(v___x_3404_);
v___x_3406_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3404_, v___x_3405_);
v___x_3407_ = lean_box(0);
lean_inc_ref(v___y_3401_);
lean_inc_ref(v_sep_3395_);
v___x_3408_ = l_Lean_Fmt_Layouts_sepArray(v_sep_3395_, v___y_3402_, v___y_3401_);
lean_dec_ref(v___y_3402_);
v___x_3409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3409_, 0, v___x_3408_);
v___x_3410_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3407_);
lean_ctor_set(v___x_3410_, 1, v___x_3409_);
lean_ctor_set(v___x_3410_, 2, v___x_3407_);
v___x_3411_ = lean_unsigned_to_nat(2u);
v___x_3412_ = lean_mk_empty_array_with_capacity(v___x_3411_);
lean_inc_ref_n(v___x_3412_, 3);
v___x_3413_ = lean_array_push(v___x_3412_, v___x_3406_);
v___x_3414_ = lean_array_push(v___x_3413_, v___x_3410_);
v___x_3415_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3414_);
lean_dec_ref(v___x_3414_);
v___x_3416_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0);
v___x_3417_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3404_, v___x_3416_);
v___x_3418_ = l_Lean_Fmt_Layouts_sepArray(v_sep_3395_, v___y_3400_, v___y_3401_);
lean_dec_ref(v___y_3400_);
v___x_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3418_);
v___x_3420_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3420_, 0, v___x_3407_);
lean_ctor_set(v___x_3420_, 1, v___x_3419_);
lean_ctor_set(v___x_3420_, 2, v___x_3407_);
v___x_3421_ = lean_array_push(v___x_3412_, v___x_3417_);
lean_inc_ref(v___x_3420_);
v___x_3422_ = lean_array_push(v___x_3421_, v___x_3420_);
v___x_3423_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3422_);
lean_dec_ref(v___x_3422_);
v___x_3424_ = lean_array_push(v___x_3412_, v___x_3415_);
v___x_3425_ = lean_array_push(v___x_3424_, v___x_3423_);
v_nonStickyDoc_3426_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3425_);
v___x_3427_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(v_format_3398_);
lean_dec_ref(v_format_3398_);
if (v___x_3427_ == 0)
{
lean_dec_ref_known(v___x_3420_, 3);
lean_dec_ref(v___x_3412_);
lean_dec_ref(v_keyword_3396_);
return v_nonStickyDoc_3426_;
}
else
{
lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v_stickyDoc_3434_; uint8_t v___x_3435_; lean_object* v___x_3436_; 
v___x_3428_ = l_Lean_Fmt_TaggedDoc_flattened(v_keyword_3396_);
v___x_3429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3429_, 0, v___x_3428_);
v___x_3430_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_3431_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3429_, v___x_3430_);
v___x_3432_ = lean_array_push(v___x_3412_, v___x_3431_);
v___x_3433_ = lean_array_push(v___x_3432_, v___x_3420_);
v_stickyDoc_3434_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3433_);
lean_dec_ref(v___x_3433_);
v___x_3435_ = 0;
v___x_3436_ = l_Lean_Fmt_TaggedDoc_sticky(v_nonStickyDoc_3426_, v_stickyDoc_3434_, v___x_3435_);
return v___x_3436_;
}
}
v___jp_3438_:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; 
v___x_3441_ = lean_unsigned_to_nat(0u);
v___x_3442_ = lean_array_get(v___x_3437_, v___y_3439_, v___x_3441_);
lean_dec_ref(v___y_3439_);
v___x_3443_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_keyword_3396_, v___x_3442_, v___y_3440_);
return v___x_3443_;
}
v___jp_3444_:
{
lean_object* v_sepArray_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; uint8_t v___x_3450_; 
lean_inc_ref(v_sep_3395_);
v_sepArray_3447_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_3395_, v_sepArray_3397_, v___y_3446_);
v___x_3448_ = lean_array_get_size(v_sepArray_3447_);
v___x_3449_ = lean_unsigned_to_nat(1u);
v___x_3450_ = lean_nat_dec_eq(v___x_3448_, v___x_3449_);
if (v___x_3450_ == 0)
{
lean_object* v___x_3451_; uint8_t v___x_3452_; 
v___x_3451_ = lean_unsigned_to_nat(0u);
v___x_3452_ = lean_nat_dec_lt(v___x_3451_, v___x_3448_);
if (v___x_3452_ == 0)
{
lean_inc_ref(v_sepArray_3447_);
v___y_3400_ = v_sepArray_3447_;
v___y_3401_ = v___y_3445_;
v___y_3402_ = v_sepArray_3447_;
goto v___jp_3399_;
}
else
{
lean_object* v_v_3453_; lean_object* v___x_3454_; lean_object* v_xs_x27_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
v_v_3453_ = lean_array_fget_borrowed(v_sepArray_3447_, v___x_3451_);
v___x_3454_ = lean_box(0);
lean_inc_ref(v_sepArray_3447_);
v_xs_x27_3455_ = lean_array_fset(v_sepArray_3447_, v___x_3451_, v___x_3454_);
lean_inc(v_v_3453_);
v___x_3456_ = l_Lean_Fmt_TaggedDoc_flattened(v_v_3453_);
v___x_3457_ = lean_array_fset(v_xs_x27_3455_, v___x_3451_, v___x_3456_);
v___y_3400_ = v_sepArray_3447_;
v___y_3401_ = v___y_3445_;
v___y_3402_ = v___x_3457_;
goto v___jp_3399_;
}
}
else
{
uint8_t v___x_3458_; 
lean_dec_ref(v___y_3445_);
lean_dec_ref(v_sep_3395_);
v___x_3458_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepArrayFormat_isSticky(v_format_3398_);
lean_dec_ref(v_format_3398_);
if (v___x_3458_ == 0)
{
uint8_t v___x_3459_; 
v___x_3459_ = 1;
v___y_3439_ = v_sepArray_3447_;
v___y_3440_ = v___x_3459_;
goto v___jp_3438_;
}
else
{
uint8_t v___x_3460_; 
v___x_3460_ = 0;
v___y_3439_ = v_sepArray_3447_;
v___y_3440_ = v___x_3460_;
goto v___jp_3438_;
}
}
}
v___jp_3461_:
{
switch(lean_obj_tag(v___y_3462_))
{
case 1:
{
uint8_t v_trailingSep_3463_; 
v_trailingSep_3463_ = lean_ctor_get_uint8(v___y_3462_, sizeof(void*)*1 + 1);
v___y_3445_ = v___y_3462_;
v___y_3446_ = v_trailingSep_3463_;
goto v___jp_3444_;
}
case 3:
{
uint8_t v_trailingSep_3464_; 
v_trailingSep_3464_ = lean_ctor_get_uint8(v___y_3462_, sizeof(void*)*1);
v___y_3445_ = v___y_3462_;
v___y_3446_ = v_trailingSep_3464_;
goto v___jp_3444_;
}
default: 
{
uint8_t v_trailingSep_3465_; 
v_trailingSep_3465_ = lean_ctor_get_uint8(v___y_3462_, sizeof(void*)*2);
v___y_3445_ = v___y_3462_;
v___y_3446_ = v_trailingSep_3465_;
goto v___jp_3444_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepArray___boxed(lean_object* v_sep_3467_, lean_object* v_keyword_3468_, lean_object* v_sepArray_3469_, lean_object* v_format_3470_){
_start:
{
lean_object* v_res_3471_; 
v_res_3471_ = l_Lean_Fmt_Layouts_keywordPrefixedSepArray(v_sep_3467_, v_keyword_3468_, v_sepArray_3469_, v_format_3470_);
lean_dec_ref(v_sepArray_3469_);
return v_res_3471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl(uint8_t v_x_3472_){
_start:
{
lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3473_ = lean_box(v_x_3472_);
v___x_3474_ = lean_obj_tag_nat(v___x_3473_);
lean_dec(v___x_3473_);
return v___x_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl___boxed(lean_object* v_x_3475_){
_start:
{
uint8_t v_x_4__boxed_3476_; lean_object* v_res_3477_; 
v_x_4__boxed_3476_ = lean_unbox(v_x_3475_);
v_res_3477_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorIdx___impl(v_x_4__boxed_3476_);
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg(lean_object* v_k_3478_){
_start:
{
lean_inc(v_k_3478_);
return v_k_3478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg___boxed(lean_object* v_k_3479_){
_start:
{
lean_object* v_res_3480_; 
v_res_3480_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___redArg(v_k_3479_);
lean_dec(v_k_3479_);
return v_res_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim(lean_object* v_motive_3481_, lean_object* v_ctorIdx_3482_, uint8_t v_t_3483_, lean_object* v_h_3484_, lean_object* v_k_3485_){
_start:
{
lean_inc(v_k_3485_);
return v_k_3485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim___boxed(lean_object* v_motive_3486_, lean_object* v_ctorIdx_3487_, lean_object* v_t_3488_, lean_object* v_h_3489_, lean_object* v_k_3490_){
_start:
{
uint8_t v_t_boxed_3491_; lean_object* v_res_3492_; 
v_t_boxed_3491_ = lean_unbox(v_t_3488_);
v_res_3492_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_ctorElim(v_motive_3486_, v_ctorIdx_3487_, v_t_boxed_3491_, v_h_3489_, v_k_3490_);
lean_dec(v_k_3490_);
lean_dec(v_ctorIdx_3487_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg(lean_object* v_sticky_3493_){
_start:
{
lean_inc(v_sticky_3493_);
return v_sticky_3493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg___boxed(lean_object* v_sticky_3494_){
_start:
{
lean_object* v_res_3495_; 
v_res_3495_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___redArg(v_sticky_3494_);
lean_dec(v_sticky_3494_);
return v_res_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim(lean_object* v_motive_3496_, uint8_t v_t_3497_, lean_object* v_h_3498_, lean_object* v_sticky_3499_){
_start:
{
lean_inc(v_sticky_3499_);
return v_sticky_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim___boxed(lean_object* v_motive_3500_, lean_object* v_t_3501_, lean_object* v_h_3502_, lean_object* v_sticky_3503_){
_start:
{
uint8_t v_t_boxed_3504_; lean_object* v_res_3505_; 
v_t_boxed_3504_ = lean_unbox(v_t_3501_);
v_res_3505_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_sticky_elim(v_motive_3500_, v_t_boxed_3504_, v_h_3502_, v_sticky_3503_);
lean_dec(v_sticky_3503_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg(lean_object* v_nonSticky_3506_){
_start:
{
lean_inc(v_nonSticky_3506_);
return v_nonSticky_3506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg___boxed(lean_object* v_nonSticky_3507_){
_start:
{
lean_object* v_res_3508_; 
v_res_3508_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___redArg(v_nonSticky_3507_);
lean_dec(v_nonSticky_3507_);
return v_res_3508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim(lean_object* v_motive_3509_, uint8_t v_t_3510_, lean_object* v_h_3511_, lean_object* v_nonSticky_3512_){
_start:
{
lean_inc(v_nonSticky_3512_);
return v_nonSticky_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim___boxed(lean_object* v_motive_3513_, lean_object* v_t_3514_, lean_object* v_h_3515_, lean_object* v_nonSticky_3516_){
_start:
{
uint8_t v_t_boxed_3517_; lean_object* v_res_3518_; 
v_t_boxed_3517_ = lean_unbox(v_t_3514_);
v_res_3518_ = l_Lean_Fmt_Layouts_Types_KeywordPrefixedSepFillFormat_nonSticky_elim(v_motive_3513_, v_t_boxed_3517_, v_h_3515_, v_nonSticky_3516_);
lean_dec(v_nonSticky_3516_);
return v_res_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object* v_sep_3523_, lean_object* v_keyword_3524_, lean_object* v_sepArray_3525_, uint8_t v_format_3526_){
_start:
{
if (v_format_3526_ == 0)
{
lean_object* v___x_3527_; lean_object* v___x_3528_; 
v___x_3527_ = ((lean_object*)(l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__0));
v___x_3528_ = l_Lean_Fmt_Layouts_keywordPrefixedSepArray(v_sep_3523_, v_keyword_3524_, v_sepArray_3525_, v___x_3527_);
return v___x_3528_;
}
else
{
lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3529_ = ((lean_object*)(l_Lean_Fmt_Layouts_keywordPrefixedSepFill___closed__1));
v___x_3530_ = l_Lean_Fmt_Layouts_keywordPrefixedSepArray(v_sep_3523_, v_keyword_3524_, v_sepArray_3525_, v___x_3529_);
return v___x_3530_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill___boxed(lean_object* v_sep_3531_, lean_object* v_keyword_3532_, lean_object* v_sepArray_3533_, lean_object* v_format_3534_){
_start:
{
uint8_t v_format_boxed_3535_; lean_object* v_res_3536_; 
v_format_boxed_3535_ = lean_unbox(v_format_3534_);
v_res_3536_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v_sep_3531_, v_keyword_3532_, v_sepArray_3533_, v_format_boxed_3535_);
lean_dec_ref(v_sepArray_3533_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap(lean_object* v_format_3537_, lean_object* v_a_3538_){
_start:
{
uint8_t v_nestedRhs_3539_; 
v_nestedRhs_3539_ = lean_ctor_get_uint8(v_format_3537_, 1);
if (v_nestedRhs_3539_ == 0)
{
return v_a_3538_;
}
else
{
lean_object* v___x_3540_; 
v___x_3540_ = l_Lean_Fmt_TaggedDoc_nested(v_a_3538_);
return v___x_3540_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed(lean_object* v_format_3541_, lean_object* v_a_3542_){
_start:
{
lean_object* v_res_3543_; 
v_res_3543_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap(v_format_3541_, v_a_3542_);
lean_dec_ref(v_format_3541_);
return v_res_3543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(lean_object* v_format_3544_){
_start:
{
uint8_t v_allowFlattening_3545_; 
v_allowFlattening_3545_ = lean_ctor_get_uint8(v_format_3544_, 0);
if (v_allowFlattening_3545_ == 0)
{
lean_object* v___x_3546_; 
v___x_3546_ = l_Lean_Fmt_TaggedDoc_hardNl;
return v___x_3546_;
}
else
{
lean_object* v___x_3547_; 
v___x_3547_ = l_Lean_Fmt_TaggedDoc_nl;
return v___x_3547_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep___boxed(lean_object* v_format_3548_){
_start:
{
lean_object* v_res_3549_; 
v_res_3549_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(v_format_3548_);
lean_dec_ref(v_format_3548_);
return v_res_3549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(lean_object* v_rhs_3550_, lean_object* v_format_3551_, lean_object* v_lhs_3552_){
_start:
{
uint8_t v_allowFlattening_3553_; 
v_allowFlattening_3553_ = lean_ctor_get_uint8(v_format_3551_, 0);
if (v_allowFlattening_3553_ == 0)
{
lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
v___x_3554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3554_, 0, v_lhs_3552_);
v___x_3555_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(v_format_3551_);
v___x_3556_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed), 2, 1);
lean_closure_set(v___x_3556_, 0, v_format_3551_);
v___x_3557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3557_, 0, v___x_3555_);
lean_ctor_set(v___x_3557_, 1, v___x_3556_);
v___x_3558_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3554_, v___x_3557_);
v___x_3559_ = lean_box(0);
v___x_3560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3560_, 0, v_rhs_3550_);
v___x_3561_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3561_, 0, v___x_3559_);
lean_ctor_set(v___x_3561_, 1, v___x_3560_);
lean_ctor_set(v___x_3561_, 2, v___x_3559_);
v___x_3562_ = lean_unsigned_to_nat(2u);
v___x_3563_ = lean_mk_empty_array_with_capacity(v___x_3562_);
v___x_3564_ = lean_array_push(v___x_3563_, v___x_3558_);
v___x_3565_ = lean_array_push(v___x_3564_, v___x_3561_);
v___x_3566_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3565_);
lean_dec_ref(v___x_3565_);
return v___x_3566_;
}
else
{
lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
v___x_3567_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_sep(v_format_3551_);
v___x_3568_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_wrap___boxed), 2, 1);
lean_closure_set(v___x_3568_, 0, v_format_3551_);
v___x_3569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3569_, 0, v___x_3567_);
lean_ctor_set(v___x_3569_, 1, v___x_3568_);
v___x_3570_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_3552_, v___x_3569_, v_rhs_3550_, v_allowFlattening_3553_);
return v___x_3570_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object* v_lhs_3571_, lean_object* v_keywordTk_3572_, lean_object* v_rhs_3573_, lean_object* v_format_3574_){
_start:
{
lean_object* v___y_3576_; uint8_t v___x_3579_; 
v___x_3579_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_keywordTk_3572_);
if (v___x_3579_ == 0)
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v_trailingKeywordLhs_3584_; uint8_t v___x_3585_; 
v___x_3580_ = lean_unsigned_to_nat(2u);
v___x_3581_ = lean_mk_empty_array_with_capacity(v___x_3580_);
v___x_3582_ = lean_array_push(v___x_3581_, v_lhs_3571_);
v___x_3583_ = lean_array_push(v___x_3582_, v_keywordTk_3572_);
v_trailingKeywordLhs_3584_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3583_);
lean_dec_ref(v___x_3583_);
v___x_3585_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_rhs_3573_);
if (v___x_3585_ == 0)
{
uint8_t v_nestedRhs_3586_; 
v_nestedRhs_3586_ = lean_ctor_get_uint8(v_format_3574_, 1);
if (v_nestedRhs_3586_ == 0)
{
v___y_3576_ = v_trailingKeywordLhs_3584_;
goto v___jp_3575_;
}
else
{
lean_object* v___x_3587_; 
v___x_3587_ = l_Lean_Fmt_TaggedDoc_hardNested(v_trailingKeywordLhs_3584_);
v___y_3576_ = v___x_3587_;
goto v___jp_3575_;
}
}
else
{
v___y_3576_ = v_trailingKeywordLhs_3584_;
goto v___jp_3575_;
}
}
else
{
lean_object* v___x_3588_; lean_object* v___x_3589_; 
lean_dec_ref(v_keywordTk_3572_);
v___x_3588_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(v_rhs_3573_, v_format_3574_, v_lhs_3571_);
v___x_3589_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3588_);
return v___x_3589_;
}
v___jp_3575_:
{
lean_object* v___x_3577_; lean_object* v___x_3578_; 
v___x_3577_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_keywordSeparated_attachRhs(v_rhs_3573_, v_format_3574_, v___y_3576_);
v___x_3578_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3577_);
return v___x_3578_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0(lean_object* v___y_3590_){
_start:
{
lean_inc_ref(v___y_3590_);
return v___y_3590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0___boxed(lean_object* v___y_3591_){
_start:
{
lean_object* v_res_3592_; 
v_res_3592_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___lam__0(v___y_3591_);
lean_dec_ref(v___y_3591_);
return v_res_3592_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1(void){
_start:
{
lean_object* v___f_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
v___f_3594_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0));
v___x_3595_ = l_Lean_Fmt_TaggedDoc_space;
v___x_3596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3596_, 0, v___x_3595_);
lean_ctor_set(v___x_3596_, 1, v___f_3594_);
return v___x_3596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(lean_object* v_terms_3597_){
_start:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3598_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3599_ = lean_box(0);
v___x_3600_ = l_Lean_Fmt_TaggedDoc_space;
lean_inc_ref(v_terms_3597_);
v___x_3601_ = lean_array_pop(v_terms_3597_);
v___x_3602_ = l_Lean_Fmt_TaggedDoc_joinUsing(v___x_3600_, v___x_3601_);
v___x_3603_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_3602_);
v___x_3604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3604_, 0, v___x_3603_);
v___x_3605_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3605_, 0, v___x_3599_);
lean_ctor_set(v___x_3605_, 1, v___x_3604_);
lean_ctor_set(v___x_3605_, 2, v___x_3599_);
v___x_3606_ = lean_array_get_size(v_terms_3597_);
v___x_3607_ = lean_unsigned_to_nat(1u);
v___x_3608_ = lean_nat_sub(v___x_3606_, v___x_3607_);
v___x_3609_ = lean_array_get(v___x_3598_, v_terms_3597_, v___x_3608_);
lean_dec(v___x_3608_);
lean_dec_ref(v_terms_3597_);
v___x_3610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3610_, 0, v___x_3609_);
v___x_3611_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1);
v___x_3612_ = l_Lean_Fmt_TaggedDoc_Component_withSepBefore(v___x_3610_, v___x_3611_);
v___x_3613_ = lean_unsigned_to_nat(2u);
v___x_3614_ = lean_mk_empty_array_with_capacity(v___x_3613_);
v___x_3615_ = lean_array_push(v___x_3614_, v___x_3605_);
v___x_3616_ = lean_array_push(v___x_3615_, v___x_3612_);
v___x_3617_ = l_Lean_Fmt_TaggedDoc_combine(v___x_3616_);
lean_dec_ref(v___x_3616_);
return v___x_3617_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0(void){
_start:
{
lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3618_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3619_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v___x_3618_);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(lean_object* v_app_3620_, lean_object* v_fillableTerms_3621_, lean_object* v_terms_3622_, lean_object* v_eligibleKinds_3623_){
_start:
{
lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; uint8_t v_allowFill_3630_; 
v___x_3624_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3625_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0);
v___x_3626_ = lean_array_get_size(v_fillableTerms_3621_);
v___x_3627_ = lean_unsigned_to_nat(1u);
v___x_3628_ = lean_nat_sub(v___x_3626_, v___x_3627_);
v___x_3629_ = lean_array_get_borrowed(v___x_3625_, v_fillableTerms_3621_, v___x_3628_);
lean_dec(v___x_3628_);
v_allowFill_3630_ = lean_ctor_get_uint8(v___x_3629_, sizeof(void*)*1);
if (v_allowFill_3630_ == 0)
{
lean_object* v___x_3631_; 
lean_dec_ref(v_terms_3622_);
lean_dec_ref(v_app_3620_);
v___x_3631_ = lean_box(0);
return v___x_3631_;
}
else
{
lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3632_ = lean_array_get_size(v_terms_3622_);
v___x_3633_ = lean_nat_sub(v___x_3632_, v___x_3627_);
v___x_3634_ = lean_array_get_borrowed(v___x_3624_, v_terms_3622_, v___x_3633_);
lean_inc(v___x_3634_);
v___x_3635_ = l_Lean_Fmt_TaggedDoc_getStickynessKind_x3f(v___x_3634_);
if (lean_obj_tag(v___x_3635_) == 0)
{
lean_object* v___x_3636_; 
lean_dec(v___x_3633_);
lean_dec_ref(v_terms_3622_);
lean_dec_ref(v_app_3620_);
v___x_3636_ = lean_box(0);
return v___x_3636_;
}
else
{
lean_object* v_val_3637_; lean_object* v___x_3639_; uint8_t v_isShared_3640_; uint8_t v_isSharedCheck_3658_; 
v_val_3637_ = lean_ctor_get(v___x_3635_, 0);
v_isSharedCheck_3658_ = !lean_is_exclusive(v___x_3635_);
if (v_isSharedCheck_3658_ == 0)
{
v___x_3639_ = v___x_3635_;
v_isShared_3640_ = v_isSharedCheck_3658_;
goto v_resetjp_3638_;
}
else
{
lean_inc(v_val_3637_);
lean_dec(v___x_3635_);
v___x_3639_ = lean_box(0);
v_isShared_3640_ = v_isSharedCheck_3658_;
goto v_resetjp_3638_;
}
v_resetjp_3638_:
{
uint8_t v___x_3641_; uint8_t v___x_3642_; lean_object* v___y_3644_; 
v___x_3641_ = lean_unbox(v_val_3637_);
lean_dec(v_val_3637_);
v___x_3642_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__0(v_eligibleKinds_3623_, v___x_3641_);
if (v___x_3642_ == 0)
{
lean_object* v___x_3653_; 
lean_del_object(v___x_3639_);
lean_dec(v___x_3633_);
lean_dec_ref(v_terms_3622_);
lean_dec_ref(v_app_3620_);
v___x_3653_ = lean_box(0);
return v___x_3653_;
}
else
{
lean_object* v___x_3654_; 
lean_inc(v___x_3634_);
v___x_3654_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v___x_3634_);
if (lean_obj_tag(v___x_3654_) == 0)
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__4);
v___x_3656_ = l_panic___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f_spec__1(v___x_3655_);
v___y_3644_ = v___x_3656_;
goto v___jp_3643_;
}
else
{
lean_object* v_val_3657_; 
v_val_3657_ = lean_ctor_get(v___x_3654_, 0);
lean_inc(v_val_3657_);
lean_dec_ref_known(v___x_3654_, 1);
v___y_3644_ = v_val_3657_;
goto v___jp_3643_;
}
}
v___jp_3643_:
{
lean_object* v_stickyVariant_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3651_; 
v_stickyVariant_3645_ = lean_ctor_get(v___y_3644_, 0);
lean_inc_ref(v_stickyVariant_3645_);
v___x_3646_ = lean_array_set(v_terms_3622_, v___x_3633_, v_stickyVariant_3645_);
lean_dec(v___x_3633_);
v___x_3647_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(v___x_3646_);
v___x_3648_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v___y_3644_, v___x_3642_);
lean_dec_ref(v___y_3644_);
v___x_3649_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v_app_3620_, v___x_3647_, v___x_3648_);
lean_dec(v___x_3648_);
if (v_isShared_3640_ == 0)
{
lean_ctor_set(v___x_3639_, 0, v___x_3649_);
v___x_3651_ = v___x_3639_;
goto v_reusejp_3650_;
}
else
{
lean_object* v_reuseFailAlloc_3652_; 
v_reuseFailAlloc_3652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3652_, 0, v___x_3649_);
v___x_3651_ = v_reuseFailAlloc_3652_;
goto v_reusejp_3650_;
}
v_reusejp_3650_:
{
return v___x_3651_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___boxed(lean_object* v_app_3659_, lean_object* v_fillableTerms_3660_, lean_object* v_terms_3661_, lean_object* v_eligibleKinds_3662_){
_start:
{
lean_object* v_res_3663_; 
v_res_3663_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(v_app_3659_, v_fillableTerms_3660_, v_terms_3661_, v_eligibleKinds_3662_);
lean_dec_ref(v_eligibleKinds_3662_);
lean_dec_ref(v_fillableTerms_3660_);
return v_res_3663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(lean_object* v_format_3664_, lean_object* v_app_3665_, lean_object* v_terms_3666_){
_start:
{
uint8_t v_sparse_3667_; 
v_sparse_3667_ = lean_ctor_get_uint8(v_format_3664_, 1);
if (v_sparse_3667_ == 0)
{
uint8_t v_respectPseudoAlignment_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; uint8_t v___x_3671_; 
v_respectPseudoAlignment_3668_ = lean_ctor_get_uint8(v_format_3664_, 3);
v___x_3669_ = lean_array_get_size(v_terms_3666_);
v___x_3670_ = lean_unsigned_to_nat(2u);
v___x_3671_ = lean_nat_dec_eq(v___x_3669_, v___x_3670_);
if (v___x_3671_ == 0)
{
lean_object* v___x_3672_; 
lean_dec_ref(v_terms_3666_);
lean_dec_ref(v_app_3665_);
v___x_3672_ = lean_box(0);
return v___x_3672_;
}
else
{
lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; uint8_t v___x_3677_; 
v___x_3673_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_3674_ = lean_unsigned_to_nat(1u);
v___x_3675_ = lean_nat_sub(v___x_3669_, v___x_3674_);
v___x_3676_ = lean_array_get_borrowed(v___x_3673_, v_terms_3666_, v___x_3675_);
lean_dec(v___x_3675_);
lean_inc(v___x_3676_);
v___x_3677_ = l_Lean_Fmt_Layouts_permitDenseLayout(v___x_3676_, v_respectPseudoAlignment_3668_);
if (v___x_3677_ == 0)
{
lean_object* v___x_3678_; 
lean_dec_ref(v_terms_3666_);
lean_dec_ref(v_app_3665_);
v___x_3678_ = lean_box(0);
return v___x_3678_;
}
else
{
lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3679_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense(v_terms_3666_);
v___x_3680_ = lean_mk_empty_array_with_capacity(v___x_3670_);
v___x_3681_ = lean_array_push(v___x_3680_, v___x_3679_);
v___x_3682_ = lean_array_push(v___x_3681_, v_app_3665_);
v___x_3683_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_3682_);
v___x_3684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3684_, 0, v___x_3683_);
return v___x_3684_;
}
}
}
else
{
lean_object* v___x_3685_; 
lean_dec_ref(v_terms_3666_);
lean_dec_ref(v_app_3665_);
v___x_3685_ = lean_box(0);
return v___x_3685_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f___boxed(lean_object* v_format_3686_, lean_object* v_app_3687_, lean_object* v_terms_3688_){
_start:
{
lean_object* v_res_3689_; 
v_res_3689_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(v_format_3686_, v_app_3687_, v_terms_3688_);
lean_dec_ref(v_format_3686_);
return v_res_3689_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(lean_object* v_upperBound_3690_, lean_object* v_a_3691_, lean_object* v_b_3692_){
_start:
{
uint8_t v___x_3693_; 
v___x_3693_ = lean_nat_dec_lt(v_a_3691_, v_upperBound_3690_);
if (v___x_3693_ == 0)
{
lean_dec(v_a_3691_);
lean_inc_ref(v_b_3692_);
return v_b_3692_;
}
else
{
lean_object* v___x_3694_; lean_object* v___x_3695_; 
v___x_3694_ = lean_unsigned_to_nat(1u);
v___x_3695_ = lean_nat_add(v_a_3691_, v___x_3694_);
lean_dec(v_a_3691_);
v_a_3691_ = v___x_3695_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg___boxed(lean_object* v_upperBound_3697_, lean_object* v_a_3698_, lean_object* v_b_3699_){
_start:
{
lean_object* v_res_3700_; 
v_res_3700_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(v_upperBound_3697_, v_a_3698_, v_b_3699_);
lean_dec_ref(v_b_3699_);
lean_dec(v_upperBound_3697_);
return v_res_3700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(lean_object* v_as_3701_, size_t v_i_3702_, size_t v_stop_3703_, lean_object* v_b_3704_){
_start:
{
lean_object* v___y_3706_; uint8_t v___x_3710_; 
v___x_3710_ = lean_usize_dec_eq(v_i_3702_, v_stop_3703_);
if (v___x_3710_ == 0)
{
lean_object* v___x_3711_; lean_object* v_v_3712_; uint8_t v___x_3713_; 
v___x_3711_ = lean_array_uget_borrowed(v_as_3701_, v_i_3702_);
v_v_3712_ = lean_ctor_get(v___x_3711_, 0);
v___x_3713_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_v_3712_);
if (v___x_3713_ == 0)
{
lean_object* v___x_3714_; 
lean_inc(v___x_3711_);
v___x_3714_ = lean_array_push(v_b_3704_, v___x_3711_);
v___y_3706_ = v___x_3714_;
goto v___jp_3705_;
}
else
{
v___y_3706_ = v_b_3704_;
goto v___jp_3705_;
}
}
else
{
return v_b_3704_;
}
v___jp_3705_:
{
size_t v___x_3707_; size_t v___x_3708_; 
v___x_3707_ = ((size_t)1ULL);
v___x_3708_ = lean_usize_add(v_i_3702_, v___x_3707_);
v_i_3702_ = v___x_3708_;
v_b_3704_ = v___y_3706_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2___boxed(lean_object* v_as_3715_, lean_object* v_i_3716_, lean_object* v_stop_3717_, lean_object* v_b_3718_){
_start:
{
size_t v_i_boxed_3719_; size_t v_stop_boxed_3720_; lean_object* v_res_3721_; 
v_i_boxed_3719_ = lean_unbox_usize(v_i_3716_);
lean_dec(v_i_3716_);
v_stop_boxed_3720_ = lean_unbox_usize(v_stop_3717_);
lean_dec(v_stop_3717_);
v_res_3721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(v_as_3715_, v_i_boxed_3719_, v_stop_boxed_3720_, v_b_3718_);
lean_dec_ref(v_as_3715_);
return v_res_3721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(size_t v_sz_3722_, size_t v_i_3723_, lean_object* v_bs_3724_){
_start:
{
uint8_t v___x_3725_; 
v___x_3725_ = lean_usize_dec_lt(v_i_3723_, v_sz_3722_);
if (v___x_3725_ == 0)
{
return v_bs_3724_;
}
else
{
lean_object* v_v_3726_; lean_object* v_v_3727_; lean_object* v___x_3728_; lean_object* v_bs_x27_3729_; size_t v___x_3730_; size_t v___x_3731_; lean_object* v___x_3732_; 
v_v_3726_ = lean_array_uget_borrowed(v_bs_3724_, v_i_3723_);
v_v_3727_ = lean_ctor_get(v_v_3726_, 0);
lean_inc(v_v_3727_);
v___x_3728_ = lean_unsigned_to_nat(0u);
v_bs_x27_3729_ = lean_array_uset(v_bs_3724_, v_i_3723_, v___x_3728_);
v___x_3730_ = ((size_t)1ULL);
v___x_3731_ = lean_usize_add(v_i_3723_, v___x_3730_);
v___x_3732_ = lean_array_uset(v_bs_x27_3729_, v_i_3723_, v_v_3727_);
v_i_3723_ = v___x_3731_;
v_bs_3724_ = v___x_3732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0___boxed(lean_object* v_sz_3734_, lean_object* v_i_3735_, lean_object* v_bs_3736_){
_start:
{
size_t v_sz_boxed_3737_; size_t v_i_boxed_3738_; lean_object* v_res_3739_; 
v_sz_boxed_3737_ = lean_unbox_usize(v_sz_3734_);
lean_dec(v_sz_3734_);
v_i_boxed_3738_ = lean_unbox_usize(v_i_3735_);
lean_dec(v_i_3735_);
v_res_3739_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(v_sz_boxed_3737_, v_i_boxed_3738_, v_bs_3736_);
return v_res_3739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled(lean_object* v_terms_3742_, lean_object* v_format_3743_){
_start:
{
lean_object* v___x_3744_; lean_object* v___x_3745_; uint8_t v___y_3747_; lean_object* v___y_3748_; lean_object* v_app_3749_; uint8_t v___y_3762_; lean_object* v___y_3763_; lean_object* v_fillableTerms_3764_; uint8_t v___y_3781_; lean_object* v___y_3782_; lean_object* v_fillableTerms_3783_; lean_object* v___y_3789_; lean_object* v___x_3815_; lean_object* v___x_3816_; uint8_t v___x_3817_; 
v___x_3744_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f___closed__0);
v___x_3745_ = lean_unsigned_to_nat(0u);
v___x_3815_ = lean_array_get_size(v_terms_3742_);
v___x_3816_ = ((lean_object*)(l_Lean_Fmt_Layouts_applicationWithSomeFilled___closed__0));
v___x_3817_ = lean_nat_dec_lt(v___x_3745_, v___x_3815_);
if (v___x_3817_ == 0)
{
v___y_3789_ = v___x_3816_;
goto v___jp_3788_;
}
else
{
size_t v___x_3818_; size_t v___x_3819_; lean_object* v___x_3820_; 
v___x_3818_ = ((size_t)0ULL);
v___x_3819_ = lean_usize_of_nat(v___x_3815_);
v___x_3820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__2(v_terms_3742_, v___x_3818_, v___x_3819_, v___x_3816_);
v___y_3789_ = v___x_3820_;
goto v___jp_3788_;
}
v___jp_3746_:
{
lean_object* v___x_3750_; lean_object* v_v_3751_; lean_object* v_doc_3752_; lean_object* v___x_3753_; lean_object* v_doc_3754_; uint8_t v___x_3755_; 
v___x_3750_ = lean_array_get(v___x_3744_, v___y_3748_, v___x_3745_);
lean_dec_ref(v___y_3748_);
v_v_3751_ = lean_ctor_get(v___x_3750_, 0);
lean_inc(v_v_3751_);
lean_dec(v___x_3750_);
v_doc_3752_ = lean_ctor_get(v_v_3751_, 0);
v___x_3753_ = l_Lean_Fmt_TaggedDoc_nested(v_app_3749_);
v_doc_3754_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_3753_);
lean_inc(v_doc_3752_);
v___x_3755_ = l_Lean_Fmt_Layouts_isAligned___at___00Lean_Fmt_Layouts_prefixOperator_spec__0(v_doc_3752_);
if (v___x_3755_ == 0)
{
lean_object* v___x_3756_; 
v___x_3756_ = l_Lean_Fmt_TaggedDoc_getPseudoAligned_x3f(v_v_3751_);
if (lean_obj_tag(v___x_3756_) == 0)
{
return v_doc_3754_;
}
else
{
lean_object* v_val_3757_; uint8_t v___x_3758_; lean_object* v_doc_3759_; 
v_val_3757_ = lean_ctor_get(v___x_3756_, 0);
lean_inc(v_val_3757_);
lean_dec_ref_known(v___x_3756_, 1);
v___x_3758_ = lean_unbox(v_val_3757_);
lean_dec(v_val_3757_);
v_doc_3759_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_3754_, v___x_3758_);
return v_doc_3759_;
}
}
else
{
lean_object* v_doc_3760_; 
lean_dec(v_v_3751_);
v_doc_3760_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v_doc_3754_, v___y_3747_);
return v_doc_3760_;
}
}
v___jp_3761_:
{
lean_object* v_app_3765_; size_t v_sz_3766_; size_t v___x_3767_; lean_object* v_terms_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; 
lean_inc_ref_n(v_fillableTerms_3764_, 2);
v_app_3765_ = l_Lean_Fmt_TaggedDoc_fillSomeUsingSpace(v_fillableTerms_3764_);
v_sz_3766_ = lean_array_size(v_fillableTerms_3764_);
v___x_3767_ = ((size_t)0ULL);
v_terms_3768_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__0(v_sz_3766_, v___x_3767_, v_fillableTerms_3764_);
v___x_3769_ = ((lean_object*)(l_Lean_Fmt_Layouts_infixOperator___closed__0));
lean_inc_ref(v_terms_3768_);
lean_inc_ref(v_app_3765_);
v___x_3770_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(v_app_3765_, v_fillableTerms_3764_, v_terms_3768_, v___x_3769_);
if (lean_obj_tag(v___x_3770_) == 0)
{
lean_object* v___x_3771_; 
lean_inc_ref(v_terms_3768_);
lean_inc_ref(v_app_3765_);
v___x_3771_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addDenseAlt_x3f(v_format_3743_, v_app_3765_, v_terms_3768_);
if (lean_obj_tag(v___x_3771_) == 0)
{
uint8_t v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; 
v___x_3772_ = 2;
v___x_3773_ = lean_mk_empty_array_with_capacity(v___y_3763_);
lean_dec(v___y_3763_);
v___x_3774_ = lean_box(v___x_3772_);
v___x_3775_ = lean_array_push(v___x_3773_, v___x_3774_);
lean_inc_ref(v_app_3765_);
v___x_3776_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_addStickyAlt_x3f(v_app_3765_, v_fillableTerms_3764_, v_terms_3768_, v___x_3775_);
lean_dec_ref(v___x_3775_);
if (lean_obj_tag(v___x_3776_) == 0)
{
v___y_3747_ = v___y_3762_;
v___y_3748_ = v_fillableTerms_3764_;
v_app_3749_ = v_app_3765_;
goto v___jp_3746_;
}
else
{
lean_object* v_val_3777_; 
lean_dec_ref(v_app_3765_);
v_val_3777_ = lean_ctor_get(v___x_3776_, 0);
lean_inc(v_val_3777_);
lean_dec_ref_known(v___x_3776_, 1);
v___y_3747_ = v___y_3762_;
v___y_3748_ = v_fillableTerms_3764_;
v_app_3749_ = v_val_3777_;
goto v___jp_3746_;
}
}
else
{
lean_object* v_val_3778_; 
lean_dec_ref(v_terms_3768_);
lean_dec_ref(v_app_3765_);
lean_dec(v___y_3763_);
v_val_3778_ = lean_ctor_get(v___x_3771_, 0);
lean_inc(v_val_3778_);
lean_dec_ref_known(v___x_3771_, 1);
v___y_3747_ = v___y_3762_;
v___y_3748_ = v_fillableTerms_3764_;
v_app_3749_ = v_val_3778_;
goto v___jp_3746_;
}
}
else
{
lean_object* v_val_3779_; 
lean_dec_ref(v_terms_3768_);
lean_dec_ref(v_app_3765_);
lean_dec(v___y_3763_);
v_val_3779_ = lean_ctor_get(v___x_3770_, 0);
lean_inc(v_val_3779_);
lean_dec_ref_known(v___x_3770_, 1);
v___y_3747_ = v___y_3762_;
v___y_3748_ = v_fillableTerms_3764_;
v_app_3749_ = v_val_3779_;
goto v___jp_3746_;
}
}
v___jp_3780_:
{
uint8_t v_parenthesize_3784_; 
v_parenthesize_3784_ = lean_ctor_get_uint8(v_format_3743_, 2);
if (v_parenthesize_3784_ == 0)
{
v___y_3762_ = v___y_3781_;
v___y_3763_ = v___y_3782_;
v_fillableTerms_3764_ = v_fillableTerms_3783_;
goto v___jp_3761_;
}
else
{
lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; 
v___x_3785_ = lean_array_get_size(v_fillableTerms_3783_);
v___x_3786_ = lean_nat_sub(v___x_3785_, v___y_3782_);
lean_inc(v___y_3782_);
v___x_3787_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(v___x_3786_, v___y_3782_, v_fillableTerms_3783_);
lean_dec_ref(v_fillableTerms_3783_);
lean_dec(v___x_3786_);
v___y_3762_ = v___y_3781_;
v___y_3763_ = v___y_3782_;
v_fillableTerms_3764_ = v___x_3787_;
goto v___jp_3761_;
}
}
v___jp_3788_:
{
lean_object* v___x_3790_; uint8_t v___x_3791_; 
v___x_3790_ = lean_array_get_size(v___y_3789_);
v___x_3791_ = lean_nat_dec_eq(v___x_3790_, v___x_3745_);
if (v___x_3791_ == 0)
{
lean_object* v___x_3792_; uint8_t v___x_3793_; 
v___x_3792_ = lean_unsigned_to_nat(1u);
v___x_3793_ = lean_nat_dec_eq(v___x_3790_, v___x_3792_);
if (v___x_3793_ == 0)
{
uint8_t v___x_3794_; uint8_t v___x_3795_; 
v___x_3794_ = 1;
v___x_3795_ = lean_nat_dec_lt(v___x_3792_, v___x_3790_);
if (v___x_3795_ == 0)
{
v___y_3781_ = v___x_3794_;
v___y_3782_ = v___x_3792_;
v_fillableTerms_3783_ = v___y_3789_;
goto v___jp_3780_;
}
else
{
uint8_t v_hardNestedFirstTerm_3796_; 
v_hardNestedFirstTerm_3796_ = lean_ctor_get_uint8(v_format_3743_, 0);
if (v_hardNestedFirstTerm_3796_ == 0)
{
v___y_3781_ = v___x_3794_;
v___y_3782_ = v___x_3792_;
v_fillableTerms_3783_ = v___y_3789_;
goto v___jp_3780_;
}
else
{
uint8_t v___x_3797_; 
v___x_3797_ = lean_nat_dec_lt(v___x_3745_, v___x_3790_);
if (v___x_3797_ == 0)
{
v___y_3781_ = v___x_3794_;
v___y_3782_ = v___x_3792_;
v_fillableTerms_3783_ = v___y_3789_;
goto v___jp_3780_;
}
else
{
lean_object* v_v_3798_; lean_object* v_v_3799_; uint8_t v_allowFill_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3811_; 
v_v_3798_ = lean_array_fget(v___y_3789_, v___x_3745_);
v_v_3799_ = lean_ctor_get(v_v_3798_, 0);
v_allowFill_3800_ = lean_ctor_get_uint8(v_v_3798_, sizeof(void*)*1);
v_isSharedCheck_3811_ = !lean_is_exclusive(v_v_3798_);
if (v_isSharedCheck_3811_ == 0)
{
v___x_3802_ = v_v_3798_;
v_isShared_3803_ = v_isSharedCheck_3811_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_v_3799_);
lean_dec(v_v_3798_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3811_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3804_; lean_object* v_xs_x27_3805_; lean_object* v___x_3806_; lean_object* v___x_3808_; 
v___x_3804_ = lean_box(0);
v_xs_x27_3805_ = lean_array_fset(v___y_3789_, v___x_3745_, v___x_3804_);
v___x_3806_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_3799_);
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 0, v___x_3806_);
v___x_3808_ = v___x_3802_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v___x_3806_);
lean_ctor_set_uint8(v_reuseFailAlloc_3810_, sizeof(void*)*1, v_allowFill_3800_);
v___x_3808_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3809_; 
v___x_3809_ = lean_array_fset(v_xs_x27_3805_, v___x_3745_, v___x_3808_);
v___y_3781_ = v___x_3794_;
v___y_3782_ = v___x_3792_;
v_fillableTerms_3783_ = v___x_3809_;
goto v___jp_3780_;
}
}
}
}
}
}
else
{
lean_object* v___x_3812_; lean_object* v_v_3813_; 
v___x_3812_ = lean_array_get(v___x_3744_, v___y_3789_, v___x_3745_);
lean_dec_ref(v___y_3789_);
v_v_3813_ = lean_ctor_get(v___x_3812_, 0);
lean_inc(v_v_3813_);
lean_dec(v___x_3812_);
return v_v_3813_;
}
}
else
{
lean_object* v___x_3814_; 
lean_dec_ref(v___y_3789_);
v___x_3814_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_3814_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_applicationWithSomeFilled___boxed(lean_object* v_terms_3821_, lean_object* v_format_3822_){
_start:
{
lean_object* v_res_3823_; 
v_res_3823_ = l_Lean_Fmt_Layouts_applicationWithSomeFilled(v_terms_3821_, v_format_3822_);
lean_dec_ref(v_format_3822_);
lean_dec_ref(v_terms_3821_);
return v_res_3823_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1(lean_object* v_upperBound_3824_, lean_object* v_inst_3825_, lean_object* v_R_3826_, lean_object* v_a_3827_, lean_object* v_b_3828_, lean_object* v_c_3829_){
_start:
{
lean_object* v___x_3830_; 
v___x_3830_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___redArg(v_upperBound_3824_, v_a_3827_, v_b_3828_);
return v___x_3830_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1___boxed(lean_object* v_upperBound_3831_, lean_object* v_inst_3832_, lean_object* v_R_3833_, lean_object* v_a_3834_, lean_object* v_b_3835_, lean_object* v_c_3836_){
_start:
{
lean_object* v_res_3837_; 
v_res_3837_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_applicationWithSomeFilled_spec__1(v_upperBound_3831_, v_inst_3832_, v_R_3833_, v_a_3834_, v_b_3835_, v_c_3836_);
lean_dec_ref(v_b_3835_);
lean_dec(v_upperBound_3831_);
return v_res_3837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(size_t v_sz_3838_, size_t v_i_3839_, lean_object* v_bs_3840_){
_start:
{
uint8_t v___x_3841_; 
v___x_3841_ = lean_usize_dec_lt(v_i_3839_, v_sz_3838_);
if (v___x_3841_ == 0)
{
return v_bs_3840_;
}
else
{
lean_object* v_v_3842_; lean_object* v___x_3843_; lean_object* v_bs_x27_3844_; lean_object* v___x_3845_; size_t v___x_3846_; size_t v___x_3847_; lean_object* v___x_3848_; 
v_v_3842_ = lean_array_uget(v_bs_3840_, v_i_3839_);
v___x_3843_ = lean_unsigned_to_nat(0u);
v_bs_x27_3844_ = lean_array_uset(v_bs_3840_, v_i_3839_, v___x_3843_);
v___x_3845_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3845_, 0, v_v_3842_);
lean_ctor_set_uint8(v___x_3845_, sizeof(void*)*1, v___x_3841_);
v___x_3846_ = ((size_t)1ULL);
v___x_3847_ = lean_usize_add(v_i_3839_, v___x_3846_);
v___x_3848_ = lean_array_uset(v_bs_x27_3844_, v_i_3839_, v___x_3845_);
v_i_3839_ = v___x_3847_;
v_bs_3840_ = v___x_3848_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0___boxed(lean_object* v_sz_3850_, lean_object* v_i_3851_, lean_object* v_bs_3852_){
_start:
{
size_t v_sz_boxed_3853_; size_t v_i_boxed_3854_; lean_object* v_res_3855_; 
v_sz_boxed_3853_ = lean_unbox_usize(v_sz_3850_);
lean_dec(v_sz_3850_);
v_i_boxed_3854_ = lean_unbox_usize(v_i_3851_);
lean_dec(v_i_3851_);
v_res_3855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(v_sz_boxed_3853_, v_i_boxed_3854_, v_bs_3852_);
return v_res_3855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_application(lean_object* v_terms_3856_, lean_object* v_format_3857_){
_start:
{
size_t v_sz_3858_; size_t v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; 
v_sz_3858_ = lean_array_size(v_terms_3856_);
v___x_3859_ = ((size_t)0ULL);
v___x_3860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_application_spec__0(v_sz_3858_, v___x_3859_, v_terms_3856_);
v___x_3861_ = l_Lean_Fmt_Layouts_applicationWithSomeFilled(v___x_3860_, v_format_3857_);
lean_dec_ref(v___x_3860_);
return v___x_3861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_application___boxed(lean_object* v_terms_3862_, lean_object* v_format_3863_){
_start:
{
lean_object* v_res_3864_; 
v_res_3864_ = l_Lean_Fmt_Layouts_application(v_terms_3862_, v_format_3863_);
lean_dec_ref(v_format_3863_);
return v_res_3864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_PseudoApplicationFormat_toApplicationFormat(lean_object* v_f_3865_){
_start:
{
uint8_t v_hardNestedFirstTerm_3866_; uint8_t v_sparse_3867_; uint8_t v_parenthesize_3868_; uint8_t v_respectPseudoAlignment_3869_; lean_object* v___x_3871_; uint8_t v_isShared_3872_; uint8_t v_isSharedCheck_3876_; 
v_hardNestedFirstTerm_3866_ = lean_ctor_get_uint8(v_f_3865_, 0);
v_sparse_3867_ = lean_ctor_get_uint8(v_f_3865_, 1);
v_parenthesize_3868_ = lean_ctor_get_uint8(v_f_3865_, 2);
v_respectPseudoAlignment_3869_ = lean_ctor_get_uint8(v_f_3865_, 3);
v_isSharedCheck_3876_ = !lean_is_exclusive(v_f_3865_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3871_ = v_f_3865_;
v_isShared_3872_ = v_isSharedCheck_3876_;
goto v_resetjp_3870_;
}
else
{
lean_dec(v_f_3865_);
v___x_3871_ = lean_box(0);
v_isShared_3872_ = v_isSharedCheck_3876_;
goto v_resetjp_3870_;
}
v_resetjp_3870_:
{
lean_object* v___x_3874_; 
if (v_isShared_3872_ == 0)
{
v___x_3874_ = v___x_3871_;
goto v_reusejp_3873_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v_reuseFailAlloc_3875_, 0, v_hardNestedFirstTerm_3866_);
lean_ctor_set_uint8(v_reuseFailAlloc_3875_, 1, v_sparse_3867_);
lean_ctor_set_uint8(v_reuseFailAlloc_3875_, 2, v_parenthesize_3868_);
lean_ctor_set_uint8(v_reuseFailAlloc_3875_, 3, v_respectPseudoAlignment_3869_);
v___x_3874_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3873_;
}
v_reusejp_3873_:
{
return v___x_3874_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object* v_terms_3877_, lean_object* v_format_3878_){
_start:
{
lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3879_ = l_Lean_Fmt_Layouts_Types_PseudoApplicationFormat_toApplicationFormat(v_format_3878_);
v___x_3880_ = l_Lean_Fmt_Layouts_application(v_terms_3877_, v___x_3879_);
lean_dec_ref(v___x_3879_);
return v___x_3880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl(lean_object* v_x_3881_){
_start:
{
lean_object* v___x_3882_; 
v___x_3882_ = lean_obj_tag_nat(v_x_3881_);
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl___boxed(lean_object* v_x_3883_){
_start:
{
lean_object* v_res_3884_; 
v_res_3884_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorIdx___impl(v_x_3883_);
lean_dec_ref(v_x_3883_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(lean_object* v_t_3885_, lean_object* v_k_3886_){
_start:
{
lean_object* v_doc_3887_; lean_object* v___x_3888_; 
v_doc_3887_ = lean_ctor_get(v_t_3885_, 0);
lean_inc_ref(v_doc_3887_);
lean_dec_ref(v_t_3885_);
v___x_3888_ = lean_apply_1(v_k_3886_, v_doc_3887_);
return v___x_3888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim(lean_object* v_motive_3889_, lean_object* v_ctorIdx_3890_, lean_object* v_t_3891_, lean_object* v_h_3892_, lean_object* v_k_3893_){
_start:
{
lean_object* v___x_3894_; 
v___x_3894_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3891_, v_k_3893_);
return v___x_3894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___boxed(lean_object* v_motive_3895_, lean_object* v_ctorIdx_3896_, lean_object* v_t_3897_, lean_object* v_h_3898_, lean_object* v_k_3899_){
_start:
{
lean_object* v_res_3900_; 
v_res_3900_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim(v_motive_3895_, v_ctorIdx_3896_, v_t_3897_, v_h_3898_, v_k_3899_);
lean_dec(v_ctorIdx_3896_);
return v_res_3900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_sep_elim___redArg(lean_object* v_t_3901_, lean_object* v_sep_3902_){
_start:
{
lean_object* v___x_3903_; 
v___x_3903_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3901_, v_sep_3902_);
return v___x_3903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_sep_elim(lean_object* v_motive_3904_, lean_object* v_t_3905_, lean_object* v_h_3906_, lean_object* v_sep_3907_){
_start:
{
lean_object* v___x_3908_; 
v___x_3908_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3905_, v_sep_3907_);
return v___x_3908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_elems_elim___redArg(lean_object* v_t_3909_, lean_object* v_elems_3910_){
_start:
{
lean_object* v___x_3911_; 
v___x_3911_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3909_, v_elems_3910_);
return v___x_3911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_elems_elim(lean_object* v_motive_3912_, lean_object* v_t_3913_, lean_object* v_h_3914_, lean_object* v_elems_3915_){
_start:
{
lean_object* v___x_3916_; 
v___x_3916_ = l_Lean_Fmt_Layouts_metaApplication_Term_ctorElim___redArg(v_t_3913_, v_elems_3915_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(size_t v_sz_3917_, size_t v_i_3918_, lean_object* v_bs_3919_){
_start:
{
uint8_t v___x_3920_; 
v___x_3920_ = lean_usize_dec_lt(v_i_3918_, v_sz_3917_);
if (v___x_3920_ == 0)
{
return v_bs_3919_;
}
else
{
lean_object* v_v_3921_; lean_object* v___x_3922_; lean_object* v_bs_x27_3923_; lean_object* v___y_3925_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; uint8_t v___x_3933_; 
v_v_3921_ = lean_array_uget(v_bs_3919_, v_i_3918_);
v___x_3922_ = lean_unsigned_to_nat(0u);
v_bs_x27_3923_ = lean_array_uset(v_bs_3919_, v_i_3918_, v___x_3922_);
v___x_3930_ = lean_usize_to_nat(v_i_3918_);
v___x_3931_ = lean_unsigned_to_nat(2u);
v___x_3932_ = lean_nat_mod(v___x_3930_, v___x_3931_);
lean_dec(v___x_3930_);
v___x_3933_ = lean_nat_dec_eq(v___x_3932_, v___x_3922_);
lean_dec(v___x_3932_);
if (v___x_3933_ == 0)
{
lean_object* v___x_3934_; 
v___x_3934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3934_, 0, v_v_3921_);
v___y_3925_ = v___x_3934_;
goto v___jp_3924_;
}
else
{
lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; 
v___x_3935_ = lean_unsigned_to_nat(1u);
v___x_3936_ = lean_mk_empty_array_with_capacity(v___x_3935_);
v___x_3937_ = lean_array_push(v___x_3936_, v_v_3921_);
v___x_3938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3938_, 0, v___x_3937_);
v___y_3925_ = v___x_3938_;
goto v___jp_3924_;
}
v___jp_3924_:
{
size_t v___x_3926_; size_t v___x_3927_; lean_object* v___x_3928_; 
v___x_3926_ = ((size_t)1ULL);
v___x_3927_ = lean_usize_add(v_i_3918_, v___x_3926_);
v___x_3928_ = lean_array_uset(v_bs_x27_3923_, v_i_3918_, v___y_3925_);
v_i_3918_ = v___x_3927_;
v_bs_3919_ = v___x_3928_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg___boxed(lean_object* v_sz_3939_, lean_object* v_i_3940_, lean_object* v_bs_3941_){
_start:
{
size_t v_sz_boxed_3942_; size_t v_i_boxed_3943_; lean_object* v_res_3944_; 
v_sz_boxed_3942_ = lean_unbox_usize(v_sz_3939_);
lean_dec(v_sz_3939_);
v_i_boxed_3943_ = lean_unbox_usize(v_i_3940_);
lean_dec(v_i_3940_);
v_res_3944_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(v_sz_boxed_3942_, v_i_boxed_3943_, v_bs_3941_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(lean_object* v_elems_3945_){
_start:
{
size_t v_sz_3946_; size_t v___x_3947_; lean_object* v___x_3948_; 
v_sz_3946_ = lean_array_size(v_elems_3945_);
v___x_3947_ = ((size_t)0ULL);
v___x_3948_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(v_sz_3946_, v___x_3947_, v_elems_3945_);
return v___x_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray(lean_object* v_s_3949_, lean_object* v_elems_3950_){
_start:
{
lean_object* v___x_3951_; 
v___x_3951_ = l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(v_elems_3950_);
return v___x_3951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___boxed(lean_object* v_s_3952_, lean_object* v_elems_3953_){
_start:
{
lean_object* v_res_3954_; 
v_res_3954_ = l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray(v_s_3952_, v_elems_3953_);
lean_dec_ref(v_s_3952_);
return v_res_3954_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0(lean_object* v_as_3955_, size_t v_sz_3956_, size_t v_i_3957_, lean_object* v_bs_3958_){
_start:
{
lean_object* v___x_3959_; 
v___x_3959_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___redArg(v_sz_3956_, v_i_3957_, v_bs_3958_);
return v___x_3959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0___boxed(lean_object* v_as_3960_, lean_object* v_sz_3961_, lean_object* v_i_3962_, lean_object* v_bs_3963_){
_start:
{
size_t v_sz_boxed_3964_; size_t v_i_boxed_3965_; lean_object* v_res_3966_; 
v_sz_boxed_3964_ = lean_unbox_usize(v_sz_3961_);
lean_dec(v_sz_3961_);
v_i_boxed_3965_ = lean_unbox_usize(v_i_3962_);
lean_dec(v_i_3962_);
v_res_3966_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_Term_ofSepArray_spec__0(v_as_3960_, v_sz_boxed_3964_, v_i_boxed_3965_, v_bs_3963_);
lean_dec_ref(v_as_3960_);
return v_res_3966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(size_t v_sz_3969_, size_t v_i_3970_, lean_object* v_bs_3971_){
_start:
{
uint8_t v___x_3972_; 
v___x_3972_ = lean_usize_dec_lt(v_i_3970_, v_sz_3969_);
if (v___x_3972_ == 0)
{
return v_bs_3971_;
}
else
{
lean_object* v_v_3973_; lean_object* v___x_3974_; lean_object* v_bs_x27_3975_; lean_object* v___y_3977_; 
v_v_3973_ = lean_array_uget(v_bs_3971_, v_i_3970_);
v___x_3974_ = lean_unsigned_to_nat(0u);
v_bs_x27_3975_ = lean_array_uset(v_bs_3971_, v_i_3970_, v___x_3974_);
if (lean_obj_tag(v_v_3973_) == 0)
{
v___y_3977_ = v_v_3973_;
goto v___jp_3976_;
}
else
{
lean_object* v_docs_3982_; lean_object* v___x_3984_; uint8_t v_isShared_3985_; uint8_t v_isSharedCheck_3996_; 
v_docs_3982_ = lean_ctor_get(v_v_3973_, 0);
v_isSharedCheck_3996_ = !lean_is_exclusive(v_v_3973_);
if (v_isSharedCheck_3996_ == 0)
{
v___x_3984_ = v_v_3973_;
v_isShared_3985_ = v_isSharedCheck_3996_;
goto v_resetjp_3983_;
}
else
{
lean_inc(v_docs_3982_);
lean_dec(v_v_3973_);
v___x_3984_ = lean_box(0);
v_isShared_3985_ = v_isSharedCheck_3996_;
goto v_resetjp_3983_;
}
v_resetjp_3983_:
{
lean_object* v___x_3986_; lean_object* v___x_3987_; uint8_t v___x_3988_; 
v___x_3986_ = lean_array_get_size(v_docs_3982_);
v___x_3987_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_3988_ = lean_nat_dec_lt(v___x_3974_, v___x_3986_);
if (v___x_3988_ == 0)
{
lean_object* v___x_3989_; 
lean_del_object(v___x_3984_);
lean_dec_ref(v_docs_3982_);
v___x_3989_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___closed__0));
v___y_3977_ = v___x_3989_;
goto v___jp_3976_;
}
else
{
size_t v___x_3990_; size_t v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3994_; 
v___x_3990_ = ((size_t)0ULL);
v___x_3991_ = lean_usize_of_nat(v___x_3986_);
v___x_3992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_docs_3982_, v___x_3990_, v___x_3991_, v___x_3987_);
lean_dec_ref(v_docs_3982_);
if (v_isShared_3985_ == 0)
{
lean_ctor_set(v___x_3984_, 0, v___x_3992_);
v___x_3994_ = v___x_3984_;
goto v_reusejp_3993_;
}
else
{
lean_object* v_reuseFailAlloc_3995_; 
v_reuseFailAlloc_3995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3995_, 0, v___x_3992_);
v___x_3994_ = v_reuseFailAlloc_3995_;
goto v_reusejp_3993_;
}
v_reusejp_3993_:
{
v___y_3977_ = v___x_3994_;
goto v___jp_3976_;
}
}
}
}
v___jp_3976_:
{
size_t v___x_3978_; size_t v___x_3979_; lean_object* v___x_3980_; 
v___x_3978_ = ((size_t)1ULL);
v___x_3979_ = lean_usize_add(v_i_3970_, v___x_3978_);
v___x_3980_ = lean_array_uset(v_bs_x27_3975_, v_i_3970_, v___y_3977_);
v_i_3970_ = v___x_3979_;
v_bs_3971_ = v___x_3980_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1___boxed(lean_object* v_sz_3997_, lean_object* v_i_3998_, lean_object* v_bs_3999_){
_start:
{
size_t v_sz_boxed_4000_; size_t v_i_boxed_4001_; lean_object* v_res_4002_; 
v_sz_boxed_4000_ = lean_unbox_usize(v_sz_3997_);
lean_dec(v_sz_3997_);
v_i_boxed_4001_ = lean_unbox_usize(v_i_3998_);
lean_dec(v_i_3998_);
v_res_4002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(v_sz_boxed_4000_, v_i_boxed_4001_, v_bs_3999_);
return v_res_4002_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(lean_object* v_as_4003_, lean_object* v_j_4004_){
_start:
{
lean_object* v___x_4009_; uint8_t v___x_4010_; 
v___x_4009_ = lean_array_get_size(v_as_4003_);
v___x_4010_ = lean_nat_dec_lt(v_j_4004_, v___x_4009_);
if (v___x_4010_ == 0)
{
lean_object* v___x_4011_; 
lean_dec(v_j_4004_);
v___x_4011_ = lean_box(0);
return v___x_4011_;
}
else
{
lean_object* v___x_4012_; 
v___x_4012_ = lean_array_fget(v_as_4003_, v_j_4004_);
if (lean_obj_tag(v___x_4012_) == 0)
{
lean_dec_ref_known(v___x_4012_, 1);
goto v___jp_4005_;
}
else
{
lean_object* v_docs_4013_; lean_object* v___x_4015_; uint8_t v_isShared_4016_; uint8_t v_isSharedCheck_4023_; 
v_docs_4013_ = lean_ctor_get(v___x_4012_, 0);
v_isSharedCheck_4023_ = !lean_is_exclusive(v___x_4012_);
if (v_isSharedCheck_4023_ == 0)
{
v___x_4015_ = v___x_4012_;
v_isShared_4016_ = v_isSharedCheck_4023_;
goto v_resetjp_4014_;
}
else
{
lean_inc(v_docs_4013_);
lean_dec(v___x_4012_);
v___x_4015_ = lean_box(0);
v_isShared_4016_ = v_isSharedCheck_4023_;
goto v_resetjp_4014_;
}
v_resetjp_4014_:
{
lean_object* v___x_4017_; lean_object* v___x_4018_; uint8_t v___x_4019_; 
v___x_4017_ = lean_array_get_size(v_docs_4013_);
lean_dec_ref(v_docs_4013_);
v___x_4018_ = lean_unsigned_to_nat(0u);
v___x_4019_ = lean_nat_dec_eq(v___x_4017_, v___x_4018_);
if (v___x_4019_ == 0)
{
lean_object* v___x_4021_; 
if (v_isShared_4016_ == 0)
{
lean_ctor_set(v___x_4015_, 0, v_j_4004_);
v___x_4021_ = v___x_4015_;
goto v_reusejp_4020_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v_j_4004_);
v___x_4021_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4020_;
}
v_reusejp_4020_:
{
return v___x_4021_;
}
}
else
{
lean_del_object(v___x_4015_);
goto v___jp_4005_;
}
}
}
}
v___jp_4005_:
{
lean_object* v___x_4006_; lean_object* v___x_4007_; 
v___x_4006_ = lean_unsigned_to_nat(1u);
v___x_4007_ = lean_nat_add(v_j_4004_, v___x_4006_);
lean_dec(v_j_4004_);
v_j_4004_ = v___x_4007_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2___boxed(lean_object* v_as_4024_, lean_object* v_j_4025_){
_start:
{
lean_object* v_res_4026_; 
v_res_4026_ = l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(v_as_4024_, v_j_4025_);
lean_dec_ref(v_as_4024_);
return v_res_4026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(size_t v_sz_4027_, size_t v_i_4028_, lean_object* v_bs_4029_){
_start:
{
uint8_t v___x_4030_; 
v___x_4030_ = lean_usize_dec_lt(v_i_4028_, v_sz_4027_);
if (v___x_4030_ == 0)
{
return v_bs_4029_;
}
else
{
lean_object* v_v_4031_; lean_object* v___x_4032_; lean_object* v_bs_x27_4033_; lean_object* v___y_4035_; 
v_v_4031_ = lean_array_uget(v_bs_4029_, v_i_4028_);
v___x_4032_ = lean_unsigned_to_nat(0u);
v_bs_x27_4033_ = lean_array_uset(v_bs_4029_, v_i_4028_, v___x_4032_);
if (lean_obj_tag(v_v_4031_) == 0)
{
lean_object* v_doc_4040_; 
v_doc_4040_ = lean_ctor_get(v_v_4031_, 0);
lean_inc_ref(v_doc_4040_);
lean_dec_ref_known(v_v_4031_, 1);
v___y_4035_ = v_doc_4040_;
goto v___jp_4034_;
}
else
{
lean_object* v_docs_4041_; lean_object* v___x_4042_; 
v_docs_4041_ = lean_ctor_get(v_v_4031_, 0);
lean_inc_ref(v_docs_4041_);
lean_dec_ref_known(v_v_4031_, 1);
v___x_4042_ = l_Lean_Fmt_Layouts_fill(v_docs_4041_);
lean_dec_ref(v_docs_4041_);
v___y_4035_ = v___x_4042_;
goto v___jp_4034_;
}
v___jp_4034_:
{
size_t v___x_4036_; size_t v___x_4037_; lean_object* v___x_4038_; 
v___x_4036_ = ((size_t)1ULL);
v___x_4037_ = lean_usize_add(v_i_4028_, v___x_4036_);
v___x_4038_ = lean_array_uset(v_bs_x27_4033_, v_i_4028_, v___y_4035_);
v_i_4028_ = v___x_4037_;
v_bs_4029_ = v___x_4038_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0___boxed(lean_object* v_sz_4043_, lean_object* v_i_4044_, lean_object* v_bs_4045_){
_start:
{
size_t v_sz_boxed_4046_; size_t v_i_boxed_4047_; lean_object* v_res_4048_; 
v_sz_boxed_4046_ = lean_unbox_usize(v_sz_4043_);
lean_dec(v_sz_4043_);
v_i_boxed_4047_ = lean_unbox_usize(v_i_4044_);
lean_dec(v_i_4044_);
v_res_4048_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(v_sz_boxed_4046_, v_i_boxed_4047_, v_bs_4045_);
return v_res_4048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_metaApplication(lean_object* v_lb_4050_, lean_object* v_terms_4051_, lean_object* v_rb_4052_){
_start:
{
lean_object* v_terms_4054_; size_t v_sz_4062_; size_t v___x_4063_; lean_object* v_terms_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; uint8_t v___x_4067_; 
v_sz_4062_ = lean_array_size(v_terms_4051_);
v___x_4063_ = ((size_t)0ULL);
v_terms_4064_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__1(v_sz_4062_, v___x_4063_, v_terms_4051_);
v___x_4065_ = lean_unsigned_to_nat(1u);
v___x_4066_ = lean_array_get_size(v_terms_4064_);
v___x_4067_ = lean_nat_dec_lt(v___x_4065_, v___x_4066_);
if (v___x_4067_ == 0)
{
v_terms_4054_ = v_terms_4064_;
goto v___jp_4053_;
}
else
{
lean_object* v___x_4068_; lean_object* v_firstElemsIdx_x3f_4069_; 
v___x_4068_ = lean_unsigned_to_nat(0u);
v_firstElemsIdx_x3f_4069_ = l_Array_findIdx_x3f_loop___at___00Lean_Fmt_Layouts_metaApplication_spec__2(v_terms_4064_, v___x_4068_);
if (lean_obj_tag(v_firstElemsIdx_x3f_4069_) == 0)
{
v_terms_4054_ = v_terms_4064_;
goto v___jp_4053_;
}
else
{
lean_object* v_val_4070_; uint8_t v___x_4071_; 
v_val_4070_ = lean_ctor_get(v_firstElemsIdx_x3f_4069_, 0);
lean_inc(v_val_4070_);
lean_dec_ref_known(v_firstElemsIdx_x3f_4069_, 1);
v___x_4071_ = lean_nat_dec_lt(v_val_4070_, v___x_4066_);
if (v___x_4071_ == 0)
{
lean_dec(v_val_4070_);
v_terms_4054_ = v_terms_4064_;
goto v___jp_4053_;
}
else
{
lean_object* v_v_4072_; lean_object* v___x_4073_; lean_object* v_xs_x27_4074_; lean_object* v___y_4076_; 
v_v_4072_ = lean_array_fget(v_terms_4064_, v_val_4070_);
v___x_4073_ = lean_box(0);
v_xs_x27_4074_ = lean_array_fset(v_terms_4064_, v_val_4070_, v___x_4073_);
if (lean_obj_tag(v_v_4072_) == 0)
{
v___y_4076_ = v_v_4072_;
goto v___jp_4075_;
}
else
{
lean_object* v_docs_4078_; lean_object* v___x_4079_; uint8_t v___x_4080_; 
v_docs_4078_ = lean_ctor_get(v_v_4072_, 0);
v___x_4079_ = lean_array_get_size(v_docs_4078_);
v___x_4080_ = lean_nat_dec_lt(v___x_4068_, v___x_4079_);
if (v___x_4080_ == 0)
{
v___y_4076_ = v_v_4072_;
goto v___jp_4075_;
}
else
{
lean_object* v___x_4082_; uint8_t v_isShared_4083_; uint8_t v_isSharedCheck_4091_; 
lean_inc_ref(v_docs_4078_);
v_isSharedCheck_4091_ = !lean_is_exclusive(v_v_4072_);
if (v_isSharedCheck_4091_ == 0)
{
lean_object* v_unused_4092_; 
v_unused_4092_ = lean_ctor_get(v_v_4072_, 0);
lean_dec(v_unused_4092_);
v___x_4082_ = v_v_4072_;
v_isShared_4083_ = v_isSharedCheck_4091_;
goto v_resetjp_4081_;
}
else
{
lean_dec(v_v_4072_);
v___x_4082_ = lean_box(0);
v_isShared_4083_ = v_isSharedCheck_4091_;
goto v_resetjp_4081_;
}
v_resetjp_4081_:
{
lean_object* v_v_4084_; lean_object* v_xs_x27_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; lean_object* v___x_4089_; 
v_v_4084_ = lean_array_fget(v_docs_4078_, v___x_4068_);
v_xs_x27_4085_ = lean_array_fset(v_docs_4078_, v___x_4068_, v___x_4073_);
v___x_4086_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4084_);
v___x_4087_ = lean_array_fset(v_xs_x27_4085_, v___x_4068_, v___x_4086_);
if (v_isShared_4083_ == 0)
{
lean_ctor_set(v___x_4082_, 0, v___x_4087_);
v___x_4089_ = v___x_4082_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4090_; 
v_reuseFailAlloc_4090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4090_, 0, v___x_4087_);
v___x_4089_ = v_reuseFailAlloc_4090_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
v___y_4076_ = v___x_4089_;
goto v___jp_4075_;
}
}
}
}
v___jp_4075_:
{
lean_object* v___x_4077_; 
v___x_4077_ = lean_array_fset(v_xs_x27_4074_, v_val_4070_, v___y_4076_);
lean_dec(v_val_4070_);
v_terms_4054_ = v___x_4077_;
goto v___jp_4053_;
}
}
}
}
v___jp_4053_:
{
lean_object* v___x_4055_; size_t v_sz_4056_; size_t v___x_4057_; lean_object* v_terms_x27_4058_; lean_object* v_terms_x27_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
v___x_4055_ = ((lean_object*)(l_Lean_Fmt_Layouts_metaApplication___closed__0));
v_sz_4056_ = lean_array_size(v_terms_4054_);
v___x_4057_ = ((size_t)0ULL);
v_terms_x27_4058_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_metaApplication_spec__0(v_sz_4056_, v___x_4057_, v_terms_4054_);
v_terms_x27_4059_ = l_Lean_Fmt_Layouts_sepFill(v___x_4055_, v_terms_x27_4058_);
lean_dec_ref(v_terms_x27_4058_);
v___x_4060_ = ((lean_object*)(l_Lean_Fmt_Layouts_parens___closed__0));
v___x_4061_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4050_, v_terms_x27_4059_, v_rb_4052_, v___x_4060_);
return v___x_4061_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_pipeOperator(lean_object* v_chain_4095_){
_start:
{
lean_object* v___x_4096_; lean_object* v___x_4097_; 
v___x_4096_ = ((lean_object*)(l_Lean_Fmt_Layouts_pipeOperator___closed__0));
v___x_4097_ = l_Lean_Fmt_Layouts_infixOperator(v_chain_4095_, v___x_4096_);
return v___x_4097_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0(void){
_start:
{
uint8_t v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; 
v___x_4098_ = 1;
v___x_4099_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_4100_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4100_, 0, v___x_4099_);
lean_ctor_set_uint8(v___x_4100_, sizeof(void*)*1, v___x_4098_);
return v___x_4100_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default(void){
_start:
{
lean_object* v___x_4101_; 
v___x_4101_ = lean_obj_once(&l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0, &l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0_once, _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default___closed__0);
return v___x_4101_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_Types_instInhabitedBlock(void){
_start:
{
lean_object* v___x_4102_; 
v___x_4102_ = l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
return v___x_4102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___lam__0(lean_object* v_block_4103_){
_start:
{
uint8_t v___x_4104_; lean_object* v___x_4105_; 
v___x_4104_ = 1;
v___x_4105_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4105_, 0, v_block_4103_);
lean_ctor_set_uint8(v___x_4105_, sizeof(void*)*1, v___x_4104_);
return v___x_4105_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(lean_object* v_val_4108_, uint8_t v___x_4109_, lean_object* v___x_4110_, lean_object* v_____r_4111_, lean_object* v_stickyAcc_4112_){
_start:
{
lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; 
v___x_4113_ = l_Lean_Fmt_TaggedDoc_withStickyAlt_Config_ofSticky(v_val_4108_, v___x_4109_);
v___x_4114_ = l_Lean_Fmt_TaggedDoc_withStickyAlt(v___x_4110_, v_stickyAcc_4112_, v___x_4113_);
lean_dec(v___x_4113_);
v___x_4115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4115_, 0, v___x_4114_);
return v___x_4115_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1___boxed(lean_object* v_val_4116_, lean_object* v___x_4117_, lean_object* v___x_4118_, lean_object* v_____r_4119_, lean_object* v_stickyAcc_4120_){
_start:
{
uint8_t v___x_1445__boxed_4121_; lean_object* v_res_4122_; 
v___x_1445__boxed_4121_ = lean_unbox(v___x_4117_);
v_res_4122_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(v_val_4116_, v___x_1445__boxed_4121_, v___x_4118_, v_____r_4119_, v_stickyAcc_4120_);
lean_dec_ref(v_val_4116_);
return v_res_4122_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(lean_object* v_upperBound_4123_, lean_object* v___y_4124_, lean_object* v___x_4125_, lean_object* v_a_4126_, lean_object* v_b_4127_){
_start:
{
uint8_t v___x_4128_; 
v___x_4128_ = lean_nat_dec_lt(v_a_4126_, v_upperBound_4123_);
if (v___x_4128_ == 0)
{
lean_dec(v_a_4126_);
return v_b_4127_;
}
else
{
lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v_block_4131_; uint8_t v_hardNestedIfFirst_4132_; lean_object* v___x_4133_; lean_object* v_a_4135_; lean_object* v___y_4139_; lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v___x_4129_ = l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
v___x_4130_ = lean_array_get_borrowed(v___x_4129_, v___y_4124_, v_a_4126_);
v_block_4131_ = lean_ctor_get(v___x_4130_, 0);
v_hardNestedIfFirst_4132_ = lean_ctor_get_uint8(v___x_4130_, sizeof(void*)*1);
v___x_4133_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_b_4127_);
v___x_4142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4142_, 0, v_b_4127_);
v___x_4143_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4___closed__0);
v___x_4144_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4142_, v___x_4143_);
v___x_4145_ = lean_box(0);
lean_inc_ref_n(v_block_4131_, 2);
v___x_4146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4146_, 0, v_block_4131_);
v___x_4147_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4147_, 0, v___x_4145_);
lean_ctor_set(v___x_4147_, 1, v___x_4146_);
lean_ctor_set(v___x_4147_, 2, v___x_4145_);
v___x_4148_ = lean_unsigned_to_nat(2u);
v___x_4149_ = lean_mk_empty_array_with_capacity(v___x_4148_);
lean_inc_ref(v___x_4149_);
v___x_4150_ = lean_array_push(v___x_4149_, v___x_4144_);
v___x_4151_ = lean_array_push(v___x_4150_, v___x_4147_);
v___x_4152_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4151_);
lean_dec_ref(v___x_4151_);
v___x_4153_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_4152_);
v___x_4154_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_block_4131_);
if (lean_obj_tag(v___x_4154_) == 0)
{
lean_dec_ref(v___x_4149_);
lean_dec_ref(v_b_4127_);
v_a_4135_ = v___x_4153_;
goto v___jp_4134_;
}
else
{
lean_object* v_val_4155_; lean_object* v___x_4157_; uint8_t v_isShared_4158_; uint8_t v_isSharedCheck_4179_; 
v_val_4155_ = lean_ctor_get(v___x_4154_, 0);
v_isSharedCheck_4179_ = !lean_is_exclusive(v___x_4154_);
if (v_isSharedCheck_4179_ == 0)
{
v___x_4157_ = v___x_4154_;
v_isShared_4158_ = v_isSharedCheck_4179_;
goto v_resetjp_4156_;
}
else
{
lean_inc(v_val_4155_);
lean_dec(v___x_4154_);
v___x_4157_ = lean_box(0);
v_isShared_4158_ = v_isSharedCheck_4179_;
goto v_resetjp_4156_;
}
v_resetjp_4156_:
{
lean_object* v_stickyVariant_4159_; lean_object* v___x_4160_; lean_object* v___x_4162_; 
v_stickyVariant_4159_ = lean_ctor_get(v_val_4155_, 0);
v___x_4160_ = l_Lean_Fmt_TaggedDoc_flattened(v_b_4127_);
if (v_isShared_4158_ == 0)
{
lean_ctor_set(v___x_4157_, 0, v___x_4160_);
v___x_4162_ = v___x_4157_;
goto v_reusejp_4161_;
}
else
{
lean_object* v_reuseFailAlloc_4178_; 
v_reuseFailAlloc_4178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4178_, 0, v___x_4160_);
v___x_4162_ = v_reuseFailAlloc_4178_;
goto v_reusejp_4161_;
}
v_reusejp_4161_:
{
lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; 
v___x_4163_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1);
v___x_4164_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4162_, v___x_4163_);
lean_inc_ref(v_stickyVariant_4159_);
v___x_4165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4165_, 0, v_stickyVariant_4159_);
v___x_4166_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4166_, 0, v___x_4145_);
lean_ctor_set(v___x_4166_, 1, v___x_4165_);
lean_ctor_set(v___x_4166_, 2, v___x_4145_);
v___x_4167_ = lean_array_push(v___x_4149_, v___x_4164_);
v___x_4168_ = lean_array_push(v___x_4167_, v___x_4166_);
v___x_4169_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4168_);
lean_dec_ref(v___x_4168_);
if (v_hardNestedIfFirst_4132_ == 0)
{
goto v___jp_4170_;
}
else
{
lean_object* v___x_4173_; uint8_t v___x_4174_; 
v___x_4173_ = lean_nat_sub(v___x_4125_, v___x_4133_);
v___x_4174_ = lean_nat_dec_lt(v_a_4126_, v___x_4173_);
lean_dec(v___x_4173_);
if (v___x_4174_ == 0)
{
goto v___jp_4170_;
}
else
{
lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; 
v___x_4175_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_4169_);
v___x_4176_ = lean_box(0);
v___x_4177_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(v_val_4155_, v___x_4128_, v___x_4153_, v___x_4176_, v___x_4175_);
lean_dec(v_val_4155_);
v___y_4139_ = v___x_4177_;
goto v___jp_4138_;
}
}
v___jp_4170_:
{
lean_object* v___x_4171_; lean_object* v___x_4172_; 
v___x_4171_ = lean_box(0);
v___x_4172_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___lam__1(v_val_4155_, v___x_4128_, v___x_4153_, v___x_4171_, v___x_4169_);
lean_dec(v_val_4155_);
v___y_4139_ = v___x_4172_;
goto v___jp_4138_;
}
}
}
}
v___jp_4134_:
{
lean_object* v___x_4136_; 
v___x_4136_ = lean_nat_add(v_a_4126_, v___x_4133_);
lean_dec(v_a_4126_);
v_a_4126_ = v___x_4136_;
v_b_4127_ = v_a_4135_;
goto _start;
}
v___jp_4138_:
{
if (lean_obj_tag(v___y_4139_) == 0)
{
lean_object* v_a_4140_; 
lean_dec(v_a_4126_);
v_a_4140_ = lean_ctor_get(v___y_4139_, 0);
lean_inc(v_a_4140_);
lean_dec_ref_known(v___y_4139_, 1);
return v_a_4140_;
}
else
{
lean_object* v_a_4141_; 
v_a_4141_ = lean_ctor_get(v___y_4139_, 0);
lean_inc(v_a_4141_);
lean_dec_ref_known(v___y_4139_, 1);
v_a_4135_ = v_a_4141_;
goto v___jp_4134_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg___boxed(lean_object* v_upperBound_4180_, lean_object* v___y_4181_, lean_object* v___x_4182_, lean_object* v_a_4183_, lean_object* v_b_4184_){
_start:
{
lean_object* v_res_4185_; 
v_res_4185_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(v_upperBound_4180_, v___y_4181_, v___x_4182_, v_a_4183_, v_b_4184_);
lean_dec(v___x_4182_);
lean_dec_ref(v___y_4181_);
lean_dec(v_upperBound_4180_);
return v_res_4185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(lean_object* v_as_4186_, size_t v_i_4187_, size_t v_stop_4188_, lean_object* v_b_4189_){
_start:
{
lean_object* v___y_4191_; uint8_t v___x_4195_; 
v___x_4195_ = lean_usize_dec_eq(v_i_4187_, v_stop_4188_);
if (v___x_4195_ == 0)
{
lean_object* v___x_4196_; lean_object* v_block_4197_; uint8_t v___x_4198_; 
v___x_4196_ = lean_array_uget_borrowed(v_as_4186_, v_i_4187_);
v_block_4197_ = lean_ctor_get(v___x_4196_, 0);
v___x_4198_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_block_4197_);
if (v___x_4198_ == 0)
{
lean_object* v___x_4199_; 
lean_inc(v___x_4196_);
v___x_4199_ = lean_array_push(v_b_4189_, v___x_4196_);
v___y_4191_ = v___x_4199_;
goto v___jp_4190_;
}
else
{
v___y_4191_ = v_b_4189_;
goto v___jp_4190_;
}
}
else
{
return v_b_4189_;
}
v___jp_4190_:
{
size_t v___x_4192_; size_t v___x_4193_; 
v___x_4192_ = ((size_t)1ULL);
v___x_4193_ = lean_usize_add(v_i_4187_, v___x_4192_);
v_i_4187_ = v___x_4193_;
v_b_4189_ = v___y_4191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1___boxed(lean_object* v_as_4200_, lean_object* v_i_4201_, lean_object* v_stop_4202_, lean_object* v_b_4203_){
_start:
{
size_t v_i_boxed_4204_; size_t v_stop_boxed_4205_; lean_object* v_res_4206_; 
v_i_boxed_4204_ = lean_unbox_usize(v_i_4201_);
lean_dec(v_i_4201_);
v_stop_boxed_4205_ = lean_unbox_usize(v_stop_4202_);
lean_dec(v_stop_4202_);
v_res_4206_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(v_as_4200_, v_i_boxed_4204_, v_stop_boxed_4205_, v_b_4203_);
lean_dec_ref(v_as_4200_);
return v_res_4206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_blocks(lean_object* v_blocks_4209_, uint8_t v_format_4210_){
_start:
{
lean_object* v___y_4212_; lean_object* v___y_4213_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___y_4221_; lean_object* v___x_4231_; lean_object* v___x_4232_; uint8_t v___x_4233_; 
v___x_4218_ = l_Lean_Fmt_Layouts_Types_instInhabitedBlock_default;
v___x_4219_ = lean_unsigned_to_nat(0u);
v___x_4231_ = lean_array_get_size(v_blocks_4209_);
v___x_4232_ = ((lean_object*)(l_Lean_Fmt_Layouts_blocks___closed__0));
v___x_4233_ = lean_nat_dec_lt(v___x_4219_, v___x_4231_);
if (v___x_4233_ == 0)
{
v___y_4221_ = v___x_4232_;
goto v___jp_4220_;
}
else
{
size_t v___x_4234_; size_t v___x_4235_; lean_object* v___x_4236_; 
v___x_4234_ = ((size_t)0ULL);
v___x_4235_ = lean_usize_of_nat(v___x_4231_);
v___x_4236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_blocks_spec__1(v_blocks_4209_, v___x_4234_, v___x_4235_, v___x_4232_);
v___y_4221_ = v___x_4236_;
goto v___jp_4220_;
}
v___jp_4211_:
{
lean_object* v___x_4216_; 
v___x_4216_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(v___y_4213_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_);
lean_dec_ref(v___y_4212_);
lean_dec(v___y_4213_);
if (v_format_4210_ == 0)
{
return v___x_4216_;
}
else
{
lean_object* v___x_4217_; 
v___x_4217_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4216_);
return v___x_4217_;
}
}
v___jp_4220_:
{
lean_object* v___x_4222_; uint8_t v___x_4223_; 
v___x_4222_ = lean_array_get_size(v___y_4221_);
v___x_4223_ = lean_nat_dec_eq(v___x_4222_, v___x_4219_);
if (v___x_4223_ == 0)
{
lean_object* v___x_4224_; lean_object* v_block_4225_; uint8_t v_hardNestedIfFirst_4226_; lean_object* v___x_4227_; uint8_t v___x_4228_; 
v___x_4224_ = lean_array_get_borrowed(v___x_4218_, v___y_4221_, v___x_4219_);
v_block_4225_ = lean_ctor_get(v___x_4224_, 0);
v_hardNestedIfFirst_4226_ = lean_ctor_get_uint8(v___x_4224_, sizeof(void*)*1);
v___x_4227_ = lean_unsigned_to_nat(1u);
v___x_4228_ = lean_nat_dec_eq(v___x_4222_, v___x_4227_);
if (v___x_4228_ == 0)
{
if (v_hardNestedIfFirst_4226_ == 0)
{
lean_inc_ref(v_block_4225_);
v___y_4212_ = v___y_4221_;
v___y_4213_ = v___x_4222_;
v___y_4214_ = v___x_4227_;
v___y_4215_ = v_block_4225_;
goto v___jp_4211_;
}
else
{
lean_object* v___x_4229_; 
lean_inc_ref(v_block_4225_);
v___x_4229_ = l_Lean_Fmt_TaggedDoc_hardNested(v_block_4225_);
v___y_4212_ = v___y_4221_;
v___y_4213_ = v___x_4222_;
v___y_4214_ = v___x_4227_;
v___y_4215_ = v___x_4229_;
goto v___jp_4211_;
}
}
else
{
lean_inc_ref(v_block_4225_);
lean_dec_ref(v___y_4221_);
return v_block_4225_;
}
}
else
{
lean_object* v___x_4230_; 
lean_dec_ref(v___y_4221_);
v___x_4230_ = l_Lean_Fmt_TaggedDoc_empty;
return v___x_4230_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_blocks___boxed(lean_object* v_blocks_4237_, lean_object* v_format_4238_){
_start:
{
uint8_t v_format_boxed_4239_; lean_object* v_res_4240_; 
v_format_boxed_4239_ = lean_unbox(v_format_4238_);
v_res_4240_ = l_Lean_Fmt_Layouts_blocks(v_blocks_4237_, v_format_boxed_4239_);
lean_dec_ref(v_blocks_4237_);
return v_res_4240_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0(lean_object* v_upperBound_4241_, lean_object* v___y_4242_, lean_object* v___x_4243_, lean_object* v_inst_4244_, lean_object* v_R_4245_, lean_object* v_a_4246_, lean_object* v_b_4247_, lean_object* v_c_4248_){
_start:
{
lean_object* v___x_4249_; 
v___x_4249_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___redArg(v_upperBound_4241_, v___y_4242_, v___x_4243_, v_a_4246_, v_b_4247_);
return v___x_4249_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0___boxed(lean_object* v_upperBound_4250_, lean_object* v___y_4251_, lean_object* v___x_4252_, lean_object* v_inst_4253_, lean_object* v_R_4254_, lean_object* v_a_4255_, lean_object* v_b_4256_, lean_object* v_c_4257_){
_start:
{
lean_object* v_res_4258_; 
v_res_4258_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Layouts_blocks_spec__0(v_upperBound_4250_, v___y_4251_, v___x_4252_, v_inst_4253_, v_R_4254_, v_a_4255_, v_b_4256_, v_c_4257_);
lean_dec(v___x_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v_upperBound_4250_);
return v_res_4258_;
}
}
static lean_object* _init_l_Lean_Fmt_Layouts_tuple___closed__0(void){
_start:
{
uint8_t v___x_4259_; uint8_t v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; 
v___x_4259_ = 0;
v___x_4260_ = 1;
v___x_4261_ = l_Lean_Fmt_TaggedDoc_break;
v___x_4262_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_4262_, 0, v___x_4261_);
lean_ctor_set_uint8(v___x_4262_, sizeof(void*)*1, v___x_4260_);
lean_ctor_set_uint8(v___x_4262_, sizeof(void*)*1 + 1, v___x_4259_);
return v___x_4262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_tuple(lean_object* v_sep_4265_, lean_object* v_lb_4266_, lean_object* v_fields_4267_, lean_object* v_rb_4268_){
_start:
{
uint8_t v___x_4269_; lean_object* v_fields_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; uint8_t v___x_4273_; 
v___x_4269_ = 1;
lean_inc_ref(v_sep_4265_);
v_fields_4270_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_4265_, v_fields_4267_, v___x_4269_);
v___x_4271_ = lean_array_get_size(v_fields_4270_);
v___x_4272_ = lean_unsigned_to_nat(1u);
v___x_4273_ = lean_nat_dec_eq(v___x_4271_, v___x_4272_);
if (v___x_4273_ == 0)
{
lean_object* v___x_4274_; lean_object* v_fields_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; 
v___x_4274_ = lean_obj_once(&l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2, &l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2_once, _init_l_Lean_Fmt_Layouts_sepHorizontalOrVertical___closed__2);
v_fields_4275_ = l_Lean_Fmt_Layouts_sepArray(v_sep_4265_, v_fields_4270_, v___x_4274_);
lean_dec_ref(v_fields_4270_);
v___x_4276_ = lean_obj_once(&l_Lean_Fmt_Layouts_tuple___closed__0, &l_Lean_Fmt_Layouts_tuple___closed__0_once, _init_l_Lean_Fmt_Layouts_tuple___closed__0);
v___x_4277_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4266_, v_fields_4275_, v_rb_4268_, v___x_4276_);
return v___x_4277_;
}
else
{
lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; 
lean_dec_ref(v_sep_4265_);
v___x_4278_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_4279_ = lean_unsigned_to_nat(0u);
v___x_4280_ = lean_array_get(v___x_4278_, v_fields_4270_, v___x_4279_);
lean_dec_ref(v_fields_4270_);
v___x_4281_ = ((lean_object*)(l_Lean_Fmt_Layouts_tuple___closed__1));
v___x_4282_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4266_, v___x_4280_, v_rb_4268_, v___x_4281_);
return v___x_4282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_tuple___boxed(lean_object* v_sep_4283_, lean_object* v_lb_4284_, lean_object* v_fields_4285_, lean_object* v_rb_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l_Lean_Fmt_Layouts_tuple(v_sep_4283_, v_lb_4284_, v_fields_4285_, v_rb_4286_);
lean_dec_ref(v_fields_4285_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_collection(lean_object* v_sep_4288_, lean_object* v_lb_4289_, lean_object* v_elems_4290_, lean_object* v_rb_4291_, lean_object* v_format_4292_){
_start:
{
lean_object* v___y_4294_; uint8_t v___x_4309_; lean_object* v_elems_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; uint8_t v___x_4313_; 
v___x_4309_ = 1;
lean_inc_ref(v_sep_4288_);
v_elems_4310_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_sepArray_normalize(v_sep_4288_, v_elems_4290_, v___x_4309_);
v___x_4311_ = lean_unsigned_to_nat(1u);
v___x_4312_ = l_Lean_Fmt_TaggedDoc_SepArray_numElems___redArg(v_elems_4310_);
v___x_4313_ = lean_nat_dec_lt(v___x_4311_, v___x_4312_);
lean_dec(v___x_4312_);
if (v___x_4313_ == 0)
{
v___y_4294_ = v_elems_4310_;
goto v___jp_4293_;
}
else
{
lean_object* v___x_4314_; lean_object* v___x_4315_; uint8_t v___x_4316_; 
v___x_4314_ = lean_unsigned_to_nat(0u);
v___x_4315_ = lean_array_get_size(v_elems_4310_);
v___x_4316_ = lean_nat_dec_lt(v___x_4314_, v___x_4315_);
if (v___x_4316_ == 0)
{
v___y_4294_ = v_elems_4310_;
goto v___jp_4293_;
}
else
{
lean_object* v_v_4317_; lean_object* v___x_4318_; lean_object* v_xs_x27_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; 
v_v_4317_ = lean_array_fget(v_elems_4310_, v___x_4314_);
v___x_4318_ = lean_box(0);
v_xs_x27_4319_ = lean_array_fset(v_elems_4310_, v___x_4314_, v___x_4318_);
v___x_4320_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4317_);
v___x_4321_ = lean_array_fset(v_xs_x27_4319_, v___x_4314_, v___x_4320_);
v___y_4294_ = v___x_4321_;
goto v___jp_4293_;
}
}
v___jp_4293_:
{
uint8_t v_spacing_4295_; lean_object* v___x_4297_; uint8_t v_isShared_4298_; uint8_t v_isSharedCheck_4308_; 
v_spacing_4295_ = lean_ctor_get_uint8(v_format_4292_, 0);
v_isSharedCheck_4308_ = !lean_is_exclusive(v_format_4292_);
if (v_isSharedCheck_4308_ == 0)
{
v___x_4297_ = v_format_4292_;
v_isShared_4298_ = v_isSharedCheck_4308_;
goto v_resetjp_4296_;
}
else
{
lean_dec(v_format_4292_);
v___x_4297_ = lean_box(0);
v_isShared_4298_ = v_isSharedCheck_4308_;
goto v_resetjp_4296_;
}
v_resetjp_4296_:
{
lean_object* v___x_4299_; lean_object* v_fields_4300_; uint8_t v___x_4301_; lean_object* v___x_4303_; 
v___x_4299_ = l_Lean_Fmt_Layouts_sepFill(v_sep_4288_, v___y_4294_);
lean_dec_ref(v___y_4294_);
v_fields_4300_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4299_);
v___x_4301_ = 1;
if (v_isShared_4298_ == 0)
{
v___x_4303_ = v___x_4297_;
goto v_reusejp_4302_;
}
else
{
lean_object* v_reuseFailAlloc_4307_; 
v_reuseFailAlloc_4307_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_4307_, 0, v_spacing_4295_);
v___x_4303_ = v_reuseFailAlloc_4307_;
goto v_reusejp_4302_;
}
v_reusejp_4302_:
{
lean_object* v_doc_4304_; uint8_t v___x_4305_; lean_object* v___x_4306_; 
lean_ctor_set_uint8(v___x_4303_, 1, v___x_4301_);
v_doc_4304_ = l_Lean_Fmt_Layouts_bracketed(v_lb_4289_, v_fields_4300_, v_rb_4291_, v___x_4303_);
v___x_4305_ = 1;
lean_inc_ref(v_doc_4304_);
v___x_4306_ = l_Lean_Fmt_TaggedDoc_sticky(v_doc_4304_, v_doc_4304_, v___x_4305_);
return v___x_4306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_collection___boxed(lean_object* v_sep_4322_, lean_object* v_lb_4323_, lean_object* v_elems_4324_, lean_object* v_rb_4325_, lean_object* v_format_4326_){
_start:
{
lean_object* v_res_4327_; 
v_res_4327_ = l_Lean_Fmt_Layouts_collection(v_sep_4322_, v_lb_4323_, v_elems_4324_, v_rb_4325_, v_format_4326_);
lean_dec_ref(v_elems_4324_);
return v_res_4327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection___lam__0(lean_object* v_keyword_4328_, lean_object* v_collection_4329_){
_start:
{
lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; 
v___x_4330_ = lean_unsigned_to_nat(2u);
v___x_4331_ = lean_mk_empty_array_with_capacity(v___x_4330_);
v___x_4332_ = lean_array_push(v___x_4331_, v_keyword_4328_);
v___x_4333_ = lean_array_push(v___x_4332_, v_collection_4329_);
v___x_4334_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_4333_);
lean_dec_ref(v___x_4333_);
v___x_4335_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4334_);
return v___x_4335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection(lean_object* v_sep_4336_, lean_object* v_keyword_4337_, lean_object* v_lb_4338_, lean_object* v_elems_4339_, lean_object* v_rb_4340_, lean_object* v_format_4341_){
_start:
{
lean_object* v___f_4342_; lean_object* v_collection_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; 
v___f_4342_ = lean_alloc_closure((void*)(l_Lean_Fmt_Layouts_keywordPrefixedCollection___lam__0), 2, 1);
lean_closure_set(v___f_4342_, 0, v_keyword_4337_);
v_collection_4343_ = l_Lean_Fmt_Layouts_collection(v_sep_4336_, v_lb_4338_, v_elems_4339_, v_rb_4340_, v_format_4341_);
v___x_4344_ = lean_box(0);
v___x_4345_ = l_Lean_Fmt_TaggedDoc_propagateStickyness(v_collection_4343_, v___f_4342_, v___x_4344_);
return v___x_4345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection___boxed(lean_object* v_sep_4346_, lean_object* v_keyword_4347_, lean_object* v_lb_4348_, lean_object* v_elems_4349_, lean_object* v_rb_4350_, lean_object* v_format_4351_){
_start:
{
lean_object* v_res_4352_; 
v_res_4352_ = l_Lean_Fmt_Layouts_keywordPrefixedCollection(v_sep_4346_, v_keyword_4347_, v_lb_4348_, v_elems_4349_, v_rb_4350_, v_format_4351_);
lean_dec_ref(v_elems_4349_);
return v_res_4352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl(lean_object* v_x_4353_){
_start:
{
lean_object* v___x_4354_; 
v___x_4354_ = lean_obj_tag_nat(v_x_4353_);
return v___x_4354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl___boxed(lean_object* v_x_4355_){
_start:
{
lean_object* v_res_4356_; 
v_res_4356_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorIdx___impl(v_x_4355_);
lean_dec(v_x_4355_);
return v_res_4356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(lean_object* v_t_4357_, lean_object* v_k_4358_){
_start:
{
if (lean_obj_tag(v_t_4357_) == 0)
{
uint8_t v_respectPseudoAlignment_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; 
v_respectPseudoAlignment_4359_ = lean_ctor_get_uint8(v_t_4357_, 0);
v___x_4360_ = lean_box(v_respectPseudoAlignment_4359_);
v___x_4361_ = lean_apply_1(v_k_4358_, v___x_4360_);
return v___x_4361_;
}
else
{
return v_k_4358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg___boxed(lean_object* v_t_4362_, lean_object* v_k_4363_){
_start:
{
lean_object* v_res_4364_; 
v_res_4364_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4362_, v_k_4363_);
lean_dec(v_t_4362_);
return v_res_4364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim(lean_object* v_motive_4365_, lean_object* v_ctorIdx_4366_, lean_object* v_t_4367_, lean_object* v_h_4368_, lean_object* v_k_4369_){
_start:
{
lean_object* v___x_4370_; 
v___x_4370_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4367_, v_k_4369_);
return v___x_4370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___boxed(lean_object* v_motive_4371_, lean_object* v_ctorIdx_4372_, lean_object* v_t_4373_, lean_object* v_h_4374_, lean_object* v_k_4375_){
_start:
{
lean_object* v_res_4376_; 
v_res_4376_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim(v_motive_4371_, v_ctorIdx_4372_, v_t_4373_, v_h_4374_, v_k_4375_);
lean_dec(v_t_4373_);
lean_dec(v_ctorIdx_4372_);
return v_res_4376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg(lean_object* v_t_4377_, lean_object* v_local_4378_){
_start:
{
lean_object* v___x_4379_; 
v___x_4379_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4377_, v_local_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg___boxed(lean_object* v_t_4380_, lean_object* v_local_4381_){
_start:
{
lean_object* v_res_4382_; 
v_res_4382_ = l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___redArg(v_t_4380_, v_local_4381_);
lean_dec(v_t_4380_);
return v_res_4382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim(lean_object* v_motive_4383_, lean_object* v_t_4384_, lean_object* v_h_4385_, lean_object* v_local_4386_){
_start:
{
lean_object* v___x_4387_; 
v___x_4387_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4384_, v_local_4386_);
return v___x_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim___boxed(lean_object* v_motive_4388_, lean_object* v_t_4389_, lean_object* v_h_4390_, lean_object* v_local_4391_){
_start:
{
lean_object* v_res_4392_; 
v_res_4392_ = l_Lean_Fmt_Layouts_Types_SignatureKind_local_elim(v_motive_4388_, v_t_4389_, v_h_4390_, v_local_4391_);
lean_dec(v_t_4389_);
return v_res_4392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg(lean_object* v_t_4393_, lean_object* v_global_4394_){
_start:
{
lean_object* v___x_4395_; 
v___x_4395_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4393_, v_global_4394_);
return v___x_4395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg___boxed(lean_object* v_t_4396_, lean_object* v_global_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___redArg(v_t_4396_, v_global_4397_);
lean_dec(v_t_4396_);
return v_res_4398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim(lean_object* v_motive_4399_, lean_object* v_t_4400_, lean_object* v_h_4401_, lean_object* v_global_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = l_Lean_Fmt_Layouts_Types_SignatureKind_ctorElim___redArg(v_t_4400_, v_global_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim___boxed(lean_object* v_motive_4404_, lean_object* v_t_4405_, lean_object* v_h_4406_, lean_object* v_global_4407_){
_start:
{
lean_object* v_res_4408_; 
v_res_4408_ = l_Lean_Fmt_Layouts_Types_SignatureKind_global_elim(v_motive_4404_, v_t_4405_, v_h_4406_, v_global_4407_);
lean_dec(v_t_4405_);
return v_res_4408_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(lean_object* v_as_4409_, size_t v_i_4410_, size_t v_stop_4411_, lean_object* v_b_4412_){
_start:
{
lean_object* v___y_4414_; uint8_t v___x_4418_; 
v___x_4418_ = lean_usize_dec_eq(v_i_4410_, v_stop_4411_);
if (v___x_4418_ == 0)
{
lean_object* v___x_4419_; uint8_t v___x_4420_; 
v___x_4419_ = lean_array_uget_borrowed(v_as_4409_, v_i_4410_);
v___x_4420_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_4419_);
if (v___x_4420_ == 0)
{
lean_object* v___x_4421_; 
lean_inc(v___x_4419_);
v___x_4421_ = lean_array_push(v_b_4412_, v___x_4419_);
v___y_4414_ = v___x_4421_;
goto v___jp_4413_;
}
else
{
v___y_4414_ = v_b_4412_;
goto v___jp_4413_;
}
}
else
{
return v_b_4412_;
}
v___jp_4413_:
{
size_t v___x_4415_; size_t v___x_4416_; lean_object* v___x_4417_; 
v___x_4415_ = ((size_t)1ULL);
v___x_4416_ = lean_usize_add(v_i_4410_, v___x_4415_);
v___x_4417_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_array_spec__6(v_as_4409_, v___x_4416_, v_stop_4411_, v___y_4414_);
return v___x_4417_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0___boxed(lean_object* v_as_4422_, lean_object* v_i_4423_, lean_object* v_stop_4424_, lean_object* v_b_4425_){
_start:
{
size_t v_i_boxed_4426_; size_t v_stop_boxed_4427_; lean_object* v_res_4428_; 
v_i_boxed_4426_ = lean_unbox_usize(v_i_4423_);
lean_dec(v_i_4423_);
v_stop_boxed_4427_ = lean_unbox_usize(v_stop_4424_);
lean_dec(v_stop_4424_);
v_res_4428_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(v_as_4422_, v_i_boxed_4426_, v_stop_boxed_4427_, v_b_4425_);
lean_dec_ref(v_as_4422_);
return v_res_4428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(size_t v_sz_4429_, size_t v_i_4430_, lean_object* v_bs_4431_){
_start:
{
uint8_t v___x_4432_; 
v___x_4432_ = lean_usize_dec_lt(v_i_4430_, v_sz_4429_);
if (v___x_4432_ == 0)
{
return v_bs_4431_;
}
else
{
lean_object* v_v_4433_; lean_object* v___x_4434_; lean_object* v_bs_x27_4435_; lean_object* v___x_4436_; size_t v___x_4437_; size_t v___x_4438_; lean_object* v___x_4439_; 
v_v_4433_ = lean_array_uget(v_bs_4431_, v_i_4430_);
v___x_4434_ = lean_unsigned_to_nat(0u);
v_bs_x27_4435_ = lean_array_uset(v_bs_4431_, v_i_4430_, v___x_4434_);
v___x_4436_ = l_Lean_Fmt_TaggedDoc_fillUsingSpaceWithSoftBoundaries(v_v_4433_);
v___x_4437_ = ((size_t)1ULL);
v___x_4438_ = lean_usize_add(v_i_4430_, v___x_4437_);
v___x_4439_ = lean_array_uset(v_bs_x27_4435_, v_i_4430_, v___x_4436_);
v_i_4430_ = v___x_4438_;
v_bs_4431_ = v___x_4439_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3___boxed(lean_object* v_sz_4441_, lean_object* v_i_4442_, lean_object* v_bs_4443_){
_start:
{
size_t v_sz_boxed_4444_; size_t v_i_boxed_4445_; lean_object* v_res_4446_; 
v_sz_boxed_4444_ = lean_unbox_usize(v_sz_4441_);
lean_dec(v_sz_4441_);
v_i_boxed_4445_ = lean_unbox_usize(v_i_4442_);
lean_dec(v_i_4442_);
v_res_4446_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(v_sz_boxed_4444_, v_i_boxed_4445_, v_bs_4443_);
return v_res_4446_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(lean_object* v_as_4447_, size_t v_i_4448_, size_t v_stop_4449_, lean_object* v_b_4450_){
_start:
{
lean_object* v___y_4452_; uint8_t v___x_4456_; 
v___x_4456_ = lean_usize_dec_eq(v_i_4448_, v_stop_4449_);
if (v___x_4456_ == 0)
{
lean_object* v___x_4457_; lean_object* v___y_4459_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; uint8_t v___x_4466_; 
v___x_4457_ = lean_unsigned_to_nat(0u);
v___x_4463_ = lean_array_uget_borrowed(v_as_4447_, v_i_4448_);
v___x_4464_ = lean_array_get_size(v___x_4463_);
v___x_4465_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_4466_ = lean_nat_dec_lt(v___x_4457_, v___x_4464_);
if (v___x_4466_ == 0)
{
v___y_4459_ = v___x_4465_;
goto v___jp_4458_;
}
else
{
size_t v___x_4467_; size_t v___x_4468_; lean_object* v___x_4469_; 
v___x_4467_ = ((size_t)0ULL);
v___x_4468_ = lean_usize_of_nat(v___x_4464_);
v___x_4469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(v___x_4463_, v___x_4467_, v___x_4468_, v___x_4465_);
v___y_4459_ = v___x_4469_;
goto v___jp_4458_;
}
v___jp_4458_:
{
lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4460_ = lean_array_get_size(v___y_4459_);
v___x_4461_ = lean_nat_dec_eq(v___x_4460_, v___x_4457_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; 
v___x_4462_ = lean_array_push(v_b_4450_, v___y_4459_);
v___y_4452_ = v___x_4462_;
goto v___jp_4451_;
}
else
{
lean_dec_ref(v___y_4459_);
v___y_4452_ = v_b_4450_;
goto v___jp_4451_;
}
}
}
else
{
return v_b_4450_;
}
v___jp_4451_:
{
size_t v___x_4453_; size_t v___x_4454_; 
v___x_4453_ = ((size_t)1ULL);
v___x_4454_ = lean_usize_add(v_i_4448_, v___x_4453_);
v_i_4448_ = v___x_4454_;
v_b_4450_ = v___y_4452_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1___boxed(lean_object* v_as_4470_, lean_object* v_i_4471_, lean_object* v_stop_4472_, lean_object* v_b_4473_){
_start:
{
size_t v_i_boxed_4474_; size_t v_stop_boxed_4475_; lean_object* v_res_4476_; 
v_i_boxed_4474_ = lean_unbox_usize(v_i_4471_);
lean_dec(v_i_4471_);
v_stop_boxed_4475_ = lean_unbox_usize(v_stop_4472_);
lean_dec(v_stop_4472_);
v_res_4476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(v_as_4470_, v_i_boxed_4474_, v_stop_boxed_4475_, v_b_4473_);
lean_dec_ref(v_as_4470_);
return v_res_4476_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(lean_object* v_as_4479_, lean_object* v_start_4480_, lean_object* v_stop_4481_){
_start:
{
lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4482_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___closed__0));
v___x_4483_ = lean_nat_dec_lt(v_start_4480_, v_stop_4481_);
if (v___x_4483_ == 0)
{
return v___x_4482_;
}
else
{
lean_object* v___x_4484_; uint8_t v___x_4485_; 
v___x_4484_ = lean_array_get_size(v_as_4479_);
v___x_4485_ = lean_nat_dec_le(v_stop_4481_, v___x_4484_);
if (v___x_4485_ == 0)
{
uint8_t v___x_4486_; 
v___x_4486_ = lean_nat_dec_lt(v_start_4480_, v___x_4484_);
if (v___x_4486_ == 0)
{
return v___x_4482_;
}
else
{
size_t v___x_4487_; size_t v___x_4488_; lean_object* v___x_4489_; 
v___x_4487_ = lean_usize_of_nat(v_start_4480_);
v___x_4488_ = lean_usize_of_nat(v___x_4484_);
v___x_4489_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(v_as_4479_, v___x_4487_, v___x_4488_, v___x_4482_);
return v___x_4489_;
}
}
else
{
size_t v___x_4490_; size_t v___x_4491_; lean_object* v___x_4492_; 
v___x_4490_ = lean_usize_of_nat(v_start_4480_);
v___x_4491_ = lean_usize_of_nat(v_stop_4481_);
v___x_4492_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1_spec__1(v_as_4479_, v___x_4490_, v___x_4491_, v___x_4482_);
return v___x_4492_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1___boxed(lean_object* v_as_4493_, lean_object* v_start_4494_, lean_object* v_stop_4495_){
_start:
{
lean_object* v_res_4496_; 
v_res_4496_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(v_as_4493_, v_start_4494_, v_stop_4495_);
lean_dec(v_stop_4495_);
lean_dec(v_start_4494_);
lean_dec_ref(v_as_4493_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(lean_object* v_as_4497_, size_t v_i_4498_, size_t v_stop_4499_, lean_object* v_b_4500_){
_start:
{
lean_object* v___y_4502_; uint8_t v___x_4506_; 
v___x_4506_ = lean_usize_dec_eq(v_i_4498_, v_stop_4499_);
if (v___x_4506_ == 0)
{
lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v_group_4510_; lean_object* v___x_4511_; uint8_t v___x_4512_; 
v___x_4507_ = lean_unsigned_to_nat(0u);
v___x_4508_ = lean_array_uget_borrowed(v_as_4497_, v_i_4498_);
v___x_4509_ = lean_array_get_size(v___x_4508_);
v_group_4510_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__1(v___x_4508_, v___x_4507_, v___x_4509_);
v___x_4511_ = lean_array_get_size(v_group_4510_);
v___x_4512_ = lean_nat_dec_eq(v___x_4511_, v___x_4507_);
if (v___x_4512_ == 0)
{
lean_object* v___x_4513_; 
v___x_4513_ = lean_array_push(v_b_4500_, v_group_4510_);
v___y_4502_ = v___x_4513_;
goto v___jp_4501_;
}
else
{
lean_dec_ref(v_group_4510_);
v___y_4502_ = v_b_4500_;
goto v___jp_4501_;
}
}
else
{
return v_b_4500_;
}
v___jp_4501_:
{
size_t v___x_4503_; size_t v___x_4504_; 
v___x_4503_ = ((size_t)1ULL);
v___x_4504_ = lean_usize_add(v_i_4498_, v___x_4503_);
v_i_4498_ = v___x_4504_;
v_b_4500_ = v___y_4502_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3___boxed(lean_object* v_as_4514_, lean_object* v_i_4515_, lean_object* v_stop_4516_, lean_object* v_b_4517_){
_start:
{
size_t v_i_boxed_4518_; size_t v_stop_boxed_4519_; lean_object* v_res_4520_; 
v_i_boxed_4518_ = lean_unbox_usize(v_i_4515_);
lean_dec(v_i_4515_);
v_stop_boxed_4519_ = lean_unbox_usize(v_stop_4516_);
lean_dec(v_stop_4516_);
v_res_4520_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(v_as_4514_, v_i_boxed_4518_, v_stop_boxed_4519_, v_b_4517_);
lean_dec_ref(v_as_4514_);
return v_res_4520_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(lean_object* v_as_4523_, lean_object* v_start_4524_, lean_object* v_stop_4525_){
_start:
{
lean_object* v___x_4526_; uint8_t v___x_4527_; 
v___x_4526_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___closed__0));
v___x_4527_ = lean_nat_dec_lt(v_start_4524_, v_stop_4525_);
if (v___x_4527_ == 0)
{
return v___x_4526_;
}
else
{
lean_object* v___x_4528_; uint8_t v___x_4529_; 
v___x_4528_ = lean_array_get_size(v_as_4523_);
v___x_4529_ = lean_nat_dec_le(v_stop_4525_, v___x_4528_);
if (v___x_4529_ == 0)
{
uint8_t v___x_4530_; 
v___x_4530_ = lean_nat_dec_lt(v_start_4524_, v___x_4528_);
if (v___x_4530_ == 0)
{
return v___x_4526_;
}
else
{
size_t v___x_4531_; size_t v___x_4532_; lean_object* v___x_4533_; 
v___x_4531_ = lean_usize_of_nat(v_start_4524_);
v___x_4532_ = lean_usize_of_nat(v___x_4528_);
v___x_4533_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(v_as_4523_, v___x_4531_, v___x_4532_, v___x_4526_);
return v___x_4533_;
}
}
else
{
size_t v___x_4534_; size_t v___x_4535_; lean_object* v___x_4536_; 
v___x_4534_ = lean_usize_of_nat(v_start_4524_);
v___x_4535_ = lean_usize_of_nat(v_stop_4525_);
v___x_4536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2_spec__3(v_as_4523_, v___x_4534_, v___x_4535_, v___x_4526_);
return v___x_4536_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2___boxed(lean_object* v_as_4537_, lean_object* v_start_4538_, lean_object* v_stop_4539_){
_start:
{
lean_object* v_res_4540_; 
v_res_4540_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(v_as_4537_, v_start_4538_, v_stop_4539_);
lean_dec(v_stop_4539_);
lean_dec(v_start_4538_);
lean_dec_ref(v_as_4537_);
return v_res_4540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(lean_object* v_lvals_4541_, lean_object* v_binderGroups_4542_, lean_object* v_typeAscriptionTk_4543_, lean_object* v_type_4544_, lean_object* v_kind_4545_, lean_object* v_lvalsLayout_4546_){
_start:
{
uint8_t v___y_4548_; lean_object* v___y_4549_; lean_object* v___y_4550_; lean_object* v___y_4551_; uint8_t v___y_4565_; lean_object* v___y_4566_; lean_object* v___y_4567_; lean_object* v___x_4573_; lean_object* v___y_4575_; lean_object* v___y_4576_; lean_object* v___y_4586_; lean_object* v___x_4596_; lean_object* v___x_4597_; uint8_t v___x_4598_; 
v___x_4573_ = lean_unsigned_to_nat(0u);
v___x_4596_ = lean_array_get_size(v_lvals_4541_);
v___x_4597_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v___x_4598_ = lean_nat_dec_lt(v___x_4573_, v___x_4596_);
if (v___x_4598_ == 0)
{
v___y_4586_ = v___x_4597_;
goto v___jp_4585_;
}
else
{
size_t v___x_4599_; size_t v___x_4600_; lean_object* v___x_4601_; 
v___x_4599_ = ((size_t)0ULL);
v___x_4600_ = lean_usize_of_nat(v___x_4596_);
v___x_4601_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__0(v_lvals_4541_, v___x_4599_, v___x_4600_, v___x_4597_);
v___y_4586_ = v___x_4601_;
goto v___jp_4585_;
}
v___jp_4547_:
{
size_t v_sz_4552_; size_t v___x_4553_; lean_object* v___x_4554_; lean_object* v_binderGroups_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; 
v_sz_4552_ = lean_array_size(v___y_4550_);
v___x_4553_ = ((size_t)0ULL);
v___x_4554_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__3(v_sz_4552_, v___x_4553_, v___y_4550_);
v_binderGroups_4555_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4554_, v___y_4548_);
lean_dec_ref(v___x_4554_);
v___x_4556_ = lean_apply_1(v_lvalsLayout_4546_, v___y_4549_);
v___x_4557_ = lean_unsigned_to_nat(2u);
v___x_4558_ = lean_mk_empty_array_with_capacity(v___x_4557_);
v___x_4559_ = lean_array_push(v___x_4558_, v___x_4556_);
v___x_4560_ = lean_array_push(v___x_4559_, v_binderGroups_4555_);
v___x_4561_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4560_, v___y_4548_);
lean_dec_ref(v___x_4560_);
v___x_4562_ = l_Lean_Fmt_Layouts_typeAscription(v___x_4561_, v_typeAscriptionTk_4543_, v_type_4544_, v___y_4551_);
lean_dec_ref(v___y_4551_);
v___x_4563_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4562_);
return v___x_4563_;
}
v___jp_4564_:
{
if (lean_obj_tag(v_kind_4545_) == 0)
{
uint8_t v_respectPseudoAlignment_4568_; uint8_t v___x_4569_; lean_object* v___x_4570_; 
v_respectPseudoAlignment_4568_ = lean_ctor_get_uint8(v_kind_4545_, 0);
v___x_4569_ = 0;
v___x_4570_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4570_, 0, v___x_4569_);
lean_ctor_set_uint8(v___x_4570_, 1, v___x_4569_);
lean_ctor_set_uint8(v___x_4570_, 2, v___y_4565_);
lean_ctor_set_uint8(v___x_4570_, 3, v_respectPseudoAlignment_4568_);
v___y_4548_ = v___y_4565_;
v___y_4549_ = v___y_4567_;
v___y_4550_ = v___y_4566_;
v___y_4551_ = v___x_4570_;
goto v___jp_4547_;
}
else
{
uint8_t v___x_4571_; lean_object* v___x_4572_; 
v___x_4571_ = 0;
v___x_4572_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_4572_, 0, v___x_4571_);
lean_ctor_set_uint8(v___x_4572_, 1, v___x_4571_);
lean_ctor_set_uint8(v___x_4572_, 2, v___y_4565_);
lean_ctor_set_uint8(v___x_4572_, 3, v___x_4571_);
lean_ctor_set_uint8(v___x_4572_, 4, v___x_4571_);
v___y_4548_ = v___y_4565_;
v___y_4549_ = v___y_4567_;
v___y_4550_ = v___y_4566_;
v___y_4551_ = v___x_4572_;
goto v___jp_4547_;
}
}
v___jp_4574_:
{
uint8_t v___x_4577_; lean_object* v___x_4578_; uint8_t v___x_4579_; 
v___x_4577_ = 1;
v___x_4578_ = lean_array_get_size(v___y_4575_);
v___x_4579_ = lean_nat_dec_lt(v___x_4573_, v___x_4578_);
if (v___x_4579_ == 0)
{
v___y_4565_ = v___x_4577_;
v___y_4566_ = v___y_4576_;
v___y_4567_ = v___y_4575_;
goto v___jp_4564_;
}
else
{
lean_object* v_v_4580_; lean_object* v___x_4581_; lean_object* v_xs_x27_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; 
v_v_4580_ = lean_array_fget(v___y_4575_, v___x_4573_);
v___x_4581_ = lean_box(0);
v_xs_x27_4582_ = lean_array_fset(v___y_4575_, v___x_4573_, v___x_4581_);
v___x_4583_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4580_);
v___x_4584_ = lean_array_fset(v_xs_x27_4582_, v___x_4573_, v___x_4583_);
v___y_4565_ = v___x_4577_;
v___y_4566_ = v___y_4576_;
v___y_4567_ = v___x_4584_;
goto v___jp_4564_;
}
}
v___jp_4585_:
{
lean_object* v___x_4587_; lean_object* v_binderGroups_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; uint8_t v___x_4591_; 
v___x_4587_ = lean_array_get_size(v_binderGroups_4542_);
v_binderGroups_4588_ = l_Array_filterMapM___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature_spec__2(v_binderGroups_4542_, v___x_4573_, v___x_4587_);
v___x_4589_ = lean_array_get_size(v___y_4586_);
v___x_4590_ = lean_unsigned_to_nat(1u);
v___x_4591_ = lean_nat_dec_le(v___x_4589_, v___x_4590_);
if (v___x_4591_ == 0)
{
v___y_4575_ = v___y_4586_;
v___y_4576_ = v_binderGroups_4588_;
goto v___jp_4574_;
}
else
{
uint8_t v___x_4592_; 
v___x_4592_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_type_4544_);
if (v___x_4592_ == 0)
{
v___y_4575_ = v___y_4586_;
v___y_4576_ = v_binderGroups_4588_;
goto v___jp_4574_;
}
else
{
uint8_t v___x_4593_; 
v___x_4593_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_typeAscriptionTk_4543_);
if (v___x_4593_ == 0)
{
v___y_4575_ = v___y_4586_;
v___y_4576_ = v_binderGroups_4588_;
goto v___jp_4574_;
}
else
{
lean_object* v___x_4594_; uint8_t v___x_4595_; 
v___x_4594_ = lean_array_get_size(v_binderGroups_4588_);
v___x_4595_ = lean_nat_dec_eq(v___x_4594_, v___x_4573_);
if (v___x_4595_ == 0)
{
v___y_4575_ = v___y_4586_;
v___y_4576_ = v_binderGroups_4588_;
goto v___jp_4574_;
}
else
{
v___y_4565_ = v___x_4593_;
v___y_4566_ = v_binderGroups_4588_;
v___y_4567_ = v___y_4586_;
goto v___jp_4564_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature___boxed(lean_object* v_lvals_4602_, lean_object* v_binderGroups_4603_, lean_object* v_typeAscriptionTk_4604_, lean_object* v_type_4605_, lean_object* v_kind_4606_, lean_object* v_lvalsLayout_4607_){
_start:
{
lean_object* v_res_4608_; 
v_res_4608_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lvals_4602_, v_binderGroups_4603_, v_typeAscriptionTk_4604_, v_type_4605_, v_kind_4606_, v_lvalsLayout_4607_);
lean_dec(v_kind_4606_);
lean_dec_ref(v_binderGroups_4603_);
lean_dec_ref(v_lvals_4602_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___lam__0(uint8_t v___x_4609_, lean_object* v_terms_4610_){
_start:
{
lean_object* v___x_4611_; 
v___x_4611_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_terms_4610_, v___x_4609_);
return v___x_4611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___lam__0___boxed(lean_object* v___x_4612_, lean_object* v_terms_4613_){
_start:
{
uint8_t v___x_9__boxed_4614_; lean_object* v_res_4615_; 
v___x_9__boxed_4614_ = lean_unbox(v___x_4612_);
v_res_4615_ = l_Lean_Fmt_Layouts_localSignature___lam__0(v___x_9__boxed_4614_, v_terms_4613_);
lean_dec_ref(v_terms_4613_);
return v_res_4615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature(lean_object* v_lvals_4621_, lean_object* v_binderGroups_4622_, lean_object* v_typeAscriptionTk_4623_, lean_object* v_type_4624_){
_start:
{
lean_object* v___f_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; 
v___f_4625_ = ((lean_object*)(l_Lean_Fmt_Layouts_localSignature___closed__0));
v___x_4626_ = ((lean_object*)(l_Lean_Fmt_Layouts_localSignature___closed__1));
v___x_4627_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lvals_4621_, v_binderGroups_4622_, v_typeAscriptionTk_4623_, v_type_4624_, v___x_4626_, v___f_4625_);
return v___x_4627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_localSignature___boxed(lean_object* v_lvals_4628_, lean_object* v_binderGroups_4629_, lean_object* v_typeAscriptionTk_4630_, lean_object* v_type_4631_){
_start:
{
lean_object* v_res_4632_; 
v_res_4632_ = l_Lean_Fmt_Layouts_localSignature(v_lvals_4628_, v_binderGroups_4629_, v_typeAscriptionTk_4630_, v_type_4631_);
lean_dec_ref(v_binderGroups_4629_);
lean_dec_ref(v_lvals_4628_);
return v_res_4632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___lam__0(lean_object* v_terms_4633_){
_start:
{
uint8_t v___x_4634_; lean_object* v___x_4635_; 
v___x_4634_ = 1;
v___x_4635_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v_terms_4633_, v___x_4634_);
return v___x_4635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___lam__0___boxed(lean_object* v_terms_4636_){
_start:
{
lean_object* v_res_4637_; 
v_res_4637_ = l_Lean_Fmt_Layouts_globalSignature___lam__0(v_terms_4636_);
lean_dec_ref(v_terms_4636_);
return v_res_4637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature(lean_object* v_lvals_4639_, lean_object* v_binderGroups_4640_, lean_object* v_typeAscriptionTk_4641_, lean_object* v_type_4642_){
_start:
{
lean_object* v___f_4643_; lean_object* v___x_4644_; lean_object* v___x_4645_; 
v___f_4643_ = ((lean_object*)(l_Lean_Fmt_Layouts_globalSignature___closed__0));
v___x_4644_ = lean_box(1);
v___x_4645_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lvals_4639_, v_binderGroups_4640_, v_typeAscriptionTk_4641_, v_type_4642_, v___x_4644_, v___f_4643_);
return v___x_4645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_globalSignature___boxed(lean_object* v_lvals_4646_, lean_object* v_binderGroups_4647_, lean_object* v_typeAscriptionTk_4648_, lean_object* v_type_4649_){
_start:
{
lean_object* v_res_4650_; 
v_res_4650_ = l_Lean_Fmt_Layouts_globalSignature(v_lvals_4646_, v_binderGroups_4647_, v_typeAscriptionTk_4648_, v_type_4649_);
lean_dec_ref(v_binderGroups_4647_);
lean_dec_ref(v_lvals_4646_);
return v_res_4650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object* v_signature_4651_, lean_object* v_separationTk_4652_, lean_object* v_body_4653_, uint8_t v_sticky_4654_){
_start:
{
lean_object* v___y_4656_; lean_object* v___y_4657_; uint8_t v___y_4658_; lean_object* v___y_4659_; uint8_t v___y_4660_; uint8_t v___y_4664_; lean_object* v___y_4665_; uint8_t v___x_4704_; 
v___x_4704_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_separationTk_4652_);
if (v___x_4704_ == 0)
{
goto v___jp_4688_;
}
else
{
uint8_t v___x_4705_; 
v___x_4705_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_body_4653_);
if (v___x_4705_ == 0)
{
goto v___jp_4688_;
}
else
{
lean_inc_ref(v_signature_4651_);
v___y_4664_ = v___x_4704_;
v___y_4665_ = v_signature_4651_;
goto v___jp_4663_;
}
}
v___jp_4655_:
{
lean_object* v___x_4661_; lean_object* v___x_4662_; 
lean_inc_ref(v___y_4657_);
v___x_4661_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___y_4659_, v___y_4657_, v_body_4653_, v___y_4660_);
v___x_4662_ = l_Lean_Fmt_TaggedDoc_sticky(v___y_4656_, v___x_4661_, v___y_4658_);
return v___x_4662_;
}
v___jp_4663_:
{
lean_object* v_doc_4666_; 
v_doc_4666_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___y_4665_);
if (v_sticky_4654_ == 0)
{
lean_dec_ref(v_body_4653_);
lean_dec_ref(v_separationTk_4652_);
lean_dec_ref(v_signature_4651_);
return v_doc_4666_;
}
else
{
lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v_lhs_4678_; lean_object* v___x_4679_; 
v___x_4667_ = l_Lean_Fmt_TaggedDoc_flattened(v_signature_4651_);
v___x_4668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4668_, 0, v___x_4667_);
v___x_4669_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1);
v___x_4670_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4668_, v___x_4669_);
v___x_4671_ = lean_box(0);
v___x_4672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4672_, 0, v_separationTk_4652_);
v___x_4673_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4673_, 0, v___x_4671_);
lean_ctor_set(v___x_4673_, 1, v___x_4672_);
lean_ctor_set(v___x_4673_, 2, v___x_4671_);
v___x_4674_ = lean_unsigned_to_nat(2u);
v___x_4675_ = lean_mk_empty_array_with_capacity(v___x_4674_);
v___x_4676_ = lean_array_push(v___x_4675_, v___x_4670_);
v___x_4677_ = lean_array_push(v___x_4676_, v___x_4673_);
v_lhs_4678_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4677_);
lean_dec_ref(v___x_4677_);
lean_inc_ref(v_body_4653_);
v___x_4679_ = l_Lean_Fmt_TaggedDoc_getSticky_x3f(v_body_4653_);
if (lean_obj_tag(v___x_4679_) == 0)
{
lean_object* v___x_4680_; lean_object* v___x_4681_; uint8_t v___x_4682_; lean_object* v___x_4683_; 
v___x_4680_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_4681_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_4678_, v___x_4680_, v_body_4653_, v___y_4664_);
v___x_4682_ = 0;
v___x_4683_ = l_Lean_Fmt_TaggedDoc_sticky(v_doc_4666_, v___x_4681_, v___x_4682_);
return v___x_4683_;
}
else
{
lean_object* v_val_4684_; uint8_t v_kind_4685_; lean_object* v___x_4686_; 
v_val_4684_ = lean_ctor_get(v___x_4679_, 0);
lean_inc(v_val_4684_);
lean_dec_ref_known(v___x_4679_, 1);
v_kind_4685_ = lean_ctor_get_uint8(v_val_4684_, sizeof(void*)*1);
lean_dec(v_val_4684_);
v___x_4686_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
if (v_kind_4685_ == 1)
{
uint8_t v___x_4687_; 
v___x_4687_ = 0;
v___y_4656_ = v_doc_4666_;
v___y_4657_ = v___x_4686_;
v___y_4658_ = v_kind_4685_;
v___y_4659_ = v_lhs_4678_;
v___y_4660_ = v___x_4687_;
goto v___jp_4655_;
}
else
{
v___y_4656_ = v_doc_4666_;
v___y_4657_ = v___x_4686_;
v___y_4658_ = v_kind_4685_;
v___y_4659_ = v_lhs_4678_;
v___y_4660_ = v_sticky_4654_;
goto v___jp_4655_;
}
}
}
}
v___jp_4688_:
{
uint8_t v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v_lhs_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; 
v___x_4689_ = 1;
lean_inc_ref(v_signature_4651_);
v___x_4690_ = l_Lean_Fmt_TaggedDoc_hardNested(v_signature_4651_);
v___x_4691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4691_, 0, v___x_4690_);
v___x_4692_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1, &l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__1);
v___x_4693_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4691_, v___x_4692_);
v___x_4694_ = lean_box(0);
lean_inc_ref(v_separationTk_4652_);
v___x_4695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4695_, 0, v_separationTk_4652_);
v___x_4696_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4696_, 0, v___x_4694_);
lean_ctor_set(v___x_4696_, 1, v___x_4695_);
lean_ctor_set(v___x_4696_, 2, v___x_4694_);
v___x_4697_ = lean_unsigned_to_nat(2u);
v___x_4698_ = lean_mk_empty_array_with_capacity(v___x_4697_);
v___x_4699_ = lean_array_push(v___x_4698_, v___x_4693_);
v___x_4700_ = lean_array_push(v___x_4699_, v___x_4696_);
v_lhs_4701_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4700_);
lean_dec_ref(v___x_4700_);
v___x_4702_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
lean_inc_ref(v_body_4653_);
v___x_4703_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhs_4701_, v___x_4702_, v_body_4653_, v___x_4689_);
v___y_4664_ = v___x_4689_;
v___y_4665_ = v___x_4703_;
goto v___jp_4663_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration___boxed(lean_object* v_signature_4706_, lean_object* v_separationTk_4707_, lean_object* v_body_4708_, lean_object* v_sticky_4709_){
_start:
{
uint8_t v_sticky_boxed_4710_; lean_object* v_res_4711_; 
v_sticky_boxed_4710_ = lean_unbox(v_sticky_4709_);
v_res_4711_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_signature_4706_, v_separationTk_4707_, v_body_4708_, v_sticky_boxed_4710_);
return v_res_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_matchDeclaration(lean_object* v_signature_4712_, lean_object* v_matchAlts_4713_){
_start:
{
uint8_t v___x_4714_; 
v___x_4714_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_matchAlts_4713_);
if (v___x_4714_ == 0)
{
lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; 
v___x_4715_ = l_Lean_Fmt_TaggedDoc_hardNested(v_signature_4712_);
v___x_4716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4716_, 0, v___x_4715_);
v___x_4717_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSepArray___closed__0);
v___x_4718_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4716_, v___x_4717_);
v___x_4719_ = lean_box(0);
v___x_4720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4720_, 0, v_matchAlts_4713_);
v___x_4721_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4721_, 0, v___x_4719_);
lean_ctor_set(v___x_4721_, 1, v___x_4720_);
lean_ctor_set(v___x_4721_, 2, v___x_4719_);
v___x_4722_ = lean_unsigned_to_nat(2u);
v___x_4723_ = lean_mk_empty_array_with_capacity(v___x_4722_);
v___x_4724_ = lean_array_push(v___x_4723_, v___x_4718_);
v___x_4725_ = lean_array_push(v___x_4724_, v___x_4721_);
v___x_4726_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4725_);
lean_dec_ref(v___x_4725_);
return v___x_4726_;
}
else
{
lean_dec_ref(v_matchAlts_4713_);
return v_signature_4712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object* v_signature_4730_, lean_object* v_whereTk_4731_, lean_object* v_body_4732_){
_start:
{
lean_object* v___x_4733_; lean_object* v___x_4734_; 
v___x_4733_ = ((lean_object*)(l_Lean_Fmt_Layouts_whereDeclaration___closed__0));
v___x_4734_ = l_Lean_Fmt_Layouts_keywordSeparated(v_signature_4730_, v_whereTk_4731_, v_body_4732_, v___x_4733_);
return v___x_4734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_binder(lean_object* v_lbs_4736_, lean_object* v_lhses_4737_, lean_object* v_subBinderGroups_4738_, lean_object* v_typeAscriptionTk_x3f_4739_, lean_object* v_type_x3f_4740_, lean_object* v_colonEqTk_x3f_4741_, lean_object* v_default_x3f_4742_, lean_object* v_rbs_4743_, lean_object* v_kind_4744_){
_start:
{
lean_object* v_lbs_4745_; lean_object* v___x_4746_; lean_object* v_binderSignature_4747_; uint8_t v___x_4748_; lean_object* v_simpleBinder_4749_; lean_object* v_rbs_4750_; lean_object* v___x_4751_; 
v_lbs_4745_ = l_Lean_Fmt_Layouts_atomic(v_lbs_4736_);
v___x_4746_ = ((lean_object*)(l_Lean_Fmt_Layouts_binder___closed__0));
v_binderSignature_4747_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_signature(v_lhses_4737_, v_subBinderGroups_4738_, v_typeAscriptionTk_x3f_4739_, v_type_x3f_4740_, v_kind_4744_, v___x_4746_);
v___x_4748_ = 0;
v_simpleBinder_4749_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_binderSignature_4747_, v_colonEqTk_x3f_4741_, v_default_x3f_4742_, v___x_4748_);
v_rbs_4750_ = l_Lean_Fmt_Layouts_atomic(v_rbs_4743_);
v___x_4751_ = l_Lean_Fmt_Layouts_parens(v_lbs_4745_, v_simpleBinder_4749_, v_rbs_4750_);
return v___x_4751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_binder___boxed(lean_object* v_lbs_4752_, lean_object* v_lhses_4753_, lean_object* v_subBinderGroups_4754_, lean_object* v_typeAscriptionTk_x3f_4755_, lean_object* v_type_x3f_4756_, lean_object* v_colonEqTk_x3f_4757_, lean_object* v_default_x3f_4758_, lean_object* v_rbs_4759_, lean_object* v_kind_4760_){
_start:
{
lean_object* v_res_4761_; 
v_res_4761_ = l_Lean_Fmt_Layouts_binder(v_lbs_4752_, v_lhses_4753_, v_subBinderGroups_4754_, v_typeAscriptionTk_x3f_4755_, v_type_x3f_4756_, v_colonEqTk_x3f_4757_, v_default_x3f_4758_, v_rbs_4759_, v_kind_4760_);
lean_dec(v_kind_4760_);
lean_dec_ref(v_rbs_4759_);
lean_dec_ref(v_subBinderGroups_4754_);
lean_dec_ref(v_lhses_4753_);
lean_dec_ref(v_lbs_4752_);
return v_res_4761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_letDecl(lean_object* v_keywordTk_4765_, lean_object* v_config_4766_, lean_object* v_decl_4767_, uint8_t v_format_4768_){
_start:
{
lean_object* v___f_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v_signature_4775_; lean_object* v___y_4777_; 
v___f_4769_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_applicationWithSomeFilled_dense___closed__0));
v___x_4770_ = lean_unsigned_to_nat(2u);
v___x_4771_ = lean_mk_empty_array_with_capacity(v___x_4770_);
lean_inc_ref(v___x_4771_);
v___x_4772_ = lean_array_push(v___x_4771_, v_keywordTk_4765_);
v___x_4773_ = lean_array_push(v___x_4772_, v_config_4766_);
v___x_4774_ = ((lean_object*)(l_Lean_Fmt_Layouts_letDecl___closed__0));
v_signature_4775_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4773_, v___x_4774_);
if (v_format_4768_ == 0)
{
lean_object* v___x_4789_; 
v___x_4789_ = l_Lean_Fmt_TaggedDoc_space;
v___y_4777_ = v___x_4789_;
goto v___jp_4776_;
}
else
{
lean_object* v___x_4790_; 
v___x_4790_ = l_Lean_Fmt_TaggedDoc_nl;
v___y_4777_ = v___x_4790_;
goto v___jp_4776_;
}
v___jp_4776_:
{
lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; 
v___x_4778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4778_, 0, v_signature_4775_);
lean_inc_ref(v___y_4777_);
v___x_4779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4779_, 0, v___y_4777_);
lean_ctor_set(v___x_4779_, 1, v___f_4769_);
v___x_4780_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4778_, v___x_4779_);
v___x_4781_ = lean_box(0);
v___x_4782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4782_, 0, v_decl_4767_);
v___x_4783_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4783_, 0, v___x_4781_);
lean_ctor_set(v___x_4783_, 1, v___x_4782_);
lean_ctor_set(v___x_4783_, 2, v___x_4781_);
v___x_4784_ = lean_array_push(v___x_4771_, v___x_4780_);
v___x_4785_ = lean_array_push(v___x_4784_, v___x_4783_);
v___x_4786_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4785_);
lean_dec_ref(v___x_4785_);
v___x_4787_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_4786_);
v___x_4788_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4787_);
return v___x_4788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_letDecl___boxed(lean_object* v_keywordTk_4791_, lean_object* v_config_4792_, lean_object* v_decl_4793_, lean_object* v_format_4794_){
_start:
{
uint8_t v_format_boxed_4795_; lean_object* v_res_4796_; 
v_format_boxed_4795_ = lean_unbox(v_format_4794_);
v_res_4796_ = l_Lean_Fmt_Layouts_letDecl(v_keywordTk_4791_, v_config_4792_, v_decl_4793_, v_format_boxed_4795_);
return v_res_4796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(size_t v_sz_4797_, size_t v_i_4798_, lean_object* v_bs_4799_){
_start:
{
uint8_t v___x_4800_; 
v___x_4800_ = lean_usize_dec_lt(v_i_4798_, v_sz_4797_);
if (v___x_4800_ == 0)
{
return v_bs_4799_;
}
else
{
lean_object* v_v_4801_; lean_object* v_quantifier_4802_; lean_object* v_binderGroups_4803_; lean_object* v_typeAscriptionTk_x3f_4804_; lean_object* v_type_x3f_4805_; lean_object* v_separationTk_4806_; lean_object* v___x_4807_; lean_object* v_bs_x27_4808_; lean_object* v___x_4809_; lean_object* v_signature_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; uint8_t v___x_4816_; lean_object* v___x_4817_; size_t v___x_4818_; size_t v___x_4819_; lean_object* v___x_4820_; 
v_v_4801_ = lean_array_uget_borrowed(v_bs_4799_, v_i_4798_);
v_quantifier_4802_ = lean_ctor_get(v_v_4801_, 0);
lean_inc_ref(v_quantifier_4802_);
v_binderGroups_4803_ = lean_ctor_get(v_v_4801_, 1);
lean_inc_ref(v_binderGroups_4803_);
v_typeAscriptionTk_x3f_4804_ = lean_ctor_get(v_v_4801_, 2);
lean_inc_ref(v_typeAscriptionTk_x3f_4804_);
v_type_x3f_4805_ = lean_ctor_get(v_v_4801_, 3);
lean_inc_ref(v_type_x3f_4805_);
v_separationTk_4806_ = lean_ctor_get(v_v_4801_, 4);
lean_inc_ref(v_separationTk_4806_);
v___x_4807_ = lean_unsigned_to_nat(0u);
v_bs_x27_4808_ = lean_array_uset(v_bs_4799_, v_i_4798_, v___x_4807_);
v___x_4809_ = ((lean_object*)(l_Lean_Fmt_Layouts_array___closed__0));
v_signature_4810_ = l_Lean_Fmt_Layouts_localSignature(v___x_4809_, v_binderGroups_4803_, v_typeAscriptionTk_x3f_4804_, v_type_x3f_4805_);
lean_dec_ref(v_binderGroups_4803_);
v___x_4811_ = lean_unsigned_to_nat(2u);
v___x_4812_ = lean_mk_empty_array_with_capacity(v___x_4811_);
v___x_4813_ = lean_array_push(v___x_4812_, v_signature_4810_);
v___x_4814_ = lean_array_push(v___x_4813_, v_separationTk_4806_);
v___x_4815_ = l_Lean_Fmt_Layouts_atomic(v___x_4814_);
lean_dec_ref(v___x_4814_);
v___x_4816_ = 2;
v___x_4817_ = l_Lean_Fmt_Layouts_prefixOperator(v_quantifier_4802_, v___x_4815_, v___x_4816_);
v___x_4818_ = ((size_t)1ULL);
v___x_4819_ = lean_usize_add(v_i_4798_, v___x_4818_);
v___x_4820_ = lean_array_uset(v_bs_x27_4808_, v_i_4798_, v___x_4817_);
v_i_4798_ = v___x_4819_;
v_bs_4799_ = v___x_4820_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0___boxed(lean_object* v_sz_4822_, lean_object* v_i_4823_, lean_object* v_bs_4824_){
_start:
{
size_t v_sz_boxed_4825_; size_t v_i_boxed_4826_; lean_object* v_res_4827_; 
v_sz_boxed_4825_ = lean_unbox_usize(v_sz_4822_);
lean_dec(v_sz_4822_);
v_i_boxed_4826_ = lean_unbox_usize(v_i_4823_);
lean_dec(v_i_4823_);
v_res_4827_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(v_sz_boxed_4825_, v_i_boxed_4826_, v_bs_4824_);
return v_res_4827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(size_t v_sz_4828_, size_t v_i_4829_, lean_object* v_bs_4830_){
_start:
{
uint8_t v___x_4831_; 
v___x_4831_ = lean_usize_dec_lt(v_i_4829_, v_sz_4828_);
if (v___x_4831_ == 0)
{
return v_bs_4830_;
}
else
{
lean_object* v_v_4832_; lean_object* v___x_4833_; lean_object* v_bs_x27_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; size_t v___x_4837_; size_t v___x_4838_; lean_object* v___x_4839_; 
v_v_4832_ = lean_array_uget(v_bs_4830_, v_i_4829_);
v___x_4833_ = lean_unsigned_to_nat(0u);
v_bs_x27_4834_ = lean_array_uset(v_bs_4830_, v_i_4829_, v___x_4833_);
v___x_4835_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_4832_);
v___x_4836_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4836_, 0, v___x_4835_);
lean_ctor_set_uint8(v___x_4836_, sizeof(void*)*1, v___x_4831_);
v___x_4837_ = ((size_t)1ULL);
v___x_4838_ = lean_usize_add(v_i_4829_, v___x_4837_);
v___x_4839_ = lean_array_uset(v_bs_x27_4834_, v_i_4829_, v___x_4836_);
v_i_4829_ = v___x_4838_;
v_bs_4830_ = v___x_4839_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1___boxed(lean_object* v_sz_4841_, lean_object* v_i_4842_, lean_object* v_bs_4843_){
_start:
{
size_t v_sz_boxed_4844_; size_t v_i_boxed_4845_; lean_object* v_res_4846_; 
v_sz_boxed_4844_ = lean_unbox_usize(v_sz_4841_);
lean_dec(v_sz_4841_);
v_i_boxed_4845_ = lean_unbox_usize(v_i_4842_);
lean_dec(v_i_4842_);
v_res_4846_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(v_sz_boxed_4844_, v_i_boxed_4845_, v_bs_4843_);
return v_res_4846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_quantified(lean_object* v_quantifierHeads_4847_, lean_object* v_body_4848_){
_start:
{
lean_object* v___x_4849_; lean_object* v___x_4850_; uint8_t v___x_4851_; 
v___x_4849_ = lean_array_get_size(v_quantifierHeads_4847_);
v___x_4850_ = lean_unsigned_to_nat(0u);
v___x_4851_ = lean_nat_dec_eq(v___x_4849_, v___x_4850_);
if (v___x_4851_ == 0)
{
size_t v_sz_4852_; size_t v___x_4853_; lean_object* v_quantifierHeads_4854_; size_t v_sz_4855_; lean_object* v_quantifierHeads_4856_; lean_object* v___x_4857_; lean_object* v_components_4858_; lean_object* v___x_4859_; lean_object* v_quantifiers_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; 
v_sz_4852_ = lean_array_size(v_quantifierHeads_4847_);
v___x_4853_ = ((size_t)0ULL);
v_quantifierHeads_4854_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__0(v_sz_4852_, v___x_4853_, v_quantifierHeads_4847_);
v_sz_4855_ = lean_array_size(v_quantifierHeads_4854_);
v_quantifierHeads_4856_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_quantified_spec__1(v_sz_4855_, v___x_4853_, v_quantifierHeads_4854_);
v___x_4857_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4857_, 0, v_body_4848_);
lean_ctor_set_uint8(v___x_4857_, sizeof(void*)*1, v___x_4851_);
v_components_4858_ = lean_array_push(v_quantifierHeads_4856_, v___x_4857_);
v___x_4859_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_infixOperator_addStickyAlt_x3f___closed__0));
v_quantifiers_4860_ = l_Lean_Fmt_TaggedDoc_fillSomeUsingSpaceWrapping(v_components_4858_, v___x_4859_);
v___x_4861_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v_quantifiers_4860_);
v___x_4862_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___x_4861_, v___x_4851_);
return v___x_4862_;
}
else
{
lean_dec_ref(v_quantifierHeads_4847_);
return v_body_4848_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_subtype(lean_object* v_lbTk_4866_, lean_object* v_lhs_4867_, lean_object* v_sepTk_4868_, lean_object* v_rhs_4869_, lean_object* v_rbTk_4870_, lean_object* v_format_4871_){
_start:
{
lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; uint8_t v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v_body_4880_; lean_object* v___x_4881_; 
v___x_4872_ = lean_unsigned_to_nat(3u);
v___x_4873_ = lean_mk_empty_array_with_capacity(v___x_4872_);
v___x_4874_ = lean_array_push(v___x_4873_, v_lhs_4867_);
v___x_4875_ = lean_array_push(v___x_4874_, v_sepTk_4868_);
v___x_4876_ = lean_array_push(v___x_4875_, v_rhs_4869_);
v___x_4877_ = 0;
v___x_4878_ = ((lean_object*)(l_Lean_Fmt_Layouts_subtype___closed__0));
v___x_4879_ = l_Lean_Fmt_Layouts_infixOperator(v___x_4876_, v___x_4878_);
v_body_4880_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___x_4879_, v___x_4877_);
v___x_4881_ = l_Lean_Fmt_Layouts_bracketed(v_lbTk_4866_, v_body_4880_, v_rbTk_4870_, v_format_4871_);
return v___x_4881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(lean_object* v_tk_4882_, lean_object* v_block_4883_, uint8_t v_allowFlattening_4884_){
_start:
{
lean_object* v___x_4885_; lean_object* v___x_4886_; 
v___x_4885_ = lean_obj_once(&l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0, &l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0_once, _init_l_Lean_Fmt_Layouts_keywordPrefixedSeq___closed__0);
v___x_4886_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_tk_4882_, v___x_4885_, v_block_4883_, v_allowFlattening_4884_);
return v___x_4886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken___boxed(lean_object* v_tk_4887_, lean_object* v_block_4888_, lean_object* v_allowFlattening_4889_){
_start:
{
uint8_t v_allowFlattening_boxed_4890_; lean_object* v_res_4891_; 
v_allowFlattening_boxed_4890_ = lean_unbox(v_allowFlattening_4889_);
v_res_4891_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(v_tk_4887_, v_block_4888_, v_allowFlattening_boxed_4890_);
return v_res_4891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(uint8_t v_allowFlattening_4892_, size_t v_sz_4893_, size_t v_i_4894_, lean_object* v_bs_4895_){
_start:
{
uint8_t v___x_4896_; 
v___x_4896_ = lean_usize_dec_lt(v_i_4894_, v_sz_4893_);
if (v___x_4896_ == 0)
{
return v_bs_4895_;
}
else
{
lean_object* v_v_4897_; lean_object* v_elseTk_4898_; lean_object* v_ifTk_4899_; lean_object* v_cond_4900_; lean_object* v_thenTk_4901_; lean_object* v_thenBlock_4902_; lean_object* v___x_4903_; lean_object* v_bs_x27_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v_tk_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; uint8_t v___x_4912_; lean_object* v___x_4913_; lean_object* v_head_4914_; lean_object* v_then_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v_trailingThen_4925_; size_t v___x_4926_; size_t v___x_4927_; lean_object* v___x_4928_; 
v_v_4897_ = lean_array_uget_borrowed(v_bs_4895_, v_i_4894_);
v_elseTk_4898_ = lean_ctor_get(v_v_4897_, 0);
lean_inc_ref(v_elseTk_4898_);
v_ifTk_4899_ = lean_ctor_get(v_v_4897_, 1);
lean_inc_ref(v_ifTk_4899_);
v_cond_4900_ = lean_ctor_get(v_v_4897_, 2);
lean_inc_ref(v_cond_4900_);
v_thenTk_4901_ = lean_ctor_get(v_v_4897_, 3);
lean_inc_ref(v_thenTk_4901_);
v_thenBlock_4902_ = lean_ctor_get(v_v_4897_, 4);
lean_inc_ref(v_thenBlock_4902_);
v___x_4903_ = lean_unsigned_to_nat(0u);
v_bs_x27_4904_ = lean_array_uset(v_bs_4895_, v_i_4894_, v___x_4903_);
v___x_4905_ = lean_unsigned_to_nat(2u);
v___x_4906_ = lean_mk_empty_array_with_capacity(v___x_4905_);
lean_inc_ref_n(v___x_4906_, 2);
v___x_4907_ = lean_array_push(v___x_4906_, v_elseTk_4898_);
v___x_4908_ = lean_array_push(v___x_4907_, v_ifTk_4899_);
v_tk_4909_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_4908_);
lean_dec_ref(v___x_4908_);
v___x_4910_ = lean_array_push(v___x_4906_, v_tk_4909_);
v___x_4911_ = lean_array_push(v___x_4910_, v_cond_4900_);
v___x_4912_ = 0;
v___x_4913_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4913_, 0, v___x_4896_);
lean_ctor_set_uint8(v___x_4913_, 1, v___x_4912_);
lean_ctor_set_uint8(v___x_4913_, 2, v___x_4912_);
lean_ctor_set_uint8(v___x_4913_, 3, v___x_4912_);
v_head_4914_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4911_, v___x_4913_);
v_then_4915_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(v_thenTk_4901_, v_thenBlock_4902_, v_allowFlattening_4892_);
v___x_4916_ = l_Lean_Fmt_TaggedDoc_hardNested(v_head_4914_);
v___x_4917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4917_, 0, v___x_4916_);
v___x_4918_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__1___closed__1);
v___x_4919_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_4917_, v___x_4918_);
v___x_4920_ = lean_box(0);
v___x_4921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4921_, 0, v_then_4915_);
v___x_4922_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4922_, 0, v___x_4920_);
lean_ctor_set(v___x_4922_, 1, v___x_4921_);
lean_ctor_set(v___x_4922_, 2, v___x_4920_);
v___x_4923_ = lean_array_push(v___x_4906_, v___x_4919_);
v___x_4924_ = lean_array_push(v___x_4923_, v___x_4922_);
v_trailingThen_4925_ = l_Lean_Fmt_TaggedDoc_combine(v___x_4924_);
lean_dec_ref(v___x_4924_);
v___x_4926_ = ((size_t)1ULL);
v___x_4927_ = lean_usize_add(v_i_4894_, v___x_4926_);
v___x_4928_ = lean_array_uset(v_bs_x27_4904_, v_i_4894_, v_trailingThen_4925_);
v_i_4894_ = v___x_4927_;
v_bs_4895_ = v___x_4928_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0___boxed(lean_object* v_allowFlattening_4930_, lean_object* v_sz_4931_, lean_object* v_i_4932_, lean_object* v_bs_4933_){
_start:
{
uint8_t v_allowFlattening_boxed_4934_; size_t v_sz_boxed_4935_; size_t v_i_boxed_4936_; lean_object* v_res_4937_; 
v_allowFlattening_boxed_4934_ = lean_unbox(v_allowFlattening_4930_);
v_sz_boxed_4935_ = lean_unbox_usize(v_sz_4931_);
lean_dec(v_sz_4931_);
v_i_boxed_4936_ = lean_unbox_usize(v_i_4932_);
lean_dec(v_i_4932_);
v_res_4937_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(v_allowFlattening_boxed_4934_, v_sz_boxed_4935_, v_i_boxed_4936_, v_bs_4933_);
return v_res_4937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(lean_object* v_elseIfs_4938_, lean_object* v_elseTk_4939_, lean_object* v_elseBlock_4940_, uint8_t v_allowFlattening_4941_){
_start:
{
size_t v_sz_4942_; size_t v___x_4943_; lean_object* v_elseIfs_4944_; lean_object* v_else_4945_; lean_object* v_blocks_4946_; size_t v_sz_4947_; lean_object* v_blocks_4948_; lean_object* v_conditional_4949_; lean_object* v___x_4950_; 
v_sz_4942_ = lean_array_size(v_elseIfs_4938_);
v___x_4943_ = ((size_t)0ULL);
v_elseIfs_4944_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk_spec__0(v_allowFlattening_4941_, v_sz_4942_, v___x_4943_, v_elseIfs_4938_);
v_else_4945_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_attachBlockToToken(v_elseTk_4939_, v_elseBlock_4940_, v_allowFlattening_4941_);
v_blocks_4946_ = lean_array_push(v_elseIfs_4944_, v_else_4945_);
v_sz_4947_ = lean_array_size(v_blocks_4946_);
v_blocks_4948_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Layouts_array_spec__4(v_sz_4947_, v___x_4943_, v_blocks_4946_);
v_conditional_4949_ = l_Lean_Fmt_TaggedDoc_combine(v_blocks_4948_);
lean_dec_ref(v_blocks_4948_);
v___x_4950_ = l_Lean_Fmt_TaggedDoc_aligned(v_conditional_4949_);
return v___x_4950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk___boxed(lean_object* v_elseIfs_4951_, lean_object* v_elseTk_4952_, lean_object* v_elseBlock_4953_, lean_object* v_allowFlattening_4954_){
_start:
{
uint8_t v_allowFlattening_boxed_4955_; lean_object* v_res_4956_; 
v_allowFlattening_boxed_4955_ = lean_unbox(v_allowFlattening_4954_);
v_res_4956_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_4951_, v_elseTk_4952_, v_elseBlock_4953_, v_allowFlattening_boxed_4955_);
return v_res_4956_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(lean_object* v_as_4957_, size_t v_i_4958_, size_t v_stop_4959_, lean_object* v_b_4960_){
_start:
{
lean_object* v___y_4962_; uint8_t v___x_4966_; 
v___x_4966_ = lean_usize_dec_eq(v_i_4958_, v_stop_4959_);
if (v___x_4966_ == 0)
{
lean_object* v___x_4967_; lean_object* v_elseTk_4968_; lean_object* v_ifTk_4969_; lean_object* v_cond_4970_; lean_object* v_thenTk_4971_; lean_object* v_thenBlock_4972_; uint8_t v___x_4973_; 
v___x_4967_ = lean_array_uget_borrowed(v_as_4957_, v_i_4958_);
v_elseTk_4968_ = lean_ctor_get(v___x_4967_, 0);
v_ifTk_4969_ = lean_ctor_get(v___x_4967_, 1);
v_cond_4970_ = lean_ctor_get(v___x_4967_, 2);
v_thenTk_4971_ = lean_ctor_get(v___x_4967_, 3);
v_thenBlock_4972_ = lean_ctor_get(v___x_4967_, 4);
v___x_4973_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_elseTk_4968_);
if (v___x_4973_ == 0)
{
lean_object* v___x_4974_; 
lean_inc(v___x_4967_);
v___x_4974_ = lean_array_push(v_b_4960_, v___x_4967_);
v___y_4962_ = v___x_4974_;
goto v___jp_4961_;
}
else
{
uint8_t v___x_4975_; 
v___x_4975_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_ifTk_4969_);
if (v___x_4975_ == 0)
{
lean_object* v___x_4976_; 
lean_inc(v___x_4967_);
v___x_4976_ = lean_array_push(v_b_4960_, v___x_4967_);
v___y_4962_ = v___x_4976_;
goto v___jp_4961_;
}
else
{
uint8_t v___x_4977_; 
v___x_4977_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_cond_4970_);
if (v___x_4977_ == 0)
{
lean_object* v___x_4978_; 
lean_inc(v___x_4967_);
v___x_4978_ = lean_array_push(v_b_4960_, v___x_4967_);
v___y_4962_ = v___x_4978_;
goto v___jp_4961_;
}
else
{
uint8_t v___x_4979_; 
v___x_4979_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_thenTk_4971_);
if (v___x_4979_ == 0)
{
lean_object* v___x_4980_; 
lean_inc(v___x_4967_);
v___x_4980_ = lean_array_push(v_b_4960_, v___x_4967_);
v___y_4962_ = v___x_4980_;
goto v___jp_4961_;
}
else
{
uint8_t v___x_4981_; 
v___x_4981_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_thenBlock_4972_);
if (v___x_4981_ == 0)
{
lean_object* v___x_4982_; 
lean_inc(v___x_4967_);
v___x_4982_ = lean_array_push(v_b_4960_, v___x_4967_);
v___y_4962_ = v___x_4982_;
goto v___jp_4961_;
}
else
{
v___y_4962_ = v_b_4960_;
goto v___jp_4961_;
}
}
}
}
}
}
else
{
return v_b_4960_;
}
v___jp_4961_:
{
size_t v___x_4963_; size_t v___x_4964_; 
v___x_4963_ = ((size_t)1ULL);
v___x_4964_ = lean_usize_add(v_i_4958_, v___x_4963_);
v_i_4958_ = v___x_4964_;
v_b_4960_ = v___y_4962_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0___boxed(lean_object* v_as_4983_, lean_object* v_i_4984_, lean_object* v_stop_4985_, lean_object* v_b_4986_){
_start:
{
size_t v_i_boxed_4987_; size_t v_stop_boxed_4988_; lean_object* v_res_4989_; 
v_i_boxed_4987_ = lean_unbox_usize(v_i_4984_);
lean_dec(v_i_4984_);
v_stop_boxed_4988_ = lean_unbox_usize(v_stop_4985_);
lean_dec(v_stop_4985_);
v_res_4989_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(v_as_4983_, v_i_boxed_4987_, v_stop_boxed_4988_, v_b_4986_);
lean_dec_ref(v_as_4983_);
return v_res_4989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_conditional(lean_object* v_ifTk_4992_, lean_object* v_cond_4993_, lean_object* v_thenTk_4994_, lean_object* v_thenBlock_4995_, lean_object* v_elseIfs_4996_, lean_object* v_elseTk_4997_, lean_object* v_elseBlock_4998_, uint8_t v_allowFlattening_4999_){
_start:
{
lean_object* v___y_5001_; uint8_t v___y_5002_; lean_object* v___y_5021_; lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5027_; uint8_t v___x_5028_; 
v___x_5025_ = lean_unsigned_to_nat(0u);
v___x_5026_ = lean_array_get_size(v_elseIfs_4996_);
v___x_5027_ = ((lean_object*)(l_Lean_Fmt_Layouts_conditional___closed__0));
v___x_5028_ = lean_nat_dec_lt(v___x_5025_, v___x_5026_);
if (v___x_5028_ == 0)
{
v___y_5021_ = v___x_5027_;
goto v___jp_5020_;
}
else
{
size_t v___x_5029_; size_t v___x_5030_; lean_object* v___x_5031_; 
v___x_5029_ = ((size_t)0ULL);
v___x_5030_ = lean_usize_of_nat(v___x_5026_);
v___x_5031_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Layouts_conditional_spec__0(v_elseIfs_4996_, v___x_5029_, v___x_5030_, v___x_5027_);
v___y_5021_ = v___x_5031_;
goto v___jp_5020_;
}
v___jp_5000_:
{
lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v_elseIfs_5008_; 
v___x_5003_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5004_, 0, v___x_5003_);
lean_ctor_set(v___x_5004_, 1, v_ifTk_4992_);
lean_ctor_set(v___x_5004_, 2, v_cond_4993_);
lean_ctor_set(v___x_5004_, 3, v_thenTk_4994_);
lean_ctor_set(v___x_5004_, 4, v_thenBlock_4995_);
v___x_5005_ = lean_unsigned_to_nat(1u);
v___x_5006_ = lean_mk_empty_array_with_capacity(v___x_5005_);
v___x_5007_ = lean_array_push(v___x_5006_, v___x_5004_);
v_elseIfs_5008_ = l_Array_append___redArg(v___x_5007_, v___y_5001_);
lean_dec_ref(v___y_5001_);
if (v___y_5002_ == 0)
{
lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5009_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_5008_, v_elseTk_4997_, v_elseBlock_4998_, v___y_5002_);
v___x_5010_ = l_Lean_Fmt_TaggedDoc_unflattenable(v___x_5009_);
return v___x_5010_;
}
else
{
lean_object* v___x_5011_; lean_object* v___x_5012_; uint8_t v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
lean_inc_ref(v_elseBlock_4998_);
lean_inc_ref(v_elseTk_4997_);
lean_inc_ref(v_elseIfs_5008_);
v___x_5011_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_5008_, v_elseTk_4997_, v_elseBlock_4998_, v___y_5002_);
v___x_5012_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_5011_);
v___x_5013_ = 0;
v___x_5014_ = l___private_Lean_Fmt_FmtM_Layouts_0__Lean_Fmt_Layouts_conditional_mk(v_elseIfs_5008_, v_elseTk_4997_, v_elseBlock_4998_, v___x_5013_);
v___x_5015_ = lean_unsigned_to_nat(2u);
v___x_5016_ = lean_mk_empty_array_with_capacity(v___x_5015_);
v___x_5017_ = lean_array_push(v___x_5016_, v___x_5012_);
v___x_5018_ = lean_array_push(v___x_5017_, v___x_5014_);
v___x_5019_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_5018_);
return v___x_5019_;
}
}
v___jp_5020_:
{
if (v_allowFlattening_4999_ == 0)
{
v___y_5001_ = v___y_5021_;
v___y_5002_ = v_allowFlattening_4999_;
goto v___jp_5000_;
}
else
{
lean_object* v___x_5022_; lean_object* v___x_5023_; uint8_t v___x_5024_; 
v___x_5022_ = lean_array_get_size(v___y_5021_);
v___x_5023_ = lean_unsigned_to_nat(0u);
v___x_5024_ = lean_nat_dec_eq(v___x_5022_, v___x_5023_);
v___y_5001_ = v___y_5021_;
v___y_5002_ = v___x_5024_;
goto v___jp_5000_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_conditional___boxed(lean_object* v_ifTk_5032_, lean_object* v_cond_5033_, lean_object* v_thenTk_5034_, lean_object* v_thenBlock_5035_, lean_object* v_elseIfs_5036_, lean_object* v_elseTk_5037_, lean_object* v_elseBlock_5038_, lean_object* v_allowFlattening_5039_){
_start:
{
uint8_t v_allowFlattening_boxed_5040_; lean_object* v_res_5041_; 
v_allowFlattening_boxed_5040_ = lean_unbox(v_allowFlattening_5039_);
v_res_5041_ = l_Lean_Fmt_Layouts_conditional(v_ifTk_5032_, v_cond_5033_, v_thenTk_5034_, v_thenBlock_5035_, v_elseIfs_5036_, v_elseTk_5037_, v_elseBlock_5038_, v_allowFlattening_boxed_5040_);
lean_dec_ref(v_elseIfs_5036_);
return v_res_5041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Layouts_strLit(lean_object* v_prefix_5042_, lean_object* v_str_5043_){
_start:
{
lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; uint8_t v___x_5049_; lean_object* v___x_5050_; 
v___x_5044_ = lean_unsigned_to_nat(2u);
v___x_5045_ = lean_mk_empty_array_with_capacity(v___x_5044_);
v___x_5046_ = lean_array_push(v___x_5045_, v_prefix_5042_);
v___x_5047_ = lean_array_push(v___x_5046_, v_str_5043_);
v___x_5048_ = l_Lean_Fmt_Layouts_atomic(v___x_5047_);
lean_dec_ref(v___x_5047_);
v___x_5049_ = 0;
v___x_5050_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_5048_, v___x_5049_);
return v___x_5050_;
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
