// Lean compiler output
// Module: Lean.Compiler.LCNF.ToImpureType
// Imports: public import Lean.Compiler.LCNF.Irrelevant import Lean.Compiler.LCNF.MonoTypes import Lean.Runtime import Init.Data.Format.Macro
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_setHasTrivialStructure_x3f(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Irrelevant_setHasTrivialStructure_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorInfo_default;
extern lean_object* l_Lean_maxCtorNumObjs;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_setOtherDeclMonoType(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_toMonoType(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Compiler_LCNF_Irrelevant_hasTrivialStructure_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getOtherDeclBaseType(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getParamTypes(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_CtorInfo_checkValid(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tagged"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 57, 252, 162, 142, 133, 51, 193)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__10_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ToImpureType"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 154, 3, 9, 42, 52, 199, 231)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(14, 103, 172, 122, 112, 104, 83, 202)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(183, 21, 192, 83, 126, 85, 186, 68)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(169, 76, 182, 201, 28, 76, 239, 149)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(172, 159, 124, 100, 112, 3, 128, 86)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "impureTypeExt"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 215, 204, 232, 104, 251, 181, 107)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "impureTrivialStructureInfoExt"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(121, 218, 151, 106, 231, 134, 17, 84)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTrivialStructureInfoExt;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Subtype"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ST"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Void"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nonemptyType"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lcErased"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lcVoid"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(68, 180, 59, 167, 252, 217, 37, 174)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__8;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__9;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__10_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__11_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__13;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(171, 218, 234, 194, 194, 57, 75, 5)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__14 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__14_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__15;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__16;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__17 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__17_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__18;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__19;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__20 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__20_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__21;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__22;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__23 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__23_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__24;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__25;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__26 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__26_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__27;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__28;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__29;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__30;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__31;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___boxed(lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6;
static const lean_array_object l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15;
static lean_once_cell_t l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1(lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Compiler.LCNF.ToImpureType"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.computeImpureType"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "obj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 235, 44, 74, 242, 121, 239, 90)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_setImpureType___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_setImpureType___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_setImpureType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_setImpureType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setImpureType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setImpureType___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_nameToImpureType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Compiler_LCNF_nameToImpureType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_nameToImpureType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_nameToImpureType___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_nameToImpureType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "` was not compiled; `compileDecls` must run on inductive types first"};
static const lean_object* l_Lean_Compiler_LCNF_nameToImpureType___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_nameToImpureType___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_nameToImpureType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_nameToImpureType___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_nameToImpureType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_nameToImpureType___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lcAny"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_toImpureType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_toImpureType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpureType___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_toImpureType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Compiler.LCNF.toImpureType"};
static const lean_object* l_Lean_Compiler_LCNF_toImpureType___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpureType___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toImpureType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toImpureType___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_toImpureType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toImpureType___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpureType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toImpureType___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_erased_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_erased_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_object_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_object_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_usize_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_usize_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_scalar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_scalar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_void_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_void_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spilled_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spilled_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "◾"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "obj@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__2_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__4_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "usize@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__6_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__7_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "scalar#"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__8_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__8_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__9_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__10_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__10_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__11_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "void"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__12_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__12_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__13_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__14 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__14_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__14_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__15 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__15_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_instToFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_instToFormat___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_instToFormat___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_instToFormat = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_instToFormat___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_spillLinkIdx___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_spillLinkIdx___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_spillLinkIdx;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_numSpillObjs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_numSpillObjs___boxed(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_spillCtorInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "spill"};
static const lean_object* l_Lean_Compiler_LCNF_spillCtorInfo___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_spillCtorInfo___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_spillCtorInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_spillCtorInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(204, 44, 31, 101, 209, 151, 202, 87)}};
static const lean_object* l_Lean_Compiler_LCNF_spillCtorInfo___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_spillCtorInfo___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_spillCtorInfo(lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCtorLayout;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ctorLayoutExt"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(157, 123, 250, 80, 124, 9, 225, 155)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.setCtorLayout.fillCache"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setCtorLayout(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setCtorLayout___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getCtorLayout(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getCtorLayout___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__0_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__2 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__2_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__4 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__4_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Compiler.LCNF.compileInductives"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_compileInductives___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_compileInductives___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_compileInductives___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_compileInductives(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_compileInductives___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_10_ = lean_box(0);
v___x_11_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__4));
v___x_12_ = l_Lean_Expr_const___override(v___x_11_, v___x_10_);
return v___x_12_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_16_ = lean_box(0);
v___x_17_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__7));
v___x_18_ = l_Lean_Expr_const___override(v___x_17_, v___x_16_);
return v___x_18_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11(void){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_22_ = lean_box(0);
v___x_23_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__10));
v___x_24_ = l_Lean_Expr_const___override(v___x_23_, v___x_22_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum(lean_object* v_numCtors_25_){
_start:
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_unsigned_to_nat(1u);
v___x_27_ = lean_nat_dec_eq(v_numCtors_25_, v___x_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_unsigned_to_nat(256u);
v___x_29_ = lean_nat_dec_lt(v_numCtors_25_, v___x_28_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; uint8_t v___x_31_; 
v___x_30_ = lean_unsigned_to_nat(65536u);
v___x_31_ = lean_nat_dec_lt(v_numCtors_25_, v___x_30_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_32_ = lean_uint64_to_nat(4294967296ULL);
v___x_33_ = lean_nat_dec_lt(v_numCtors_25_, v___x_32_);
lean_dec(v___x_32_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; 
v___x_34_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2);
return v___x_34_;
}
else
{
lean_object* v___x_35_; 
v___x_35_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5);
return v___x_35_;
}
}
else
{
lean_object* v___x_36_; 
v___x_36_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8);
return v___x_36_;
}
}
else
{
lean_object* v___x_37_; 
v___x_37_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11);
return v___x_37_;
}
}
else
{
lean_object* v___x_38_; 
v___x_38_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__2);
return v___x_38_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___boxed(lean_object* v_numCtors_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum(v_numCtors_39_);
lean_dec(v_numCtors_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__0(lean_object* v_env_41_, lean_object* v_as_42_, size_t v_i_43_, size_t v_stop_44_, lean_object* v_b_45_){
_start:
{
lean_object* v___y_47_; uint8_t v___x_51_; 
v___x_51_ = lean_usize_dec_eq(v_i_43_, v_stop_44_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; lean_object* v_fst_53_; uint8_t v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_52_ = lean_array_uget_borrowed(v_as_42_, v_i_43_);
v_fst_53_ = lean_ctor_get(v___x_52_, 0);
v___x_54_ = 1;
lean_inc_ref(v_env_41_);
v___x_55_ = l_Lean_Environment_setExporting(v_env_41_, v___x_54_);
v___x_56_ = l_Lean_Environment_contains(v___x_55_, v_fst_53_, v___x_54_);
lean_dec_ref(v___x_55_);
if (v___x_56_ == 0)
{
v___y_47_ = v_b_45_;
goto v___jp_46_;
}
else
{
lean_object* v___x_57_; 
lean_inc(v___x_52_);
v___x_57_ = lean_array_push(v_b_45_, v___x_52_);
v___y_47_ = v___x_57_;
goto v___jp_46_;
}
}
else
{
lean_dec_ref(v_env_41_);
return v_b_45_;
}
v___jp_46_:
{
size_t v___x_48_; size_t v___x_49_; 
v___x_48_ = ((size_t)1ULL);
v___x_49_ = lean_usize_add(v_i_43_, v___x_48_);
v_i_43_ = v___x_49_;
v_b_45_ = v___y_47_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_58_, lean_object* v_as_59_, lean_object* v_i_60_, lean_object* v_stop_61_, lean_object* v_b_62_){
_start:
{
size_t v_i_boxed_63_; size_t v_stop_boxed_64_; lean_object* v_res_65_; 
v_i_boxed_63_ = lean_unbox_usize(v_i_60_);
lean_dec(v_i_60_);
v_stop_boxed_64_ = lean_unbox_usize(v_stop_61_);
lean_dec(v_stop_61_);
v_res_65_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__0(v_env_58_, v_as_59_, v_i_boxed_63_, v_stop_boxed_64_, v_b_62_);
lean_dec_ref(v_as_59_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1(lean_object* v_init_66_, lean_object* v_x_67_){
_start:
{
if (!lean_is_scalar(v_x_67_))
{
lean_object* v_k_68_; lean_object* v_v_69_; lean_object* v_l_70_; lean_object* v_r_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v_k_68_ = lean_ctor_get(v_x_67_, 1);
v_v_69_ = lean_ctor_get(v_x_67_, 2);
v_l_70_ = lean_ctor_get(v_x_67_, 3);
v_r_71_ = lean_ctor_get(v_x_67_, 4);
v___x_72_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1(v_init_66_, v_l_70_);
lean_inc(v_v_69_);
lean_inc(v_k_68_);
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v_k_68_);
lean_ctor_set(v___x_73_, 1, v_v_69_);
v___x_74_ = lean_array_push(v___x_72_, v___x_73_);
v_init_66_ = v___x_74_;
v_x_67_ = v_r_71_;
goto _start;
}
else
{
return v_init_66_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object* v_init_76_, lean_object* v_x_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1(v_init_76_, v_x_77_);
lean_dec(v_x_77_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__2(lean_object* v_env_79_, lean_object* v_as_80_, size_t v_i_81_, size_t v_stop_82_, lean_object* v_b_83_){
_start:
{
lean_object* v___y_85_; uint8_t v___x_89_; 
v___x_89_ = lean_usize_dec_eq(v_i_81_, v_stop_82_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v_fst_91_; uint8_t v___x_92_; 
v___x_90_ = lean_array_uget_borrowed(v_as_80_, v_i_81_);
v_fst_91_ = lean_ctor_get(v___x_90_, 0);
v___x_92_ = l_Lean_Environment_contains(v_env_79_, v_fst_91_, v___x_89_);
if (v___x_92_ == 0)
{
v___y_85_ = v_b_83_;
goto v___jp_84_;
}
else
{
lean_object* v___x_93_; 
lean_inc(v___x_90_);
v___x_93_ = lean_array_push(v_b_83_, v___x_90_);
v___y_85_ = v___x_93_;
goto v___jp_84_;
}
}
else
{
return v_b_83_;
}
v___jp_84_:
{
size_t v___x_86_; size_t v___x_87_; 
v___x_86_ = ((size_t)1ULL);
v___x_87_ = lean_usize_add(v_i_81_, v___x_86_);
v_i_81_ = v___x_87_;
v_b_83_ = v___y_85_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__2___boxed(lean_object* v_env_94_, lean_object* v_as_95_, lean_object* v_i_96_, lean_object* v_stop_97_, lean_object* v_b_98_){
_start:
{
size_t v_i_boxed_99_; size_t v_stop_boxed_100_; lean_object* v_res_101_; 
v_i_boxed_99_ = lean_unbox_usize(v_i_96_);
lean_dec(v_i_96_);
v_stop_boxed_100_ = lean_unbox_usize(v_stop_97_);
lean_dec(v_stop_97_);
v_res_101_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__2(v_env_94_, v_as_95_, v_i_boxed_99_, v_stop_boxed_100_, v_b_98_);
lean_dec_ref(v_as_95_);
lean_dec_ref(v_env_94_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_(lean_object* v___x_102_, lean_object* v_env_103_, lean_object* v_s_104_){
_start:
{
lean_object* v___y_106_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_115_ = lean_mk_empty_array_with_capacity(v___x_102_);
v___x_116_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1(v___x_115_, v_s_104_);
v___x_117_ = lean_array_get_size(v___x_116_);
v___x_118_ = lean_mk_empty_array_with_capacity(v___x_102_);
v___x_119_ = lean_nat_dec_lt(v___x_102_, v___x_117_);
if (v___x_119_ == 0)
{
lean_dec_ref(v___x_116_);
v___y_106_ = v___x_118_;
goto v___jp_105_;
}
else
{
size_t v___x_120_; size_t v___x_121_; lean_object* v___x_122_; 
v___x_120_ = ((size_t)0ULL);
v___x_121_ = lean_usize_of_nat(v___x_117_);
v___x_122_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__2(v_env_103_, v___x_116_, v___x_120_, v___x_121_, v___x_118_);
lean_dec_ref(v___x_116_);
v___y_106_ = v___x_122_;
goto v___jp_105_;
}
v___jp_105_:
{
lean_object* v___x_107_; lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_107_ = lean_array_get_size(v___y_106_);
v___x_108_ = lean_mk_empty_array_with_capacity(v___x_102_);
v___x_109_ = lean_nat_dec_lt(v___x_102_, v___x_107_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; 
lean_dec_ref(v_env_103_);
lean_inc_ref(v___x_108_);
v___x_110_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_110_, 0, v___x_108_);
lean_ctor_set(v___x_110_, 1, v___x_108_);
lean_ctor_set(v___x_110_, 2, v___y_106_);
return v___x_110_;
}
else
{
size_t v___x_111_; size_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_111_ = ((size_t)0ULL);
v___x_112_ = lean_usize_of_nat(v___x_107_);
v___x_113_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__0(v_env_103_, v___y_106_, v___x_111_, v___x_112_, v___x_108_);
lean_inc_ref(v___x_113_);
v___x_114_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_114_, 0, v___x_113_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
lean_ctor_set(v___x_114_, 2, v___y_106_);
return v___x_114_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed(lean_object* v___x_123_, lean_object* v_env_124_, lean_object* v_s_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_(v___x_123_, v_env_124_, v_s_125_);
lean_dec(v_s_125_);
lean_dec(v___x_123_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_166_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___f_166_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_));
v___x_167_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_));
v___x_168_ = lean_box(0);
v___x_169_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_167_, v___x_168_, v___x_169_, v___f_166_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed(lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2_();
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1(lean_object* v_init_174_, lean_object* v_t_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1_spec__1(v_init_174_, v_t_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1___boxed(lean_object* v_init_177_, lean_object* v_t_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2__spec__1(v_init_177_, v_t_178_);
lean_dec(v_t_178_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__2(lean_object* v_env_180_, lean_object* v_as_181_, size_t v_i_182_, size_t v_stop_183_, lean_object* v_b_184_){
_start:
{
lean_object* v___y_186_; uint8_t v___x_190_; 
v___x_190_ = lean_usize_dec_eq(v_i_182_, v_stop_183_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; lean_object* v_fst_192_; uint8_t v___x_193_; 
v___x_191_ = lean_array_uget_borrowed(v_as_181_, v_i_182_);
v_fst_192_ = lean_ctor_get(v___x_191_, 0);
v___x_193_ = l_Lean_Environment_contains(v_env_180_, v_fst_192_, v___x_190_);
if (v___x_193_ == 0)
{
v___y_186_ = v_b_184_;
goto v___jp_185_;
}
else
{
lean_object* v___x_194_; 
lean_inc(v___x_191_);
v___x_194_ = lean_array_push(v_b_184_, v___x_191_);
v___y_186_ = v___x_194_;
goto v___jp_185_;
}
}
else
{
return v_b_184_;
}
v___jp_185_:
{
size_t v___x_187_; size_t v___x_188_; 
v___x_187_ = ((size_t)1ULL);
v___x_188_ = lean_usize_add(v_i_182_, v___x_187_);
v_i_182_ = v___x_188_;
v_b_184_ = v___y_186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__2___boxed(lean_object* v_env_195_, lean_object* v_as_196_, lean_object* v_i_197_, lean_object* v_stop_198_, lean_object* v_b_199_){
_start:
{
size_t v_i_boxed_200_; size_t v_stop_boxed_201_; lean_object* v_res_202_; 
v_i_boxed_200_ = lean_unbox_usize(v_i_197_);
lean_dec(v_i_197_);
v_stop_boxed_201_ = lean_unbox_usize(v_stop_198_);
lean_dec(v_stop_198_);
v_res_202_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__2(v_env_195_, v_as_196_, v_i_boxed_200_, v_stop_boxed_201_, v_b_199_);
lean_dec_ref(v_as_196_);
lean_dec_ref(v_env_195_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1(lean_object* v_init_203_, lean_object* v_x_204_){
_start:
{
if (!lean_is_scalar(v_x_204_))
{
lean_object* v_k_205_; lean_object* v_v_206_; lean_object* v_l_207_; lean_object* v_r_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v_k_205_ = lean_ctor_get(v_x_204_, 1);
v_v_206_ = lean_ctor_get(v_x_204_, 2);
v_l_207_ = lean_ctor_get(v_x_204_, 3);
v_r_208_ = lean_ctor_get(v_x_204_, 4);
v___x_209_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1(v_init_203_, v_l_207_);
lean_inc(v_v_206_);
lean_inc(v_k_205_);
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v_k_205_);
lean_ctor_set(v___x_210_, 1, v_v_206_);
v___x_211_ = lean_array_push(v___x_209_, v___x_210_);
v_init_203_ = v___x_211_;
v_x_204_ = v_r_208_;
goto _start;
}
else
{
return v_init_203_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object* v_init_213_, lean_object* v_x_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1(v_init_213_, v_x_214_);
lean_dec(v_x_214_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__0(lean_object* v_env_216_, lean_object* v_as_217_, size_t v_i_218_, size_t v_stop_219_, lean_object* v_b_220_){
_start:
{
lean_object* v___y_222_; uint8_t v___x_226_; 
v___x_226_ = lean_usize_dec_eq(v_i_218_, v_stop_219_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v_fst_228_; uint8_t v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_227_ = lean_array_uget_borrowed(v_as_217_, v_i_218_);
v_fst_228_ = lean_ctor_get(v___x_227_, 0);
v___x_229_ = 1;
lean_inc_ref(v_env_216_);
v___x_230_ = l_Lean_Environment_setExporting(v_env_216_, v___x_229_);
v___x_231_ = l_Lean_Environment_contains(v___x_230_, v_fst_228_, v___x_229_);
lean_dec_ref(v___x_230_);
if (v___x_231_ == 0)
{
v___y_222_ = v_b_220_;
goto v___jp_221_;
}
else
{
lean_object* v___x_232_; 
lean_inc(v___x_227_);
v___x_232_ = lean_array_push(v_b_220_, v___x_227_);
v___y_222_ = v___x_232_;
goto v___jp_221_;
}
}
else
{
lean_dec_ref(v_env_216_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_233_, lean_object* v_as_234_, lean_object* v_i_235_, lean_object* v_stop_236_, lean_object* v_b_237_){
_start:
{
size_t v_i_boxed_238_; size_t v_stop_boxed_239_; lean_object* v_res_240_; 
v_i_boxed_238_ = lean_unbox_usize(v_i_235_);
lean_dec(v_i_235_);
v_stop_boxed_239_ = lean_unbox_usize(v_stop_236_);
lean_dec(v_stop_236_);
v_res_240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__0(v_env_233_, v_as_234_, v_i_boxed_238_, v_stop_boxed_239_, v_b_237_);
lean_dec_ref(v_as_234_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_(lean_object* v___x_241_, lean_object* v_env_242_, lean_object* v_s_243_){
_start:
{
lean_object* v___y_245_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_254_ = lean_mk_empty_array_with_capacity(v___x_241_);
v___x_255_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1(v___x_254_, v_s_243_);
v___x_256_ = lean_array_get_size(v___x_255_);
v___x_257_ = lean_mk_empty_array_with_capacity(v___x_241_);
v___x_258_ = lean_nat_dec_lt(v___x_241_, v___x_256_);
if (v___x_258_ == 0)
{
lean_dec_ref(v___x_255_);
v___y_245_ = v___x_257_;
goto v___jp_244_;
}
else
{
size_t v___x_259_; size_t v___x_260_; lean_object* v___x_261_; 
v___x_259_ = ((size_t)0ULL);
v___x_260_ = lean_usize_of_nat(v___x_256_);
v___x_261_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__2(v_env_242_, v___x_255_, v___x_259_, v___x_260_, v___x_257_);
lean_dec_ref(v___x_255_);
v___y_245_ = v___x_261_;
goto v___jp_244_;
}
v___jp_244_:
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_246_ = lean_array_get_size(v___y_245_);
v___x_247_ = lean_mk_empty_array_with_capacity(v___x_241_);
v___x_248_ = lean_nat_dec_lt(v___x_241_, v___x_246_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; 
lean_dec_ref(v_env_242_);
lean_inc_ref(v___x_247_);
v___x_249_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_249_, 0, v___x_247_);
lean_ctor_set(v___x_249_, 1, v___x_247_);
lean_ctor_set(v___x_249_, 2, v___y_245_);
return v___x_249_;
}
else
{
size_t v___x_250_; size_t v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_250_ = ((size_t)0ULL);
v___x_251_ = lean_usize_of_nat(v___x_246_);
v___x_252_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__0(v_env_242_, v___y_245_, v___x_250_, v___x_251_, v___x_247_);
lean_inc_ref(v___x_252_);
v___x_253_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
lean_ctor_set(v___x_253_, 2, v___y_245_);
return v___x_253_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed(lean_object* v___x_262_, lean_object* v_env_263_, lean_object* v_s_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_(v___x_262_, v_env_263_, v_s_264_);
lean_dec(v_s_264_);
lean_dec(v___x_262_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_273_; lean_object* v___x_274_; lean_object* v___x_275_; uint8_t v___x_276_; 
v___f_273_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_));
v___x_274_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_));
v___x_275_ = lean_box(0);
v___x_276_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_274_, v___x_275_, v___x_276_, v___f_273_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed(lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2_();
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1(lean_object* v_init_281_, lean_object* v_t_282_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1_spec__1(v_init_281_, v_t_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1___boxed(lean_object* v_init_284_, lean_object* v_t_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2__spec__1(v_init_284_, v_t_285_);
lean_dec(v_t_285_);
return v_res_286_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType(lean_object* v_type_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___y_298_; uint8_t v___y_299_; 
lean_inc_ref(v_type_292_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
uint8_t v___x_300_; 
v___x_300_ = lean_unbox(v___y_298_);
if (v___x_300_ == 0)
{
lean_object* v___y_301_; uint8_t v___y_302_; 
lean_dec(v___y_298_);
lean_inc_ref(v_type_292_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeFormerType(v_type_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_301_ = _res.v0;
v___y_302_ = _res.v1;
}
if (v___y_302_ == 0)
{
uint8_t v___x_303_; 
v___x_303_ = lean_unbox(v___y_301_);
if (v___x_303_ == 0)
{
lean_object* v___y_304_; uint8_t v___y_305_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
if (lean_obj_tag(v___y_304_) == 11)
{
lean_object* v_typeName_306_; 
v_typeName_306_ = lean_ctor_get(v___y_304_, 0);
lean_inc(v_typeName_306_);
if (lean_obj_tag(v_typeName_306_) == 1)
{
lean_object* v_pre_307_; 
v_pre_307_ = lean_ctor_get(v_typeName_306_, 0);
if (lean_obj_tag(v_pre_307_) == 0)
{
lean_object* v_idx_308_; lean_object* v_struct_309_; lean_object* v_str_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v_idx_308_ = lean_ctor_get(v___y_304_, 1);
lean_inc(v_idx_308_);
v_struct_309_ = lean_ctor_get(v___y_304_, 2);
lean_inc_ref(v_struct_309_);
lean_dec_ref_known(v___y_304_, 3);
v_str_310_ = lean_ctor_get(v_typeName_306_, 1);
lean_inc_ref(v_str_310_);
lean_dec_ref_known(v_typeName_306_, 2);
v___x_311_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__0));
v___x_312_ = lean_string_dec_eq(v_str_310_, v___x_311_);
lean_dec_ref(v_str_310_);
if (v___x_312_ == 0)
{
uint8_t v_tag_313_; 
lean_dec_ref(v_struct_309_);
lean_dec(v_idx_308_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_313_};
return _res;
}
else
{
lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_314_ = lean_unsigned_to_nat(0u);
v___x_315_ = lean_nat_dec_eq(v_idx_308_, v___x_314_);
lean_dec(v_idx_308_);
if (v___x_315_ == 0)
{
uint8_t v_tag_316_; lean_object* v___x_317_; 
lean_dec_ref(v_struct_309_);
lean_dec(v___y_301_);
v_tag_316_ = 0;
v___x_317_ = lean_box(v___x_315_);
struct lean_results_1 _res = {v___x_317_, v_tag_316_};
return _res;
}
else
{
if (lean_ptr_tag(v_struct_309_) == 5)
{
lean_object* v_fn_318_; 
v_fn_318_ = lean_ctor_get(v_struct_309_, 0);
lean_inc_ref(v_fn_318_);
lean_dec_ref_known(v_struct_309_, 2);
if (lean_ptr_tag(v_fn_318_) == 4)
{
lean_object* v_declName_319_; 
v_declName_319_ = lean_ctor_get(v_fn_318_, 0);
lean_inc(v_declName_319_);
if (lean_obj_tag(v_declName_319_) == 1)
{
lean_object* v_pre_320_; 
v_pre_320_ = lean_ctor_get(v_declName_319_, 0);
lean_inc(v_pre_320_);
if (lean_obj_tag(v_pre_320_) == 1)
{
lean_object* v_pre_321_; 
v_pre_321_ = lean_ctor_get(v_pre_320_, 0);
lean_inc(v_pre_321_);
if (lean_obj_tag(v_pre_321_) == 1)
{
lean_object* v_pre_322_; 
v_pre_322_ = lean_ctor_get(v_pre_321_, 0);
lean_inc(v_pre_322_);
if (lean_obj_tag(v_pre_322_) == 1)
{
lean_object* v_pre_323_; 
v_pre_323_ = lean_ctor_get(v_pre_322_, 0);
if (lean_obj_tag(v_pre_323_) == 0)
{
lean_object* v_us_324_; lean_object* v_str_325_; lean_object* v_str_326_; lean_object* v_str_327_; lean_object* v_str_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
v_us_324_ = lean_ctor_get(v_fn_318_, 1);
lean_inc(v_us_324_);
lean_dec_ref_known(v_fn_318_, 2);
v_str_325_ = lean_ctor_get(v_declName_319_, 1);
lean_inc_ref(v_str_325_);
lean_dec_ref_known(v_declName_319_, 2);
v_str_326_ = lean_ctor_get(v_pre_320_, 1);
lean_inc_ref(v_str_326_);
lean_dec_ref_known(v_pre_320_, 2);
v_str_327_ = lean_ctor_get(v_pre_321_, 1);
lean_inc_ref(v_str_327_);
lean_dec_ref_known(v_pre_321_, 2);
v_str_328_ = lean_ctor_get(v_pre_322_, 1);
lean_inc_ref(v_str_328_);
lean_dec_ref_known(v_pre_322_, 2);
v___x_329_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__1));
v___x_330_ = lean_string_dec_eq(v_str_328_, v___x_329_);
lean_dec_ref(v_str_328_);
if (v___x_330_ == 0)
{
uint8_t v_tag_331_; 
lean_dec_ref(v_str_327_);
lean_dec_ref(v_str_326_);
lean_dec_ref(v_str_325_);
lean_dec(v_us_324_);
v_tag_331_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_331_};
return _res;
}
else
{
lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_332_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__2));
v___x_333_ = lean_string_dec_eq(v_str_327_, v___x_332_);
lean_dec_ref(v_str_327_);
if (v___x_333_ == 0)
{
uint8_t v_tag_334_; lean_object* v___x_335_; 
lean_dec_ref(v_str_326_);
lean_dec_ref(v_str_325_);
lean_dec(v_us_324_);
lean_dec(v___y_301_);
v_tag_334_ = 0;
v___x_335_ = lean_box(v___x_333_);
struct lean_results_1 _res = {v___x_335_, v_tag_334_};
return _res;
}
else
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__3));
v___x_337_ = lean_string_dec_eq(v_str_326_, v___x_336_);
lean_dec_ref(v_str_326_);
if (v___x_337_ == 0)
{
uint8_t v_tag_338_; lean_object* v___x_339_; 
lean_dec_ref(v_str_325_);
lean_dec(v_us_324_);
lean_dec(v___y_301_);
v_tag_338_ = 0;
v___x_339_ = lean_box(v___x_337_);
struct lean_results_1 _res = {v___x_339_, v_tag_338_};
return _res;
}
else
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___closed__4));
v___x_341_ = lean_string_dec_eq(v_str_325_, v___x_340_);
lean_dec_ref(v_str_325_);
if (v___x_341_ == 0)
{
uint8_t v_tag_342_; lean_object* v___x_343_; 
lean_dec(v_us_324_);
lean_dec(v___y_301_);
v_tag_342_ = 0;
v___x_343_ = lean_box(v___x_341_);
struct lean_results_1 _res = {v___x_343_, v_tag_342_};
return _res;
}
else
{
if (lean_obj_tag(v_us_324_) == 0)
{
uint8_t v_tag_344_; lean_object* v___x_345_; 
lean_dec(v___y_301_);
v_tag_344_ = 0;
v___x_345_ = lean_box(v___x_341_);
struct lean_results_1 _res = {v___x_345_, v_tag_344_};
return _res;
}
else
{
uint8_t v_tag_346_; 
lean_dec(v_us_324_);
v_tag_346_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_346_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_347_; 
lean_dec_ref_known(v_pre_322_, 2);
lean_dec_ref_known(v_pre_321_, 2);
lean_dec_ref_known(v_pre_320_, 2);
lean_dec_ref_known(v_declName_319_, 2);
lean_dec_ref_known(v_fn_318_, 2);
v_tag_347_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_347_};
return _res;
}
}
else
{
uint8_t v_tag_348_; 
lean_dec(v_pre_322_);
lean_dec_ref_known(v_pre_321_, 2);
lean_dec_ref_known(v_pre_320_, 2);
lean_dec_ref_known(v_declName_319_, 2);
lean_dec_ref_known(v_fn_318_, 2);
v_tag_348_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_348_};
return _res;
}
}
else
{
uint8_t v_tag_349_; 
lean_dec(v_pre_321_);
lean_dec_ref_known(v_pre_320_, 2);
lean_dec_ref_known(v_declName_319_, 2);
lean_dec_ref_known(v_fn_318_, 2);
v_tag_349_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_349_};
return _res;
}
}
else
{
uint8_t v_tag_350_; 
lean_dec_ref_known(v_declName_319_, 2);
lean_dec(v_pre_320_);
lean_dec_ref_known(v_fn_318_, 2);
v_tag_350_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_350_};
return _res;
}
}
else
{
uint8_t v_tag_351_; 
lean_dec_ref_known(v_fn_318_, 2);
lean_dec(v_declName_319_);
v_tag_351_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_351_};
return _res;
}
}
else
{
uint8_t v_tag_352_; 
lean_dec_ref(v_fn_318_);
v_tag_352_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_352_};
return _res;
}
}
else
{
uint8_t v_tag_353_; 
lean_dec_ref(v_struct_309_);
v_tag_353_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_353_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_354_; 
lean_dec_ref_known(v_typeName_306_, 2);
lean_dec_ref_known(v___y_304_, 3);
v_tag_354_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_354_};
return _res;
}
}
else
{
uint8_t v_tag_355_; 
lean_dec_ref_known(v___y_304_, 3);
lean_dec(v_typeName_306_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_355_};
return _res;
}
}
else
{
uint8_t v_tag_356_; 
lean_dec(v___y_304_);
v_tag_356_ = 0;
struct lean_results_1 _res = {v___y_301_, v_tag_356_};
return _res;
}
}
else
{
uint8_t v_tag_357_; 
lean_dec(v___y_301_);
v_tag_357_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_357_};
return _res;
}
}
else
{
lean_dec_ref(v_type_292_);
struct lean_results_1 _res = {v___y_301_, v___y_302_};
return _res;
}
}
else
{
lean_dec_ref(v_type_292_);
struct lean_results_1 _res = {v___y_301_, v___y_302_};
return _res;
}
}
else
{
lean_dec_ref(v_type_292_);
struct lean_results_1 _res = {v___y_298_, v___y_299_};
return _res;
}
}
else
{
lean_dec_ref(v_type_292_);
struct lean_results_1 _res = {v___y_298_, v___y_299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType___boxed(lean_object* v_type_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureIrrelevantType(v_type_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f(lean_object* v_declName_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_370_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTrivialStructureInfoExt;
v___x_371_ = ((lean_object*)(l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f___closed__0));
return l_Lean_Compiler_LCNF_Irrelevant_setHasTrivialStructure_x3f(v___x_370_, v___x_371_, v_declName_366_, v_a_367_, v_a_368_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f___boxed(lean_object* v_declName_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f(v_declName_374_, v_a_375_, v_a_376_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
return v_res_378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(lean_object* v_declName_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTrivialStructureInfoExt;
return l_Lean_Compiler_LCNF_Irrelevant_hasTrivialStructure_x3f(v___x_383_, v_declName_379_, v_a_380_, v_a_381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f___boxed(lean_object* v_declName_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_declName_386_, v_a_387_, v_a_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
return v_res_390_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__8(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = lean_box(0);
v___x_401_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__7));
v___x_402_ = l_Lean_Expr_const___override(v___x_401_, v___x_400_);
return v___x_402_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__9(void){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__8, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__8);
v___x_404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
return v___x_404_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = lean_box(0);
v___x_409_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__11));
v___x_410_ = l_Lean_Expr_const___override(v___x_409_, v___x_408_);
return v___x_410_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__13(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v___x_412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
return v___x_412_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__15(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_415_ = lean_box(0);
v___x_416_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__14));
v___x_417_ = l_Lean_Expr_const___override(v___x_416_, v___x_415_);
return v___x_417_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__16(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__15, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__15_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__15);
v___x_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
return v___x_419_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__18(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_422_ = lean_box(0);
v___x_423_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__17));
v___x_424_ = l_Lean_Expr_const___override(v___x_423_, v___x_422_);
return v___x_424_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__19(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__18, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__18_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__18);
v___x_426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
return v___x_426_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__21(void){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_429_ = lean_box(0);
v___x_430_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__20));
v___x_431_ = l_Lean_Expr_const___override(v___x_430_, v___x_429_);
return v___x_431_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__22(void){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__21, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__21_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__21);
v___x_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__24(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_436_ = lean_box(0);
v___x_437_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__23));
v___x_438_ = l_Lean_Expr_const___override(v___x_437_, v___x_436_);
return v___x_438_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__25(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__24, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__24_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__24);
v___x_440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
return v___x_440_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__27(void){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_443_ = lean_box(0);
v___x_444_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__26));
v___x_445_ = l_Lean_Expr_const___override(v___x_444_, v___x_443_);
return v___x_445_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__28(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__27, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__27_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__27);
v___x_447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
return v___x_447_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__29(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_448_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__5);
v___x_449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
return v___x_449_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__30(void){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_450_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__8);
v___x_451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_451_, 0, v___x_450_);
return v___x_451_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__31(void){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__11);
v___x_453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(lean_object* v_x_454_){
_start:
{
if (lean_obj_tag(v_x_454_) == 1)
{
lean_object* v_pre_455_; 
v_pre_455_ = lean_ctor_get(v_x_454_, 0);
if (lean_obj_tag(v_pre_455_) == 0)
{
lean_object* v_str_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v_str_456_ = lean_ctor_get(v_x_454_, 1);
v___x_457_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9));
v___x_458_ = lean_string_dec_eq(v_str_456_, v___x_457_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_459_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6));
v___x_460_ = lean_string_dec_eq(v_str_456_, v___x_459_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3));
v___x_462_ = lean_string_dec_eq(v_str_456_, v___x_461_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_463_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0));
v___x_464_ = lean_string_dec_eq(v_str_456_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1));
v___x_466_ = lean_string_dec_eq(v_str_456_, v___x_465_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_467_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2));
v___x_468_ = lean_string_dec_eq(v_str_456_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; uint8_t v___x_470_; 
v___x_469_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3));
v___x_470_ = lean_string_dec_eq(v_str_456_, v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4));
v___x_472_ = lean_string_dec_eq(v_str_456_, v___x_471_);
if (v___x_472_ == 0)
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__5));
v___x_474_ = lean_string_dec_eq(v_str_456_, v___x_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6));
v___x_476_ = lean_string_dec_eq(v_str_456_, v___x_475_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; 
v___x_477_ = lean_box(0);
return v___x_477_;
}
else
{
lean_object* v___x_478_; 
v___x_478_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__9, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__9_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__9);
return v___x_478_;
}
}
else
{
lean_object* v___x_479_; 
v___x_479_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__13, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__13);
return v___x_479_;
}
}
else
{
lean_object* v___x_480_; 
v___x_480_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__16, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__16_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__16);
return v___x_480_;
}
}
else
{
lean_object* v___x_481_; 
v___x_481_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__19, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__19_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__19);
return v___x_481_;
}
}
else
{
lean_object* v___x_482_; 
v___x_482_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__22, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__22_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__22);
return v___x_482_;
}
}
else
{
lean_object* v___x_483_; 
v___x_483_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__25, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__25_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__25);
return v___x_483_;
}
}
else
{
lean_object* v___x_484_; 
v___x_484_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__28, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__28_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__28);
return v___x_484_;
}
}
else
{
lean_object* v___x_485_; 
v___x_485_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__29, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__29_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__29);
return v___x_485_;
}
}
else
{
lean_object* v___x_486_; 
v___x_486_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__30, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__30_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__30);
return v___x_486_;
}
}
else
{
lean_object* v___x_487_; 
v___x_487_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__31, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__31_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__31);
return v___x_487_;
}
}
else
{
lean_object* v___x_488_; 
v___x_488_ = lean_box(0);
return v___x_488_;
}
}
else
{
lean_object* v___x_489_; 
v___x_489_ = lean_box(0);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___boxed(lean_object* v_x_490_){
_start:
{
lean_object* v_res_491_; 
v_res_491_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_x_490_);
lean_dec(v_x_490_);
return v_res_491_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_492_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg(){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___boxed(lean_object* v___dummy_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg();
return v_res_498_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0(void){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg();
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2(lean_object* v_00_u03b2_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0);
return v___x_501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0(lean_object* v_k_502_, lean_object* v_b_503_, lean_object* v_c_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v___x_510_; 
lean_inc(v___y_508_);
lean_inc_ref(v___y_507_);
lean_inc(v___y_506_);
lean_inc_ref(v___y_505_);
v___x_510_ = lean_apply_7(v_k_502_, v_b_503_, v_c_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_510_);
lean_dec_ref(v___x_510_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed(lean_object* v_k_511_, lean_object* v_b_512_, lean_object* v_c_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_res_519_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0(v_k_511_, v_b_512_, v_c_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_);
v_res_519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_519_, 0, _res.v0);
}
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
return v_res_519_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(lean_object* v_type_520_, lean_object* v_k_521_, uint8_t v_cleanupAnnotations_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
lean_object* v___f_528_; uint8_t v___x_529_; lean_object* v___x_530_; lean_object* v___y_531_; uint8_t v___y_532_; 
v___f_528_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_528_, 0, v_k_521_);
v___x_529_ = 0;
v___x_530_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_529_, v___x_530_, v_type_520_, v___f_528_, v_cleanupAnnotations_522_, v___x_529_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v___y_531_ = _res.v0;
v___y_532_ = _res.v1;
}
if (v___y_532_ == 0)
{
uint8_t v_tag_533_; 
v_tag_533_ = 0;
struct lean_results_1 _res = {v___y_531_, v_tag_533_};
return _res;
}
else
{
uint8_t v_tag_534_; 
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_531_, v_tag_534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___boxed(lean_object* v_type_535_, lean_object* v_k_536_, lean_object* v_cleanupAnnotations_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_543_; lean_object* v_res_544_; 
v_cleanupAnnotations_boxed_543_ = lean_unbox(v_cleanupAnnotations_537_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_535_, v_k_536_, v_cleanupAnnotations_boxed_543_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3(lean_object* v_00_u03b1_545_, lean_object* v_type_546_, lean_object* v_k_547_, uint8_t v_cleanupAnnotations_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_546_, v_k_547_, v_cleanupAnnotations_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___boxed(lean_object* v_00_u03b1_556_, lean_object* v_type_557_, lean_object* v_k_558_, lean_object* v_cleanupAnnotations_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_565_; lean_object* v_res_566_; 
v_cleanupAnnotations_boxed_565_ = lean_unbox(v_cleanupAnnotations_559_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3(v_00_u03b1_556_, v_type_557_, v_k_558_, v_cleanupAnnotations_boxed_565_, v___y_560_, v___y_561_, v___y_562_, v___y_563_);
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
return v_res_566_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(lean_object* v_a_570_, lean_object* v_b_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
lean_object* v_array_577_; lean_object* v_start_578_; lean_object* v_stop_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_610_; 
v_array_577_ = lean_ctor_get(v_a_570_, 0);
v_start_578_ = lean_ctor_get(v_a_570_, 1);
v_stop_579_ = lean_ctor_get(v_a_570_, 2);
v_isSharedCheck_610_ = !lean_is_exclusive(v_a_570_);
if (v_isSharedCheck_610_ == 0)
{
v___x_581_ = v_a_570_;
v_isShared_582_ = v_isSharedCheck_610_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_stop_579_);
lean_inc(v_start_578_);
lean_inc(v_array_577_);
lean_dec(v_a_570_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_610_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
uint8_t v___x_583_; 
v___x_583_ = lean_nat_dec_lt(v_start_578_, v_stop_579_);
if (v___x_583_ == 0)
{
uint8_t v_tag_584_; 
lean_del_object(v___x_581_);
lean_dec(v_stop_579_);
lean_dec(v_start_578_);
lean_dec_ref(v_array_577_);
v_tag_584_ = 0;
struct lean_results_1 _res = {v_b_571_, v_tag_584_};
return _res;
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
lean_dec_ref(v_b_571_);
v___x_585_ = lean_box(0);
v___x_586_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0));
v___x_587_ = lean_unsigned_to_nat(1u);
v___x_588_ = lean_nat_add(v_start_578_, v___x_587_);
lean_inc_ref(v_array_577_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v___x_588_);
v___x_590_ = v___x_581_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_array_577_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_609_, 2, v_stop_579_);
v___x_590_ = v_reuseFailAlloc_609_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___y_593_; uint8_t v___y_594_; 
v___x_591_ = lean_array_fget(v_array_577_, v_start_578_);
lean_dec(v_start_578_);
lean_dec_ref(v_array_577_);
v___x_592_ = l_Lean_Expr_fvarId_x21(v___x_591_);
lean_dec(v___x_591_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_592_, v___y_572_, v___y_574_, v___y_575_);
v___y_593_ = _res.v0;
v___y_594_ = _res.v1;
}
if (v___y_594_ == 0)
{
lean_object* v___y_595_; uint8_t v___y_596_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v___y_593_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
v___y_595_ = _res.v0;
v___y_596_ = _res.v1;
}
if (v___y_596_ == 0)
{
lean_object* v___y_597_; uint8_t v___y_598_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v___y_595_, v___y_574_, v___y_575_);
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
lean_dec(v___y_595_);
if (v___y_598_ == 0)
{
uint8_t v___x_599_; 
v___x_599_ = l_Lean_Expr_isErased(v___y_597_);
lean_dec(v___y_597_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v_tag_603_; 
lean_dec_ref(v___x_590_);
v___x_600_ = lean_box(v___x_583_);
v___x_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
v___x_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
lean_ctor_set(v___x_602_, 1, v___x_585_);
v_tag_603_ = 0;
struct lean_results_1 _res = {v___x_602_, v_tag_603_};
return _res;
}
else
{
v_a_570_ = v___x_590_;
v_b_571_ = v___x_586_;
goto _start;
}
}
else
{
uint8_t v_tag_606_; 
lean_dec_ref(v___x_590_);
v_tag_606_ = 1;
struct lean_results_1 _res = {v___y_597_, v_tag_606_};
return _res;
}
}
else
{
uint8_t v_tag_607_; 
lean_dec_ref(v___x_590_);
v_tag_607_ = 1;
struct lean_results_1 _res = {v___y_595_, v_tag_607_};
return _res;
}
}
else
{
uint8_t v_tag_608_; 
lean_dec_ref(v___x_590_);
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_593_, v_tag_608_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___boxed(lean_object* v_a_611_, lean_object* v_b_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_res_618_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(v_a_611_, v_b_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
return v_res_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0(lean_object* v_numParams_619_, lean_object* v_params_620_, lean_object* v_x_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_lower_628_; lean_object* v_upper_629_; lean_object* v___x_641_; lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_641_ = lean_unsigned_to_nat(0u);
v___x_642_ = lean_array_get_size(v_params_620_);
v___x_643_ = lean_nat_dec_le(v_numParams_619_, v___x_641_);
if (v___x_643_ == 0)
{
v_lower_628_ = v_numParams_619_;
v_upper_629_ = v___x_642_;
goto v___jp_627_;
}
else
{
lean_dec(v_numParams_619_);
v_lower_628_ = v___x_641_;
v_upper_629_ = v___x_642_;
goto v___jp_627_;
}
v___jp_627_:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___y_632_; uint8_t v___y_633_; 
v___x_630_ = l_Array_toSubarray___redArg(v_params_620_, v_lower_628_, v_upper_629_);
v___x_631_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(v___x_630_, v___x_631_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_object* v_fst_634_; 
v_fst_634_ = lean_ctor_get(v___y_632_, 0);
lean_inc(v_fst_634_);
lean_dec(v___y_632_);
if (!lean_is_scalar(v_fst_634_))
{
lean_object* v_val_638_; uint8_t v_tag_639_; 
v_val_638_ = lean_ctor_get(v_fst_634_, 0);
lean_inc(v_val_638_);
lean_dec_ref_known(v_fst_634_, 1);
v_tag_639_ = 0;
struct lean_results_1 _res = {v_val_638_, v_tag_639_};
return _res;
}
else
{
uint8_t v___x_635_; uint8_t v_tag_636_; lean_object* v___x_637_; 
v___x_635_ = 0;
v_tag_636_ = 0;
v___x_637_ = lean_box(v___x_635_);
struct lean_results_1 _res = {v___x_637_, v_tag_636_};
return _res;
}
}
else
{
uint8_t v_tag_640_; 
v_tag_640_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_640_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0___boxed(lean_object* v_numParams_644_, lean_object* v_params_645_, lean_object* v_x_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0(v_numParams_644_, v_params_645_, v_x_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec_ref(v_x_646_);
return v_res_652_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg();
return v_res_658_;
}
}
static uint64_t _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1(void){
_start:
{
lean_object* v___x_665_; uint64_t v___x_666_; 
v___x_665_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0));
v___x_666_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_665_);
return v___x_666_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2(void){
_start:
{
uint64_t v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_667_ = lean_uint64_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1);
v___x_668_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0));
v___x_669_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_669_, 0, v___x_668_);
lean_ctor_set_uint64(v___x_669_, sizeof(void*)*1, v___x_667_);
return v___x_669_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
return v___x_671_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4(void){
_start:
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_672_ = lean_unsigned_to_nat(32u);
v___x_673_ = lean_mk_empty_array_with_capacity(v___x_672_);
v___x_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
return v___x_674_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5(void){
_start:
{
size_t v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_675_ = ((size_t)5ULL);
v___x_676_ = lean_unsigned_to_nat(0u);
v___x_677_ = lean_unsigned_to_nat(32u);
v___x_678_ = lean_mk_empty_array_with_capacity(v___x_677_);
v___x_679_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4);
v___x_680_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_680_, 0, v___x_679_);
lean_ctor_set(v___x_680_, 1, v___x_678_);
lean_ctor_set(v___x_680_, 2, v___x_676_);
lean_ctor_set(v___x_680_, 3, v___x_676_);
lean_ctor_set_usize(v___x_680_, 4, v___x_675_);
return v___x_680_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6(void){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_681_ = lean_box(1);
v___x_682_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5);
v___x_683_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
lean_ctor_set(v___x_684_, 1, v___x_682_);
lean_ctor_set(v___x_684_, 2, v___x_681_);
return v___x_684_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8(void){
_start:
{
uint8_t v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_687_ = 1;
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_box(0);
v___x_690_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7));
v___x_691_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6);
v___x_692_ = lean_box(1);
v___x_693_ = 0;
v___x_694_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2);
v___x_695_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_695_, 0, v___x_694_);
lean_ctor_set(v___x_695_, 1, v___x_692_);
lean_ctor_set(v___x_695_, 2, v___x_691_);
lean_ctor_set(v___x_695_, 3, v___x_690_);
lean_ctor_set(v___x_695_, 4, v___x_689_);
lean_ctor_set(v___x_695_, 5, v___x_688_);
lean_ctor_set(v___x_695_, 6, v___x_689_);
lean_ctor_set_uint8(v___x_695_, sizeof(void*)*7, v___x_693_);
lean_ctor_set_uint8(v___x_695_, sizeof(void*)*7 + 1, v___x_693_);
lean_ctor_set_uint8(v___x_695_, sizeof(void*)*7 + 2, v___x_693_);
lean_ctor_set_uint8(v___x_695_, sizeof(void*)*7 + 3, v___x_687_);
return v___x_695_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_697_ = lean_unsigned_to_nat(0u);
v___x_698_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
lean_ctor_set(v___x_698_, 2, v___x_697_);
lean_ctor_set(v___x_698_, 3, v___x_697_);
lean_ctor_set(v___x_698_, 4, v___x_696_);
lean_ctor_set(v___x_698_, 5, v___x_696_);
lean_ctor_set(v___x_698_, 6, v___x_696_);
lean_ctor_set(v___x_698_, 7, v___x_696_);
lean_ctor_set(v___x_698_, 8, v___x_696_);
lean_ctor_set(v___x_698_, 9, v___x_696_);
lean_ctor_set(v___x_698_, 10, v___x_696_);
return v___x_698_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10(void){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg();
return v___x_699_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11(void){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_700_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v___x_700_);
return v___x_701_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12(void){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_702_ = lean_unsigned_to_nat(0u);
v___x_703_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_704_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
lean_ctor_set(v___x_704_, 1, v___x_703_);
lean_ctor_set(v___x_704_, 2, v___x_702_);
return v___x_704_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13(void){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0);
v___x_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
lean_ctor_set(v___x_706_, 1, v___x_705_);
return v___x_706_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14(void){
_start:
{
lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_707_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0);
v___x_708_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13);
v___x_709_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12);
v___x_710_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11);
v___x_711_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_712_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
v___x_713_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v___x_711_);
lean_ctor_set(v___x_713_, 2, v___x_710_);
lean_ctor_set(v___x_713_, 3, v___x_711_);
lean_ctor_set(v___x_713_, 4, v___x_711_);
lean_ctor_set(v___x_713_, 5, v___x_711_);
lean_ctor_set(v___x_713_, 6, v___x_709_);
lean_ctor_set(v___x_713_, 7, v___x_708_);
lean_ctor_set(v___x_713_, 8, v___x_707_);
return v___x_713_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15(void){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_714_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_715_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
lean_ctor_set(v___x_715_, 2, v___x_714_);
lean_ctor_set(v___x_715_, 3, v___x_714_);
lean_ctor_set(v___x_715_, 4, v___x_714_);
return v___x_715_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16(void){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_716_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15);
v___x_717_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5);
v___x_718_ = lean_box(1);
v___x_719_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14);
v___x_720_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9);
v___x_721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_721_, 0, v___x_720_);
lean_ctor_set(v___x_721_, 1, v___x_719_);
lean_ctor_set(v___x_721_, 2, v___x_718_);
lean_ctor_set(v___x_721_, 3, v___x_717_);
lean_ctor_set(v___x_721_, 4, v___x_716_);
return v___x_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField(lean_object* v_ctorInfo_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v_toConstantVal_726_; lean_object* v_numParams_727_; lean_object* v_type_728_; lean_object* v___f_729_; uint8_t v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___y_734_; uint8_t v___y_735_; 
v_toConstantVal_726_ = lean_ctor_get(v_ctorInfo_722_, 0);
lean_inc_ref(v_toConstantVal_726_);
v_numParams_727_ = lean_ctor_get(v_ctorInfo_722_, 3);
lean_inc(v_numParams_727_);
lean_dec_ref(v_ctorInfo_722_);
v_type_728_ = lean_ctor_get(v_toConstantVal_726_, 2);
lean_inc_ref(v_type_728_);
lean_dec_ref(v_toConstantVal_726_);
v___f_729_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0___boxed), 8, 1);
lean_closure_set(v___f_729_, 0, v_numParams_727_);
v___x_730_ = 0;
v___x_731_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8);
v___x_732_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16);
v___x_733_ = lean_st_mk_ref(v___x_732_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_728_, v___f_729_, v___x_730_, v___x_731_, v___x_733_, v_a_723_, v_a_724_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
lean_object* v___x_736_; uint8_t v_tag_737_; 
v___x_736_ = lean_st_ref_get(v___x_733_);
lean_dec(v___x_733_);
lean_dec(v___x_736_);
v_tag_737_ = 0;
struct lean_results_1 _res = {v___y_734_, v_tag_737_};
return _res;
}
else
{
lean_dec(v___x_733_);
struct lean_results_1 _res = {v___y_734_, v___y_735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___boxed(lean_object* v_ctorInfo_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_){
_start:
{
lean_object* v_res_742_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField(v_ctorInfo_738_, v_a_739_, v_a_740_);
v_res_742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_742_, 0, _res.v0);
}
lean_dec(v_a_740_);
lean_dec_ref(v_a_739_);
return v_res_742_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0(lean_object* v_inst_743_, lean_object* v_R_744_, lean_object* v_a_745_, lean_object* v_b_746_, lean_object* v_c_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(v_a_745_, v_b_746_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___boxed(lean_object* v_inst_755_, lean_object* v_R_756_, lean_object* v_a_757_, lean_object* v_b_758_, lean_object* v_c_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0(v_inst_755_, v_R_756_, v_a_757_, v_b_758_, v_c_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
v_res_765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_765_, 0, _res.v0);
}
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec(v___y_761_);
lean_dec_ref(v___y_760_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1(lean_object* v_00_u03b2_766_){
_start:
{
lean_object* v___x_767_; 
v___x_767_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg(){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg___boxed(lean_object* v___dummy_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg();
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1(lean_object* v_00_u03b2_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
return v___x_773_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(lean_object* v_msg_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
lean_object* v___f_779_; lean_object* v___x_1191__overap_780_; lean_object* v___x_781_; 
v___f_779_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0));
v___x_1191__overap_780_ = lean_panic_fn_borrowed(v___f_779_, v_msg_775_);
lean_inc(v___y_777_);
lean_inc_ref(v___y_776_);
v___x_781_ = lean_apply_3(v___x_1191__overap_780_, v___y_776_, v___y_777_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_781_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_781_);
lean_dec_ref(v___x_781_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___boxed(lean_object* v_msg_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
lean_object* v_res_786_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(v_msg_782_, v___y_783_, v___y_784_);
v_res_786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_786_, 0, _res.v0);
}
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
return v_res_786_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_790_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_791_ = lean_unsigned_to_nat(58u);
v___x_792_ = lean_unsigned_to_nat(105u);
v___x_793_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__1));
v___x_794_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_795_ = l_mkPanicMessageWithDecl(v___x_794_, v___x_793_, v___x_792_, v___x_791_, v___x_790_);
return v___x_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(lean_object* v___x_796_, lean_object* v_as_x27_797_, lean_object* v_b_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
if (!lean_is_scalar(v_as_x27_797_))
{
lean_object* v_head_803_; lean_object* v_tail_804_; lean_object* v___y_806_; lean_object* v___y_807_; uint8_t v___x_814_; lean_object* v___x_815_; 
v_head_803_ = lean_ctor_get(v_as_x27_797_, 0);
v_tail_804_ = lean_ctor_get(v_as_x27_797_, 1);
v___x_814_ = 0;
v___x_815_ = l_Lean_Environment_find_x3f(v___x_796_, v_head_803_, v___x_814_);
if (lean_obj_tag(v___x_815_) == 1)
{
lean_object* v_val_816_; 
v_val_816_ = lean_ctor_get(v___x_815_, 0);
lean_inc(v_val_816_);
lean_dec_ref_known(v___x_815_, 1);
if (lean_obj_tag(v_val_816_) == 6)
{
lean_object* v_val_817_; lean_object* v___y_818_; uint8_t v___y_819_; 
v_val_817_ = lean_ctor_get(v_val_816_, 0);
lean_inc_ref(v_val_817_);
lean_dec_ref_known(v_val_816_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField(v_val_817_, v___y_799_, v___y_800_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
uint8_t v___x_820_; 
v___x_820_ = lean_unbox(v___y_818_);
lean_dec(v___y_818_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = lean_unsigned_to_nat(1u);
v___x_822_ = lean_nat_add(v_b_798_, v___x_821_);
lean_dec(v_b_798_);
v_as_x27_797_ = v_tail_804_;
v_b_798_ = v___x_822_;
goto _start;
}
else
{
v_as_x27_797_ = v_tail_804_;
goto _start;
}
}
else
{
uint8_t v_tag_827_; 
lean_dec(v_b_798_);
v_tag_827_ = 1;
struct lean_results_1 _res = {v___y_818_, v_tag_827_};
return _res;
}
}
else
{
lean_dec(v_val_816_);
v___y_806_ = v___y_799_;
v___y_807_ = v___y_800_;
goto v___jp_805_;
}
}
else
{
lean_dec(v___x_815_);
v___y_806_ = v___y_799_;
v___y_807_ = v___y_800_;
goto v___jp_805_;
}
v___jp_805_:
{
lean_object* v___x_808_; lean_object* v___y_809_; uint8_t v___y_810_; 
v___x_808_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(v___x_808_, v___y_806_, v___y_807_);
v___y_809_ = _res.v0;
v___y_810_ = _res.v1;
}
if (v___y_810_ == 0)
{
lean_dec(v___y_809_);
v_as_x27_797_ = v_tail_804_;
goto _start;
}
else
{
uint8_t v_tag_813_; 
lean_dec(v_b_798_);
v_tag_813_ = 1;
struct lean_results_1 _res = {v___y_809_, v_tag_813_};
return _res;
}
}
}
else
{
uint8_t v_tag_802_; 
v_tag_802_ = 0;
struct lean_results_1 _res = {v_b_798_, v_tag_802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___boxed(lean_object* v___x_828_, lean_object* v_as_x27_829_, lean_object* v_b_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(v___x_828_, v_as_x27_829_, v_b_830_, v___y_831_, v___y_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v_as_x27_829_);
lean_dec_ref(v___x_828_);
return v_res_834_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2(void){
_start:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = lean_box(0);
v___x_839_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__1));
v___x_840_ = l_Lean_Expr_const___override(v___x_839_, v___x_838_);
return v___x_840_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(lean_object* v_name_841_, lean_object* v_a_842_, lean_object* v_a_843_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_name_841_);
if (lean_obj_tag(v___x_848_) == 1)
{
lean_object* v_val_849_; uint8_t v_tag_850_; 
v_val_849_ = lean_ctor_get(v___x_848_, 0);
lean_inc(v_val_849_);
lean_dec_ref_known(v___x_848_, 1);
v_tag_850_ = 0;
struct lean_results_1 _res = {v_val_849_, v_tag_850_};
return _res;
}
else
{
lean_object* v___x_851_; lean_object* v_env_852_; uint8_t v___x_853_; lean_object* v___x_854_; 
lean_dec(v___x_848_);
v___x_851_ = lean_st_ref_get(v_a_843_);
v_env_852_ = lean_ctor_get(v___x_851_, 0);
lean_inc_ref(v_env_852_);
lean_dec(v___x_851_);
v___x_853_ = 0;
v___x_854_ = l_Lean_Environment_find_x3f(v_env_852_, v_name_841_, v___x_853_);
if (lean_obj_tag(v___x_854_) == 1)
{
lean_object* v_val_855_; 
v_val_855_ = lean_ctor_get(v___x_854_, 0);
lean_inc(v_val_855_);
lean_dec_ref_known(v___x_854_, 1);
if (lean_obj_tag(v_val_855_) == 5)
{
lean_object* v_val_856_; lean_object* v_ctors_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___y_860_; uint8_t v___y_861_; 
v_val_856_ = lean_ctor_get(v_val_855_, 0);
lean_inc_ref(v_val_856_);
lean_dec_ref_known(v_val_855_, 1);
v_ctors_857_ = lean_ctor_get(v_val_856_, 4);
lean_inc(v_ctors_857_);
lean_dec_ref(v_val_856_);
v___x_858_ = l_List_lengthTR___redArg(v_ctors_857_);
v___x_859_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(v_env_852_, v_ctors_857_, v___x_859_, v_a_842_, v_a_843_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
lean_dec(v_ctors_857_);
lean_dec_ref(v_env_852_);
if (v___y_861_ == 0)
{
uint8_t v___x_862_; 
v___x_862_ = lean_nat_dec_eq(v___y_860_, v___x_858_);
if (v___x_862_ == 0)
{
uint8_t v___x_863_; 
lean_dec(v___x_858_);
v___x_863_ = lean_nat_dec_eq(v___y_860_, v___x_859_);
lean_dec(v___y_860_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; uint8_t v_tag_865_; 
v___x_864_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_865_ = 0;
struct lean_results_1 _res = {v___x_864_, v_tag_865_};
return _res;
}
else
{
lean_object* v___x_866_; uint8_t v_tag_867_; 
v___x_866_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2);
v_tag_867_ = 0;
struct lean_results_1 _res = {v___x_866_, v_tag_867_};
return _res;
}
}
else
{
lean_object* v___x_868_; uint8_t v_tag_869_; 
lean_dec(v___y_860_);
v___x_868_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum(v___x_858_);
lean_dec(v___x_858_);
v_tag_869_ = 0;
struct lean_results_1 _res = {v___x_868_, v_tag_869_};
return _res;
}
}
else
{
uint8_t v_tag_870_; 
lean_dec(v___x_858_);
v_tag_870_ = 1;
struct lean_results_1 _res = {v___y_860_, v_tag_870_};
return _res;
}
}
else
{
lean_dec(v_val_855_);
lean_dec_ref(v_env_852_);
goto v___jp_845_;
}
}
else
{
lean_dec(v___x_854_);
lean_dec_ref(v_env_852_);
goto v___jp_845_;
}
}
v___jp_845_:
{
lean_object* v___x_846_; uint8_t v_tag_847_; 
v___x_846_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_847_ = 0;
struct lean_results_1 _res = {v___x_846_, v_tag_847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___boxed(lean_object* v_name_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v_res_875_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(v_name_871_, v_a_872_, v_a_873_);
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
lean_dec(v_a_873_);
lean_dec_ref(v_a_872_);
lean_dec(v_name_871_);
return v_res_875_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1(lean_object* v___x_876_, lean_object* v_as_877_, lean_object* v_as_x27_878_, lean_object* v_b_879_, lean_object* v_a_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(v___x_876_, v_as_x27_878_, v_b_879_, v___y_881_, v___y_882_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___boxed(lean_object* v___x_886_, lean_object* v_as_887_, lean_object* v_as_x27_888_, lean_object* v_b_889_, lean_object* v_a_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
lean_object* v_res_894_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1(v___x_886_, v_as_887_, v_as_x27_888_, v_b_889_, v_a_890_, v___y_891_, v___y_892_);
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec(v_as_x27_888_);
lean_dec(v_as_887_);
lean_dec_ref(v___x_886_);
return v_res_894_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_setImpureType___closed__0(void){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_896_, 0, v___x_895_);
return v___x_896_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_setImpureType___closed__1(void){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_897_ = lean_obj_once(&l_Lean_Compiler_LCNF_setImpureType___closed__0, &l_Lean_Compiler_LCNF_setImpureType___closed__0_once, _init_l_Lean_Compiler_LCNF_setImpureType___closed__0);
v___x_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
return v___x_898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setImpureType(lean_object* v_name_899_, lean_object* v_a_900_, lean_object* v_a_901_){
_start:
{
lean_object* v___x_903_; 
v___x_903_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_name_899_);
if (!lean_is_scalar(v___x_903_))
{
lean_object* v___x_940_; uint8_t v_tag_941_; 
lean_dec_ref_known(v___x_903_, 1);
lean_dec(v_name_899_);
v___x_940_ = lean_box(0);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
else
{
uint8_t v___x_904_; lean_object* v___x_905_; lean_object* v_env_906_; lean_object* v___x_907_; lean_object* v_toEnvExtension_908_; lean_object* v_asyncMode_909_; uint8_t v___x_910_; lean_object* v___x_911_; 
v___x_904_ = 0;
v___x_905_ = lean_st_ref_get(v_a_901_);
v_env_906_ = lean_ctor_get(v___x_905_, 0);
lean_inc_ref(v_env_906_);
lean_dec(v___x_905_);
v___x_907_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt;
v_toEnvExtension_908_ = lean_ctor_get(v___x_907_, 0);
v_asyncMode_909_ = lean_ctor_get(v_toEnvExtension_908_, 2);
v___x_910_ = 0;
lean_inc(v_name_899_);
v___x_911_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_907_, v_env_906_, v_name_899_, v_asyncMode_909_, v___x_910_);
lean_dec_ref(v_env_906_);
if (!lean_is_scalar(v___x_911_))
{
lean_object* v___x_938_; uint8_t v_tag_939_; 
lean_dec_ref_known(v___x_911_, 1);
lean_dec(v_name_899_);
v___x_938_ = lean_box(0);
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_938_, v_tag_939_};
return _res;
}
else
{
lean_object* v___y_912_; uint8_t v___y_913_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(v_name_899_, v_a_900_, v_a_901_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
if (v___y_913_ == 0)
{
lean_object* v___x_914_; lean_object* v_env_915_; lean_object* v_nextMacroScope_916_; lean_object* v_ngen_917_; lean_object* v_auxDeclNGen_918_; lean_object* v_traceState_919_; lean_object* v_recordedDeps_920_; lean_object* v_messages_921_; lean_object* v_infoState_922_; lean_object* v_snapshotTasks_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_935_; 
v___x_914_ = lean_st_ref_take(v_a_901_);
v_env_915_ = lean_ctor_get(v___x_914_, 0);
v_nextMacroScope_916_ = lean_ctor_get(v___x_914_, 1);
v_ngen_917_ = lean_ctor_get(v___x_914_, 2);
v_auxDeclNGen_918_ = lean_ctor_get(v___x_914_, 3);
v_traceState_919_ = lean_ctor_get(v___x_914_, 4);
v_recordedDeps_920_ = lean_ctor_get(v___x_914_, 6);
v_messages_921_ = lean_ctor_get(v___x_914_, 7);
v_infoState_922_ = lean_ctor_get(v___x_914_, 8);
v_snapshotTasks_923_ = lean_ctor_get(v___x_914_, 9);
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_935_ == 0)
{
lean_object* v_unused_936_; 
v_unused_936_ = lean_ctor_get(v___x_914_, 5);
lean_dec(v_unused_936_);
v___x_925_ = v___x_914_;
v_isShared_926_ = v_isSharedCheck_935_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_snapshotTasks_923_);
lean_inc(v_infoState_922_);
lean_inc(v_messages_921_);
lean_inc(v_recordedDeps_920_);
lean_inc(v_traceState_919_);
lean_inc(v_auxDeclNGen_918_);
lean_inc(v_ngen_917_);
lean_inc(v_nextMacroScope_916_);
lean_inc(v_env_915_);
lean_dec(v___x_914_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_935_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_927_ = lean_box(0);
v___x_928_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_907_, v_env_915_, v_name_899_, v___y_912_, v___x_904_);
v___x_929_ = lean_obj_once(&l_Lean_Compiler_LCNF_setImpureType___closed__1, &l_Lean_Compiler_LCNF_setImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_setImpureType___closed__1);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 5, v___x_929_);
lean_ctor_set(v___x_925_, 0, v___x_928_);
v___x_931_ = v___x_925_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_nextMacroScope_916_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_ngen_917_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v_auxDeclNGen_918_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_traceState_919_);
lean_ctor_set(v_reuseFailAlloc_934_, 5, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_934_, 6, v_recordedDeps_920_);
lean_ctor_set(v_reuseFailAlloc_934_, 7, v_messages_921_);
lean_ctor_set(v_reuseFailAlloc_934_, 8, v_infoState_922_);
lean_ctor_set(v_reuseFailAlloc_934_, 9, v_snapshotTasks_923_);
v___x_931_ = v_reuseFailAlloc_934_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_932_; uint8_t v_tag_933_; 
v___x_932_ = lean_st_ref_put(v_a_901_, v___x_931_);
v_tag_933_ = 0;
struct lean_results_1 _res = {v___x_927_, v_tag_933_};
return _res;
}
}
}
else
{
uint8_t v_tag_937_; 
lean_dec(v_name_899_);
v_tag_937_ = 1;
struct lean_results_1 _res = {v___y_912_, v_tag_937_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setImpureType___boxed(lean_object* v_name_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v_res_946_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setImpureType(v_name_942_, v_a_943_, v_a_944_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
return v_res_946_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_948_, 0, v___x_947_);
return v___x_948_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_949_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0);
v___x_950_ = lean_unsigned_to_nat(0u);
v___x_951_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_951_, 0, v___x_950_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
lean_ctor_set(v___x_951_, 2, v___x_950_);
lean_ctor_set(v___x_951_, 3, v___x_950_);
lean_ctor_set(v___x_951_, 4, v___x_949_);
lean_ctor_set(v___x_951_, 5, v___x_949_);
lean_ctor_set(v___x_951_, 6, v___x_949_);
lean_ctor_set(v___x_951_, 7, v___x_949_);
lean_ctor_set(v___x_951_, 8, v___x_949_);
lean_ctor_set(v___x_951_, 9, v___x_949_);
lean_ctor_set(v___x_951_, 10, v___x_949_);
return v___x_951_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_952_ = lean_box(1);
v___x_953_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5);
v___x_954_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0);
v___x_955_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_955_, 0, v___x_954_);
lean_ctor_set(v___x_955_, 1, v___x_953_);
lean_ctor_set(v___x_955_, 2, v___x_952_);
return v___x_955_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(lean_object* v_msgData_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v___x_960_; lean_object* v_toCold_961_; lean_object* v_env_962_; lean_object* v_options_963_; uint8_t v___x_964_; lean_object* v_env_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; uint8_t v_tag_970_; 
v___x_960_ = lean_st_ref_get(v___y_958_);
v_toCold_961_ = lean_ctor_get(v___y_957_, 0);
v_env_962_ = lean_ctor_get(v___x_960_, 0);
lean_inc_ref(v_env_962_);
lean_dec(v___x_960_);
v_options_963_ = lean_ctor_get(v_toCold_961_, 2);
v___x_964_ = 0;
v_env_965_ = l_Lean_Environment_setRecordingDeps(v_env_962_, v___x_964_);
v___x_966_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1);
v___x_967_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2);
lean_inc_ref(v_options_963_);
v___x_968_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_968_, 0, v_env_965_);
lean_ctor_set(v___x_968_, 1, v___x_966_);
lean_ctor_set(v___x_968_, 2, v___x_967_);
lean_ctor_set(v___x_968_, 3, v_options_963_);
v___x_969_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v_msgData_956_);
v_tag_970_ = 0;
struct lean_results_1 _res = {v___x_969_, v_tag_970_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___boxed(lean_object* v_msgData_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
lean_object* v_res_975_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(v_msgData_971_, v___y_972_, v___y_973_);
v_res_975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_975_, 0, _res.v0);
}
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
return v_res_975_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(lean_object* v_msg_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
lean_object* v_ref_980_; lean_object* v___y_981_; uint8_t v___y_982_; lean_object* v___x_983_; uint8_t v_tag_984_; 
v_ref_980_ = lean_ctor_get(v___y_977_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(v_msg_976_, v___y_977_, v___y_978_);
v___y_981_ = _res.v0;
v___y_982_ = _res.v1;
}
lean_inc(v_ref_980_);
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v_ref_980_);
lean_ctor_set(v___x_983_, 1, v___y_981_);
v_tag_984_ = 1;
struct lean_results_1 _res = {v___x_983_, v_tag_984_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg___boxed(lean_object* v_msg_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
lean_object* v_res_989_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v_msg_985_, v___y_986_, v___y_987_);
v_res_989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_989_, 0, _res.v0);
}
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
return v_res_989_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1(void){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_991_ = ((lean_object*)(l_Lean_Compiler_LCNF_nameToImpureType___closed__0));
v___x_992_ = l_Lean_stringToMessageData(v___x_991_);
return v___x_992_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__3(void){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = ((lean_object*)(l_Lean_Compiler_LCNF_nameToImpureType___closed__2));
v___x_995_ = l_Lean_stringToMessageData(v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_nameToImpureType(lean_object* v_name_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_name_996_);
if (lean_obj_tag(v___x_1003_) == 1)
{
lean_object* v_val_1004_; uint8_t v_tag_1005_; 
lean_dec(v_name_996_);
v_val_1004_ = lean_ctor_get(v___x_1003_, 0);
lean_inc(v_val_1004_);
lean_dec_ref_known(v___x_1003_, 1);
v_tag_1005_ = 0;
struct lean_results_1 _res = {v_val_1004_, v_tag_1005_};
return _res;
}
else
{
lean_object* v___x_1006_; lean_object* v_env_1007_; uint8_t v___x_1008_; lean_object* v___x_1009_; 
lean_dec(v___x_1003_);
v___x_1006_ = lean_st_ref_get(v_a_998_);
v_env_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc_ref(v_env_1007_);
lean_dec(v___x_1006_);
v___x_1008_ = 0;
v___x_1009_ = l_Lean_Environment_find_x3f(v_env_1007_, v_name_996_, v___x_1008_);
lean_dec_ref(v_env_1007_);
if (lean_obj_tag(v___x_1009_) == 1)
{
lean_object* v_val_1010_; 
v_val_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_val_1010_);
lean_dec_ref_known(v___x_1009_, 1);
if (lean_obj_tag(v_val_1010_) == 5)
{
lean_object* v___x_1011_; lean_object* v_env_1012_; lean_object* v___x_1013_; lean_object* v_toEnvExtension_1014_; lean_object* v_asyncMode_1015_; uint8_t v___x_1016_; lean_object* v___x_1017_; 
lean_dec_ref_known(v_val_1010_, 1);
v___x_1011_ = lean_st_ref_get(v_a_998_);
v_env_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc_ref(v_env_1012_);
lean_dec(v___x_1011_);
v___x_1013_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt;
v_toEnvExtension_1014_ = lean_ctor_get(v___x_1013_, 0);
v_asyncMode_1015_ = lean_ctor_get(v_toEnvExtension_1014_, 2);
v___x_1016_ = 0;
lean_inc(v_name_996_);
v___x_1017_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1013_, v_env_1012_, v_name_996_, v_asyncMode_1015_, v___x_1016_);
lean_dec_ref(v_env_1012_);
if (lean_obj_tag(v___x_1017_) == 1)
{
lean_object* v_val_1018_; uint8_t v_tag_1019_; 
lean_dec(v_name_996_);
v_val_1018_ = lean_ctor_get(v___x_1017_, 0);
lean_inc(v_val_1018_);
lean_dec_ref_known(v___x_1017_, 1);
v_tag_1019_ = 0;
struct lean_results_1 _res = {v_val_1018_, v_tag_1019_};
return _res;
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
lean_dec(v___x_1017_);
v___x_1020_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__1, &l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1);
v___x_1021_ = l_Lean_MessageData_ofName(v_name_996_);
v___x_1022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v___x_1023_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__3, &l_Lean_Compiler_LCNF_nameToImpureType___closed__3_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__3);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1022_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v___x_1024_, v_a_997_, v_a_998_);
}
}
else
{
lean_dec(v_val_1010_);
lean_dec(v_name_996_);
goto v___jp_1000_;
}
}
else
{
lean_dec(v___x_1009_);
lean_dec(v_name_996_);
goto v___jp_1000_;
}
}
v___jp_1000_:
{
lean_object* v___x_1001_; uint8_t v_tag_1002_; 
v___x_1001_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_nameToImpureType___boxed(lean_object* v_name_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_nameToImpureType(v_name_1027_, v_a_1028_, v_a_1029_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec(v_a_1029_);
lean_dec_ref(v_a_1028_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0(lean_object* v_00_u03b1_1032_, lean_object* v_msg_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v_msg_1033_, v___y_1034_, v___y_1035_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___boxed(lean_object* v_00_u03b1_1039_, lean_object* v_msg_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v_res_1044_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0(v_00_u03b1_1039_, v_msg_1040_, v___y_1041_, v___y_1042_);
v_res_1044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1044_, 0, _res.v0);
}
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
return v_res_1044_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(lean_object* v_type_1046_){
_start:
{
switch(lean_ptr_tag(v_type_1046_))
{
case 4:
{
lean_object* v_declName_1047_; 
v_declName_1047_ = lean_ctor_get(v_type_1046_, 0);
if (lean_obj_tag(v_declName_1047_) == 1)
{
lean_object* v_pre_1048_; 
v_pre_1048_ = lean_ctor_get(v_declName_1047_, 0);
if (lean_obj_tag(v_pre_1048_) == 0)
{
lean_object* v_str_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v_str_1049_ = lean_ctor_get(v_declName_1047_, 1);
v___x_1050_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___closed__0));
v___x_1051_ = lean_string_dec_eq(v_str_1049_, v___x_1050_);
return v___x_1051_;
}
else
{
uint8_t v___x_1052_; 
v___x_1052_ = 0;
return v___x_1052_;
}
}
else
{
uint8_t v___x_1053_; 
v___x_1053_ = 0;
return v___x_1053_;
}
}
case 7:
{
lean_object* v_body_1054_; 
v_body_1054_ = lean_ctor_get(v_type_1046_, 2);
v_type_1046_ = v_body_1054_;
goto _start;
}
default: 
{
uint8_t v___x_1056_; 
v___x_1056_ = 0;
return v___x_1056_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___boxed(lean_object* v_type_1057_){
_start:
{
uint8_t v_res_1058_; lean_object* v_r_1059_; 
v_res_1058_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(v_type_1057_);
lean_dec_ref(v_type_1057_);
v_r_1059_ = lean_box(v_res_1058_);
return v_r_1059_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1(lean_object* v_msg_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v___f_1064_; lean_object* v___x_611__overap_1065_; lean_object* v___x_1066_; 
v___f_1064_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0));
v___x_611__overap_1065_ = lean_panic_fn_borrowed(v___f_1064_, v_msg_1060_);
lean_inc(v___y_1062_);
lean_inc_ref(v___y_1061_);
v___x_1066_ = lean_apply_3(v___x_611__overap_1065_, v___y_1061_, v___y_1062_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1066_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1066_);
lean_dec_ref(v___x_1066_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1___boxed(lean_object* v_msg_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1(v_msg_1067_, v___y_1068_, v___y_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v_res_1071_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toImpureType___closed__2(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1075_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_1076_ = lean_unsigned_to_nat(41u);
v___x_1077_ = lean_unsigned_to_nat(143u);
v___x_1078_ = ((lean_object*)(l_Lean_Compiler_LCNF_toImpureType___closed__1));
v___x_1079_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_1080_ = l_mkPanicMessageWithDecl(v___x_1079_, v___x_1078_, v___x_1077_, v___x_1076_, v___x_1075_);
return v___x_1080_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toImpureType___closed__3(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1081_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_1082_ = lean_unsigned_to_nat(9u);
v___x_1083_ = lean_unsigned_to_nat(155u);
v___x_1084_ = ((lean_object*)(l_Lean_Compiler_LCNF_toImpureType___closed__1));
v___x_1085_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_1086_ = l_mkPanicMessageWithDecl(v___x_1085_, v___x_1084_, v___x_1083_, v___x_1082_, v___x_1081_);
return v___x_1086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpureType(lean_object* v_type_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
switch(lean_ptr_tag(v_type_1087_))
{
case 4:
{
lean_object* v_declName_1091_; lean_object* v___x_1092_; 
v_declName_1091_ = lean_ctor_get(v_type_1087_, 0);
lean_inc(v_declName_1091_);
lean_dec_ref_known(v_type_1087_, 2);
v___x_1092_ = ((lean_object*)(l_Lean_Compiler_LCNF_toImpureType___closed__0));
return l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp(v_declName_1091_, v___x_1092_, v_a_1088_, v_a_1089_);
}
case 5:
{
lean_object* v___x_1095_; 
v___x_1095_ = l_Lean_Expr_getAppFn(v_type_1087_);
if (lean_ptr_tag(v___x_1095_) == 4)
{
lean_object* v_declName_1096_; uint8_t v___x_1097_; 
v_declName_1096_ = lean_ctor_get(v___x_1095_, 0);
lean_inc(v_declName_1096_);
lean_dec_ref_known(v___x_1095_, 2);
v___x_1097_ = l_Lean_Expr_isApp(v_type_1087_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1098_; 
lean_dec_ref_known(v_type_1087_, 2);
v___x_1098_ = ((lean_object*)(l_Lean_Compiler_LCNF_toImpureType___closed__0));
return l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp(v_declName_1096_, v___x_1098_, v_a_1088_, v_a_1089_);
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1101_ = l_Lean_Expr_getAppNumArgs(v_type_1087_);
v___x_1102_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1101_, v_type_1087_);
lean_dec_ref_known(v_type_1087_, 2);
lean_dec(v___x_1101_);
return l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp(v_declName_1096_, v___x_1102_, v_a_1088_, v_a_1089_);
}
}
else
{
lean_object* v___x_1105_; 
lean_dec_ref_known(v_type_1087_, 2);
lean_dec_ref(v___x_1095_);
v___x_1105_ = lean_obj_once(&l_Lean_Compiler_LCNF_toImpureType___closed__2, &l_Lean_Compiler_LCNF_toImpureType___closed__2_once, _init_l_Lean_Compiler_LCNF_toImpureType___closed__2);
return l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1(v___x_1105_, v_a_1088_, v_a_1089_);
}
}
case 7:
{
lean_object* v_body_1108_; uint8_t v___x_1109_; 
v_body_1108_ = lean_ctor_get(v_type_1087_, 2);
lean_inc_ref(v_body_1108_);
lean_dec_ref_known(v_type_1087_, 3);
v___x_1109_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(v_body_1108_);
lean_dec_ref(v_body_1108_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; uint8_t v_tag_1111_; 
v___x_1110_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2);
v_tag_1111_ = 0;
struct lean_results_1 _res = {v___x_1110_, v_tag_1111_};
return _res;
}
else
{
lean_object* v___x_1112_; uint8_t v_tag_1113_; 
v___x_1112_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v___x_1112_, v_tag_1113_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1114_; 
v_expr_1114_ = lean_ctor_get(v_type_1087_, 1);
lean_inc_ref(v_expr_1114_);
lean_dec_ref_known(v_type_1087_, 2);
v_type_1087_ = v_expr_1114_;
goto _start;
}
default: 
{
lean_object* v___x_1117_; 
lean_dec_ref(v_type_1087_);
v___x_1117_ = lean_obj_once(&l_Lean_Compiler_LCNF_toImpureType___closed__3, &l_Lean_Compiler_LCNF_toImpureType___closed__3_once, _init_l_Lean_Compiler_LCNF_toImpureType___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__1(v___x_1117_, v_a_1088_, v_a_1089_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp(lean_object* v_declName_1120_, lean_object* v_args_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_){
_start:
{
lean_object* v___x_1125_; lean_object* v___y_1126_; uint8_t v___y_1127_; 
v___x_1125_ = l_Lean_instInhabitedExpr;
lean_inc(v_declName_1120_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_declName_1120_, v_a_1122_, v_a_1123_);
v___y_1126_ = _res.v0;
v___y_1127_ = _res.v1;
}
if (v___y_1127_ == 0)
{
if (lean_obj_tag(v___y_1126_) == 1)
{
lean_object* v_val_1128_; lean_object* v_ctorName_1129_; lean_object* v_numParams_1130_; lean_object* v_fieldIdx_1131_; lean_object* v___x_1132_; lean_object* v___y_1133_; uint8_t v___y_1134_; 
lean_dec(v_declName_1120_);
v_val_1128_ = lean_ctor_get(v___y_1126_, 0);
lean_inc(v_val_1128_);
lean_dec_ref_known(v___y_1126_, 1);
v_ctorName_1129_ = lean_ctor_get(v_val_1128_, 0);
lean_inc(v_ctorName_1129_);
v_numParams_1130_ = lean_ctor_get(v_val_1128_, 1);
lean_inc(v_numParams_1130_);
v_fieldIdx_1131_ = lean_ctor_get(v_val_1128_, 2);
lean_inc(v_fieldIdx_1131_);
lean_dec(v_val_1128_);
v___x_1132_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getOtherDeclBaseType(v_ctorName_1129_, v___x_1132_, v_a_1122_, v_a_1123_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = l_Array_toSubarray___redArg(v_args_1121_, v___x_1135_, v_numParams_1130_);
v___x_1137_ = l_Subarray_copy___redArg(v___x_1136_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instantiateForall(v___y_1133_, v___x_1137_, v_a_1122_, v_a_1123_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
lean_dec_ref(v___x_1137_);
if (v___y_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; 
v___x_1140_ = l_Lean_Compiler_LCNF_getParamTypes(v___y_1138_);
v___x_1141_ = lean_array_get(v___x_1125_, v___x_1140_, v_fieldIdx_1131_);
lean_dec(v_fieldIdx_1131_);
lean_dec_ref(v___x_1140_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v___x_1141_, v_a_1122_, v_a_1123_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
lean_dec(v___x_1141_);
if (v___y_1143_ == 0)
{
return l_Lean_Compiler_LCNF_toImpureType(v___y_1142_, v_a_1122_, v_a_1123_);
}
else
{
struct lean_results_1 _res = {v___y_1142_, v___y_1143_};
return _res;
}
}
else
{
lean_dec(v_fieldIdx_1131_);
struct lean_results_1 _res = {v___y_1138_, v___y_1139_};
return _res;
}
}
else
{
lean_dec(v_fieldIdx_1131_);
lean_dec(v_numParams_1130_);
lean_dec_ref(v_args_1121_);
struct lean_results_1 _res = {v___y_1133_, v___y_1134_};
return _res;
}
}
else
{
lean_dec(v___y_1126_);
lean_dec_ref(v_args_1121_);
return l_Lean_Compiler_LCNF_nameToImpureType(v_declName_1120_, v_a_1122_, v_a_1123_);
}
}
else
{
uint8_t v_tag_1148_; 
lean_dec_ref(v_args_1121_);
lean_dec(v_declName_1120_);
v_tag_1148_ = 1;
struct lean_results_1 _res = {v___y_1126_, v_tag_1148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp___boxed(lean_object* v_declName_1149_, lean_object* v_args_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v_res_1154_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_toImpureType_visitApp(v_declName_1149_, v_args_1150_, v_a_1151_, v_a_1152_);
v_res_1154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1154_, 0, _res.v0);
}
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toImpureType___boxed(lean_object* v_type_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1155_, v_a_1156_, v_a_1157_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v_a_1157_);
lean_dec_ref(v_a_1156_);
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl(lean_object* v_x_1160_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = lean_obj_tag_nat(v_x_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl___boxed(lean_object* v_x_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl(v_x_1162_);
lean_dec(v_x_1162_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(lean_object* v_t_1164_, lean_object* v_k_1165_){
_start:
{
switch(lean_obj_tag(v_t_1164_))
{
case 1:
{
lean_object* v_i_1166_; lean_object* v_type_1167_; lean_object* v___x_1168_; 
v_i_1166_ = lean_ctor_get(v_t_1164_, 0);
lean_inc(v_i_1166_);
v_type_1167_ = lean_ctor_get(v_t_1164_, 1);
lean_inc_ref(v_type_1167_);
lean_dec_ref_known(v_t_1164_, 2);
v___x_1168_ = lean_apply_2(v_k_1165_, v_i_1166_, v_type_1167_);
return v___x_1168_;
}
case 2:
{
lean_object* v_i_1169_; lean_object* v___x_1170_; 
v_i_1169_ = lean_ctor_get(v_t_1164_, 0);
lean_inc(v_i_1169_);
lean_dec_ref_known(v_t_1164_, 1);
v___x_1170_ = lean_apply_1(v_k_1165_, v_i_1169_);
return v___x_1170_;
}
case 3:
{
lean_object* v_sz_1171_; lean_object* v_offset_1172_; lean_object* v_type_1173_; lean_object* v___x_1174_; 
v_sz_1171_ = lean_ctor_get(v_t_1164_, 0);
lean_inc(v_sz_1171_);
v_offset_1172_ = lean_ctor_get(v_t_1164_, 1);
lean_inc(v_offset_1172_);
v_type_1173_ = lean_ctor_get(v_t_1164_, 2);
lean_inc_ref(v_type_1173_);
lean_dec_ref_known(v_t_1164_, 3);
v___x_1174_ = lean_apply_3(v_k_1165_, v_sz_1171_, v_offset_1172_, v_type_1173_);
return v___x_1174_;
}
case 5:
{
lean_object* v_depth_1175_; lean_object* v_i_1176_; lean_object* v_type_1177_; lean_object* v___x_1178_; 
v_depth_1175_ = lean_ctor_get(v_t_1164_, 0);
lean_inc(v_depth_1175_);
v_i_1176_ = lean_ctor_get(v_t_1164_, 1);
lean_inc(v_i_1176_);
v_type_1177_ = lean_ctor_get(v_t_1164_, 2);
lean_inc_ref(v_type_1177_);
lean_dec_ref_known(v_t_1164_, 3);
v___x_1178_ = lean_apply_3(v_k_1165_, v_depth_1175_, v_i_1176_, v_type_1177_);
return v___x_1178_;
}
default: 
{
lean_dec(v_t_1164_);
return v_k_1165_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim(lean_object* v_motive_1179_, lean_object* v_ctorIdx_1180_, lean_object* v_t_1181_, lean_object* v_h_1182_, lean_object* v_k_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1181_, v_k_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___boxed(lean_object* v_motive_1185_, lean_object* v_ctorIdx_1186_, lean_object* v_t_1187_, lean_object* v_h_1188_, lean_object* v_k_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim(v_motive_1185_, v_ctorIdx_1186_, v_t_1187_, v_h_1188_, v_k_1189_);
lean_dec(v_ctorIdx_1186_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_erased_elim___redArg(lean_object* v_t_1191_, lean_object* v_erased_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1191_, v_erased_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_erased_elim(lean_object* v_motive_1194_, lean_object* v_t_1195_, lean_object* v_h_1196_, lean_object* v_erased_1197_){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1195_, v_erased_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_object_elim___redArg(lean_object* v_t_1199_, lean_object* v_object_1200_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1199_, v_object_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_object_elim(lean_object* v_motive_1202_, lean_object* v_t_1203_, lean_object* v_h_1204_, lean_object* v_object_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1203_, v_object_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_usize_elim___redArg(lean_object* v_t_1207_, lean_object* v_usize_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1207_, v_usize_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_usize_elim(lean_object* v_motive_1210_, lean_object* v_t_1211_, lean_object* v_h_1212_, lean_object* v_usize_1213_){
_start:
{
lean_object* v___x_1214_; 
v___x_1214_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1211_, v_usize_1213_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_scalar_elim___redArg(lean_object* v_t_1215_, lean_object* v_scalar_1216_){
_start:
{
lean_object* v___x_1217_; 
v___x_1217_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1215_, v_scalar_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_scalar_elim(lean_object* v_motive_1218_, lean_object* v_t_1219_, lean_object* v_h_1220_, lean_object* v_scalar_1221_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1219_, v_scalar_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_void_elim___redArg(lean_object* v_t_1223_, lean_object* v_void_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1223_, v_void_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_void_elim(lean_object* v_motive_1226_, lean_object* v_t_1227_, lean_object* v_h_1228_, lean_object* v_void_1229_){
_start:
{
lean_object* v___x_1230_; 
v___x_1230_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1227_, v_void_1229_);
return v___x_1230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spilled_elim___redArg(lean_object* v_t_1231_, lean_object* v_spilled_1232_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1231_, v_spilled_1232_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spilled_elim(lean_object* v_motive_1234_, lean_object* v_t_1235_, lean_object* v_h_1236_, lean_object* v_spilled_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1235_, v_spilled_1237_);
return v___x_1238_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo_default(void){
_start:
{
lean_object* v___x_1239_; 
v___x_1239_ = lean_box(0);
return v___x_1239_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo(void){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = lean_box(0);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format(lean_object* v_x_1265_){
_start:
{
switch(lean_obj_tag(v_x_1265_))
{
case 0:
{
lean_object* v___x_1266_; 
v___x_1266_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__1));
return v___x_1266_;
}
case 1:
{
lean_object* v_i_1267_; lean_object* v_type_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1283_; 
v_i_1267_ = lean_ctor_get(v_x_1265_, 0);
v_type_1268_ = lean_ctor_get(v_x_1265_, 1);
v_isSharedCheck_1283_ = !lean_is_exclusive(v_x_1265_);
if (v_isSharedCheck_1283_ == 0)
{
v___x_1270_ = v_x_1265_;
v_isShared_1271_ = v_isSharedCheck_1283_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_type_1268_);
lean_inc(v_i_1267_);
lean_dec(v_x_1265_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1283_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1276_; 
v___x_1272_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3));
v___x_1273_ = l_Nat_reprFast(v_i_1267_);
lean_dec(v_i_1267_);
v___x_1274_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
if (v_isShared_1271_ == 0)
{
lean_ctor_set_tag(v___x_1270_, 5);
lean_ctor_set(v___x_1270_, 1, v___x_1274_);
lean_ctor_set(v___x_1270_, 0, v___x_1272_);
v___x_1276_ = v___x_1270_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v___x_1272_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v___x_1274_);
v___x_1276_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1277_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5));
v___x_1278_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_expr_dbg_to_string(v_type_1268_);
lean_dec_ref(v_type_1268_);
v___x_1280_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1278_);
lean_ctor_set(v___x_1281_, 1, v___x_1280_);
return v___x_1281_;
}
}
}
case 2:
{
lean_object* v_i_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1294_; 
v_i_1284_ = lean_ctor_get(v_x_1265_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v_x_1265_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1286_ = v_x_1265_;
v_isShared_1287_ = v_isSharedCheck_1294_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_i_1284_);
lean_dec(v_x_1265_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1294_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1291_; 
v___x_1288_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__7));
v___x_1289_ = l_Nat_reprFast(v_i_1284_);
lean_dec(v_i_1284_);
if (v_isShared_1287_ == 0)
{
lean_ctor_set_tag(v___x_1286_, 3);
lean_ctor_set(v___x_1286_, 0, v___x_1289_);
v___x_1291_ = v___x_1286_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v___x_1289_);
v___x_1291_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1288_);
lean_ctor_set(v___x_1292_, 1, v___x_1291_);
return v___x_1292_;
}
}
}
case 3:
{
lean_object* v_sz_1295_; lean_object* v_offset_1296_; lean_object* v_type_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v_sz_1295_ = lean_ctor_get(v_x_1265_, 0);
lean_inc(v_sz_1295_);
v_offset_1296_ = lean_ctor_get(v_x_1265_, 1);
lean_inc(v_offset_1296_);
v_type_1297_ = lean_ctor_get(v_x_1265_, 2);
lean_inc_ref(v_type_1297_);
lean_dec_ref_known(v_x_1265_, 3);
v___x_1298_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__9));
v___x_1299_ = l_Nat_reprFast(v_sz_1295_);
lean_dec(v_sz_1295_);
v___x_1300_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
v___x_1301_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1298_);
lean_ctor_set(v___x_1301_, 1, v___x_1300_);
v___x_1302_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__11));
v___x_1303_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1301_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = l_Nat_reprFast(v_offset_1296_);
lean_dec(v_offset_1296_);
v___x_1305_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
v___x_1306_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1303_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
v___x_1307_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5));
v___x_1308_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1308_, 0, v___x_1306_);
lean_ctor_set(v___x_1308_, 1, v___x_1307_);
v___x_1309_ = lean_expr_dbg_to_string(v_type_1297_);
lean_dec_ref(v_type_1297_);
v___x_1310_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1309_);
v___x_1311_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1308_);
lean_ctor_set(v___x_1311_, 1, v___x_1310_);
return v___x_1311_;
}
case 4:
{
lean_object* v___x_1312_; 
v___x_1312_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__13));
return v___x_1312_;
}
case 5:
{
lean_object* v_depth_1313_; lean_object* v_i_1314_; lean_object* v_type_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v_depth_1313_ = lean_ctor_get(v_x_1265_, 0);
lean_inc(v_depth_1313_);
v_i_1314_ = lean_ctor_get(v_x_1265_, 1);
lean_inc(v_i_1314_);
v_type_1315_ = lean_ctor_get(v_x_1265_, 2);
lean_inc_ref(v_type_1315_);
lean_dec_ref_known(v_x_1265_, 3);
v___x_1316_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3));
v___x_1317_ = l_Nat_reprFast(v_depth_1313_);
lean_dec(v_depth_1313_);
v___x_1318_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1317_);
v___x_1319_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1316_);
lean_ctor_set(v___x_1319_, 1, v___x_1318_);
v___x_1320_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__15));
v___x_1321_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1319_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
v___x_1322_ = l_Nat_reprFast(v_i_1314_);
lean_dec(v_i_1314_);
v___x_1323_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1322_);
v___x_1324_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1321_);
lean_ctor_set(v___x_1324_, 1, v___x_1323_);
v___x_1325_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5));
v___x_1326_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1324_);
lean_ctor_set(v___x_1326_, 1, v___x_1325_);
v___x_1327_ = lean_expr_dbg_to_string(v_type_1315_);
lean_dec_ref(v_type_1315_);
v___x_1328_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1327_);
v___x_1329_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1326_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
return v___x_1329_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(lean_object* v_x_1330_){
_start:
{
if (lean_obj_tag(v_x_1330_) == 5)
{
lean_object* v_depth_1331_; 
v_depth_1331_ = lean_ctor_get(v_x_1330_, 0);
lean_inc(v_depth_1331_);
return v_depth_1331_;
}
else
{
lean_object* v___x_1332_; 
v___x_1332_ = lean_unsigned_to_nat(0u);
return v___x_1332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth___boxed(lean_object* v_x_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(v_x_1333_);
lean_dec(v_x_1333_);
return v_res_1334_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_spillLinkIdx___closed__0(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = lean_unsigned_to_nat(1u);
v___x_1338_ = l_Lean_maxCtorNumObjs;
v___x_1339_ = lean_nat_sub(v___x_1338_, v___x_1337_);
return v___x_1339_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_spillLinkIdx(void){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_obj_once(&l_Lean_Compiler_LCNF_spillLinkIdx___closed__0, &l_Lean_Compiler_LCNF_spillLinkIdx___closed__0_once, _init_l_Lean_Compiler_LCNF_spillLinkIdx___closed__0);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_numSpillObjs(lean_object* v_numObjs_1341_){
_start:
{
lean_object* v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = l_Lean_maxCtorNumObjs;
v___x_1343_ = lean_nat_dec_le(v_numObjs_1341_, v___x_1342_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1344_ = lean_unsigned_to_nat(1u);
v___x_1345_ = lean_nat_sub(v_numObjs_1341_, v___x_1344_);
v___x_1346_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_1347_ = lean_nat_div(v___x_1345_, v___x_1346_);
lean_dec(v___x_1345_);
return v___x_1347_;
}
else
{
lean_object* v___x_1348_; 
v___x_1348_ = lean_unsigned_to_nat(0u);
return v___x_1348_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_numSpillObjs___boxed(lean_object* v_numObjs_1349_){
_start:
{
lean_object* v_res_1350_; 
v_res_1350_ = l_Lean_Compiler_LCNF_numSpillObjs(v_numObjs_1349_);
lean_dec(v_numObjs_1349_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_spillCtorInfo(lean_object* v_ctorName_1354_, lean_object* v_size_1355_){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1356_ = ((lean_object*)(l_Lean_Compiler_LCNF_spillCtorInfo___closed__1));
v___x_1357_ = l_Lean_Name_append(v_ctorName_1354_, v___x_1356_);
v___x_1358_ = lean_unsigned_to_nat(0u);
v___x_1359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1357_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
lean_ctor_set(v___x_1359_, 2, v_size_1355_);
lean_ctor_set(v___x_1359_, 3, v___x_1358_);
lean_ctor_set(v___x_1359_, 4, v___x_1358_);
return v___x_1359_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1(void){
_start:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__0));
v___x_1363_ = l_Lean_Compiler_LCNF_instInhabitedCtorInfo_default;
v___x_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
lean_ctor_set(v___x_1364_, 1, v___x_1362_);
return v___x_1364_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default(void){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1, &l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1_once, _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1);
return v___x_1365_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout(void){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default;
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(lean_object* v_init_1367_, lean_object* v_x_1368_){
_start:
{
if (!lean_is_scalar(v_x_1368_))
{
lean_object* v_k_1369_; lean_object* v_v_1370_; lean_object* v_l_1371_; lean_object* v_r_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v_k_1369_ = lean_ctor_get(v_x_1368_, 1);
v_v_1370_ = lean_ctor_get(v_x_1368_, 2);
v_l_1371_ = lean_ctor_get(v_x_1368_, 3);
v_r_1372_ = lean_ctor_get(v_x_1368_, 4);
v___x_1373_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v_init_1367_, v_l_1371_);
lean_inc(v_v_1370_);
lean_inc(v_k_1369_);
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v_k_1369_);
lean_ctor_set(v___x_1374_, 1, v_v_1370_);
v___x_1375_ = lean_array_push(v___x_1373_, v___x_1374_);
v_init_1367_ = v___x_1375_;
v_x_1368_ = v_r_1372_;
goto _start;
}
else
{
return v_init_1367_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object* v_init_1377_, lean_object* v_x_1378_){
_start:
{
lean_object* v_res_1379_; 
v_res_1379_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v_init_1377_, v_x_1378_);
lean_dec(v_x_1378_);
return v_res_1379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(lean_object* v_env_1380_, lean_object* v_as_1381_, size_t v_i_1382_, size_t v_stop_1383_, lean_object* v_b_1384_){
_start:
{
lean_object* v___y_1386_; uint8_t v___x_1390_; 
v___x_1390_ = lean_usize_dec_eq(v_i_1382_, v_stop_1383_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; lean_object* v_fst_1392_; uint8_t v___x_1393_; 
v___x_1391_ = lean_array_uget_borrowed(v_as_1381_, v_i_1382_);
v_fst_1392_ = lean_ctor_get(v___x_1391_, 0);
v___x_1393_ = l_Lean_Environment_contains(v_env_1380_, v_fst_1392_, v___x_1390_);
if (v___x_1393_ == 0)
{
v___y_1386_ = v_b_1384_;
goto v___jp_1385_;
}
else
{
lean_object* v___x_1394_; 
lean_inc(v___x_1391_);
v___x_1394_ = lean_array_push(v_b_1384_, v___x_1391_);
v___y_1386_ = v___x_1394_;
goto v___jp_1385_;
}
}
else
{
return v_b_1384_;
}
v___jp_1385_:
{
size_t v___x_1387_; size_t v___x_1388_; 
v___x_1387_ = ((size_t)1ULL);
v___x_1388_ = lean_usize_add(v_i_1382_, v___x_1387_);
v_i_1382_ = v___x_1388_;
v_b_1384_ = v___y_1386_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2___boxed(lean_object* v_env_1395_, lean_object* v_as_1396_, lean_object* v_i_1397_, lean_object* v_stop_1398_, lean_object* v_b_1399_){
_start:
{
size_t v_i_boxed_1400_; size_t v_stop_boxed_1401_; lean_object* v_res_1402_; 
v_i_boxed_1400_ = lean_unbox_usize(v_i_1397_);
lean_dec(v_i_1397_);
v_stop_boxed_1401_ = lean_unbox_usize(v_stop_1398_);
lean_dec(v_stop_1398_);
v_res_1402_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(v_env_1395_, v_as_1396_, v_i_boxed_1400_, v_stop_boxed_1401_, v_b_1399_);
lean_dec_ref(v_as_1396_);
lean_dec_ref(v_env_1395_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(lean_object* v_env_1403_, lean_object* v_as_1404_, size_t v_i_1405_, size_t v_stop_1406_, lean_object* v_b_1407_){
_start:
{
lean_object* v___y_1409_; uint8_t v___x_1413_; 
v___x_1413_ = lean_usize_dec_eq(v_i_1405_, v_stop_1406_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v_fst_1415_; uint8_t v___x_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___x_1414_ = lean_array_uget_borrowed(v_as_1404_, v_i_1405_);
v_fst_1415_ = lean_ctor_get(v___x_1414_, 0);
v___x_1416_ = 1;
lean_inc_ref(v_env_1403_);
v___x_1417_ = l_Lean_Environment_setExporting(v_env_1403_, v___x_1416_);
v___x_1418_ = l_Lean_Environment_contains(v___x_1417_, v_fst_1415_, v___x_1416_);
lean_dec_ref(v___x_1417_);
if (v___x_1418_ == 0)
{
v___y_1409_ = v_b_1407_;
goto v___jp_1408_;
}
else
{
lean_object* v___x_1419_; 
lean_inc(v___x_1414_);
v___x_1419_ = lean_array_push(v_b_1407_, v___x_1414_);
v___y_1409_ = v___x_1419_;
goto v___jp_1408_;
}
}
else
{
lean_dec_ref(v_env_1403_);
return v_b_1407_;
}
v___jp_1408_:
{
size_t v___x_1410_; size_t v___x_1411_; 
v___x_1410_ = ((size_t)1ULL);
v___x_1411_ = lean_usize_add(v_i_1405_, v___x_1410_);
v_i_1405_ = v___x_1411_;
v_b_1407_ = v___y_1409_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_1420_, lean_object* v_as_1421_, lean_object* v_i_1422_, lean_object* v_stop_1423_, lean_object* v_b_1424_){
_start:
{
size_t v_i_boxed_1425_; size_t v_stop_boxed_1426_; lean_object* v_res_1427_; 
v_i_boxed_1425_ = lean_unbox_usize(v_i_1422_);
lean_dec(v_i_1422_);
v_stop_boxed_1426_ = lean_unbox_usize(v_stop_1423_);
lean_dec(v_stop_1423_);
v_res_1427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(v_env_1420_, v_as_1421_, v_i_boxed_1425_, v_stop_boxed_1426_, v_b_1424_);
lean_dec_ref(v_as_1421_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(lean_object* v___x_1428_, lean_object* v_env_1429_, lean_object* v_s_1430_){
_start:
{
lean_object* v___y_1432_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; 
v___x_1441_ = lean_mk_empty_array_with_capacity(v___x_1428_);
v___x_1442_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v___x_1441_, v_s_1430_);
v___x_1443_ = lean_array_get_size(v___x_1442_);
v___x_1444_ = lean_mk_empty_array_with_capacity(v___x_1428_);
v___x_1445_ = lean_nat_dec_lt(v___x_1428_, v___x_1443_);
if (v___x_1445_ == 0)
{
lean_dec_ref(v___x_1442_);
v___y_1432_ = v___x_1444_;
goto v___jp_1431_;
}
else
{
size_t v___x_1446_; size_t v___x_1447_; lean_object* v___x_1448_; 
v___x_1446_ = ((size_t)0ULL);
v___x_1447_ = lean_usize_of_nat(v___x_1443_);
v___x_1448_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(v_env_1429_, v___x_1442_, v___x_1446_, v___x_1447_, v___x_1444_);
lean_dec_ref(v___x_1442_);
v___y_1432_ = v___x_1448_;
goto v___jp_1431_;
}
v___jp_1431_:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1433_ = lean_array_get_size(v___y_1432_);
v___x_1434_ = lean_mk_empty_array_with_capacity(v___x_1428_);
v___x_1435_ = lean_nat_dec_lt(v___x_1428_, v___x_1433_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; 
lean_dec_ref(v_env_1429_);
lean_inc_ref(v___x_1434_);
v___x_1436_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1434_);
lean_ctor_set(v___x_1436_, 1, v___x_1434_);
lean_ctor_set(v___x_1436_, 2, v___y_1432_);
return v___x_1436_;
}
else
{
size_t v___x_1437_; size_t v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1437_ = ((size_t)0ULL);
v___x_1438_ = lean_usize_of_nat(v___x_1433_);
v___x_1439_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(v_env_1429_, v___y_1432_, v___x_1437_, v___x_1438_, v___x_1434_);
lean_inc_ref(v___x_1439_);
v___x_1440_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1439_);
lean_ctor_set(v___x_1440_, 1, v___x_1439_);
lean_ctor_set(v___x_1440_, 2, v___y_1432_);
return v___x_1440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_object* v___x_1449_, lean_object* v_env_1450_, lean_object* v_s_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(v___x_1449_, v_env_1450_, v_s_1451_);
lean_dec(v_s_1451_);
lean_dec(v___x_1449_);
return v_res_1452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; uint8_t v___x_1463_; 
v___f_1460_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_));
v___x_1461_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_));
v___x_1462_ = lean_box(0);
v___x_1463_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_1461_, v___x_1462_, v___x_1463_, v___f_1460_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_object* v_a_1466_){
_start:
{
lean_object* v_res_1467_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_();
v_res_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1467_, 0, _res.v0);
}
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1(lean_object* v_init_1468_, lean_object* v_t_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v_init_1468_, v_t_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1___boxed(lean_object* v_init_1471_, lean_object* v_t_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1(v_init_1471_, v_t_1472_);
lean_dec(v_t_1472_);
return v_res_1473_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(lean_object* v_layout_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_){
_start:
{
lean_object* v_ctorInfo_1478_; 
v_ctorInfo_1478_ = lean_ctor_get(v_layout_1474_, 0);
lean_inc_ref(v_ctorInfo_1478_);
lean_dec_ref(v_layout_1474_);
return l_Lean_Compiler_LCNF_CtorInfo_checkValid(v_ctorInfo_1478_, v_a_1475_, v_a_1476_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout___boxed(lean_object* v_layout_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_){
_start:
{
lean_object* v_res_1485_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(v_layout_1481_, v_a_1482_, v_a_1483_);
v_res_1485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1485_, 0, _res.v0);
}
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
return v_res_1485_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(lean_object* v_msg_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v___f_1490_; lean_object* v___x_9464__overap_1491_; lean_object* v___x_1492_; 
v___f_1490_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0));
v___x_9464__overap_1491_ = lean_panic_fn_borrowed(v___f_1490_, v_msg_1486_);
lean_inc(v___y_1488_);
lean_inc_ref(v___y_1487_);
v___x_1492_ = lean_apply_3(v___x_9464__overap_1491_, v___y_1487_, v___y_1488_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1492_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1492_);
lean_dec_ref(v___x_1492_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1___boxed(lean_object* v_msg_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v_res_1497_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(v_msg_1493_, v___y_1494_, v___y_1495_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
return v_res_1497_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(lean_object* v_msg_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v___f_1505_; lean_object* v___x_9474__overap_1506_; lean_object* v___x_1507_; 
v___f_1505_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___closed__0));
v___x_9474__overap_1506_ = lean_panic_fn_borrowed(v___f_1505_, v_msg_1499_);
lean_inc(v___y_1503_);
lean_inc_ref(v___y_1502_);
lean_inc(v___y_1501_);
lean_inc_ref(v___y_1500_);
v___x_1507_ = lean_apply_5(v___x_9474__overap_1506_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1507_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1507_);
lean_dec_ref(v___x_1507_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___boxed(lean_object* v_msg_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(v_msg_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
return v_res_1514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg(lean_object* v_type_1515_, lean_object* v_k_1516_, uint8_t v_cleanupAnnotations_1517_, uint8_t v_whnfType_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v___f_1524_; lean_object* v___y_1525_; uint8_t v___y_1526_; 
v___f_1524_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1524_, 0, v_k_1516_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_1515_, v___f_1524_, v_cleanupAnnotations_1517_, v_whnfType_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_);
v___y_1525_ = _res.v0;
v___y_1526_ = _res.v1;
}
if (v___y_1526_ == 0)
{
uint8_t v_tag_1527_; 
v_tag_1527_ = 0;
struct lean_results_1 _res = {v___y_1525_, v_tag_1527_};
return _res;
}
else
{
uint8_t v_tag_1528_; 
v_tag_1528_ = 1;
struct lean_results_1 _res = {v___y_1525_, v_tag_1528_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg___boxed(lean_object* v_type_1529_, lean_object* v_k_1530_, lean_object* v_cleanupAnnotations_1531_, lean_object* v_whnfType_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1538_; uint8_t v_whnfType_boxed_1539_; lean_object* v_res_1540_; 
v_cleanupAnnotations_boxed_1538_ = lean_unbox(v_cleanupAnnotations_1531_);
v_whnfType_boxed_1539_ = lean_unbox(v_whnfType_1532_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg(v_type_1529_, v_k_1530_, v_cleanupAnnotations_boxed_1538_, v_whnfType_boxed_1539_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
return v_res_1540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6(lean_object* v_00_u03b1_1541_, lean_object* v_type_1542_, lean_object* v_k_1543_, uint8_t v_cleanupAnnotations_1544_, uint8_t v_whnfType_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg(v_type_1542_, v_k_1543_, v_cleanupAnnotations_1544_, v_whnfType_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___boxed(lean_object* v_00_u03b1_1553_, lean_object* v_type_1554_, lean_object* v_k_1555_, lean_object* v_cleanupAnnotations_1556_, lean_object* v_whnfType_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1563_; uint8_t v_whnfType_boxed_1564_; lean_object* v_res_1565_; 
v_cleanupAnnotations_boxed_1563_ = lean_unbox(v_cleanupAnnotations_1556_);
v_whnfType_boxed_1564_ = lean_unbox(v_whnfType_1557_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6(v_00_u03b1_1553_, v_type_1554_, v_k_1555_, v_cleanupAnnotations_boxed_1563_, v_whnfType_boxed_1564_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(lean_object* v_size_1566_, size_t v_sz_1567_, size_t v_i_1568_, lean_object* v_bs_1569_, lean_object* v___y_1570_){
_start:
{
uint8_t v___x_1571_; 
v___x_1571_ = lean_usize_dec_lt(v_i_1568_, v_sz_1567_);
if (v___x_1571_ == 0)
{
lean_object* v___x_1572_; 
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v_bs_1569_);
lean_ctor_set(v___x_1572_, 1, v___y_1570_);
return v___x_1572_;
}
else
{
lean_object* v_v_1573_; lean_object* v___x_1574_; lean_object* v_bs_x27_1575_; lean_object* v_fst_1577_; lean_object* v_snd_1578_; 
v_v_1573_ = lean_array_uget(v_bs_1569_, v_i_1568_);
v___x_1574_ = lean_unsigned_to_nat(0u);
v_bs_x27_1575_ = lean_array_uset(v_bs_1569_, v_i_1568_, v___x_1574_);
if (lean_obj_tag(v_v_1573_) == 3)
{
lean_object* v_sz_1583_; lean_object* v_type_1584_; uint8_t v___x_1585_; 
v_sz_1583_ = lean_ctor_get(v_v_1573_, 0);
v_type_1584_ = lean_ctor_get(v_v_1573_, 2);
v___x_1585_ = lean_nat_dec_eq(v_sz_1583_, v_size_1566_);
if (v___x_1585_ == 0)
{
v_fst_1577_ = v_v_1573_;
v_snd_1578_ = v___y_1570_;
goto v___jp_1576_;
}
else
{
lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1593_; 
lean_inc_ref(v_type_1584_);
lean_inc(v_sz_1583_);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_v_1573_);
if (v_isSharedCheck_1593_ == 0)
{
lean_object* v_unused_1594_; lean_object* v_unused_1595_; lean_object* v_unused_1596_; 
v_unused_1594_ = lean_ctor_get(v_v_1573_, 2);
lean_dec(v_unused_1594_);
v_unused_1595_ = lean_ctor_get(v_v_1573_, 1);
lean_dec(v_unused_1595_);
v_unused_1596_ = lean_ctor_get(v_v_1573_, 0);
lean_dec(v_unused_1596_);
v___x_1587_ = v_v_1573_;
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
else
{
lean_dec(v_v_1573_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1589_; lean_object* v___x_1591_; 
v___x_1589_ = lean_nat_add(v___y_1570_, v_sz_1583_);
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 1, v___y_1570_);
v___x_1591_ = v___x_1587_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_sz_1583_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v___y_1570_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_type_1584_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
v_fst_1577_ = v___x_1591_;
v_snd_1578_ = v___x_1589_;
goto v___jp_1576_;
}
}
}
}
else
{
v_fst_1577_ = v_v_1573_;
v_snd_1578_ = v___y_1570_;
goto v___jp_1576_;
}
v___jp_1576_:
{
size_t v___x_1579_; size_t v___x_1580_; lean_object* v___x_1581_; 
v___x_1579_ = ((size_t)1ULL);
v___x_1580_ = lean_usize_add(v_i_1568_, v___x_1579_);
v___x_1581_ = lean_array_uset(v_bs_x27_1575_, v_i_1568_, v_fst_1577_);
v_i_1568_ = v___x_1580_;
v_bs_1569_ = v___x_1581_;
v___y_1570_ = v_snd_1578_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0___boxed(lean_object* v_size_1597_, lean_object* v_sz_1598_, lean_object* v_i_1599_, lean_object* v_bs_1600_, lean_object* v___y_1601_){
_start:
{
size_t v_sz_boxed_1602_; size_t v_i_boxed_1603_; lean_object* v_res_1604_; 
v_sz_boxed_1602_ = lean_unbox_usize(v_sz_1598_);
lean_dec(v_sz_1598_);
v_i_boxed_1603_ = lean_unbox_usize(v_i_1599_);
lean_dec(v_i_1599_);
v_res_1604_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(v_size_1597_, v_sz_boxed_1602_, v_i_boxed_1603_, v_bs_1600_, v___y_1601_);
lean_dec(v_size_1597_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0(lean_object* v_fields_1605_, lean_object* v_size_1606_, lean_object* v_nextOffset_1607_){
_start:
{
size_t v_sz_1608_; size_t v___x_1609_; lean_object* v___x_1610_; 
v_sz_1608_ = lean_array_size(v_fields_1605_);
v___x_1609_ = ((size_t)0ULL);
v___x_1610_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(v_size_1606_, v_sz_1608_, v___x_1609_, v_fields_1605_, v_nextOffset_1607_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0___boxed(lean_object* v_fields_1611_, lean_object* v_size_1612_, lean_object* v_nextOffset_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0(v_fields_1611_, v_size_1612_, v_nextOffset_1613_);
lean_dec(v_size_1612_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(size_t v_sz_1615_, size_t v_i_1616_, lean_object* v_bs_1617_){
_start:
{
uint8_t v___x_1618_; 
v___x_1618_ = lean_usize_dec_lt(v_i_1616_, v_sz_1615_);
if (v___x_1618_ == 0)
{
return v_bs_1617_;
}
else
{
lean_object* v_v_1619_; lean_object* v___x_1620_; lean_object* v_bs_x27_1621_; lean_object* v___y_1623_; 
v_v_1619_ = lean_array_uget(v_bs_1617_, v_i_1616_);
v___x_1620_ = lean_unsigned_to_nat(0u);
v_bs_x27_1621_ = lean_array_uset(v_bs_1617_, v_i_1616_, v___x_1620_);
if (lean_obj_tag(v_v_1619_) == 1)
{
lean_object* v_i_1628_; lean_object* v_type_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v___x_1632_; 
v_i_1628_ = lean_ctor_get(v_v_1619_, 0);
v_type_1629_ = lean_ctor_get(v_v_1619_, 1);
v___x_1630_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_1631_ = lean_nat_div(v_i_1628_, v___x_1630_);
v___x_1632_ = lean_nat_dec_eq(v___x_1631_, v___x_1620_);
if (v___x_1632_ == 0)
{
lean_object* v___x_1633_; lean_object* v___x_1634_; 
lean_inc_ref(v_type_1629_);
lean_inc(v_i_1628_);
lean_dec_ref_known(v_v_1619_, 2);
v___x_1633_ = lean_nat_mod(v_i_1628_, v___x_1630_);
lean_dec(v_i_1628_);
v___x_1634_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1634_, 0, v___x_1631_);
lean_ctor_set(v___x_1634_, 1, v___x_1633_);
lean_ctor_set(v___x_1634_, 2, v_type_1629_);
v___y_1623_ = v___x_1634_;
goto v___jp_1622_;
}
else
{
lean_dec(v___x_1631_);
v___y_1623_ = v_v_1619_;
goto v___jp_1622_;
}
}
else
{
v___y_1623_ = v_v_1619_;
goto v___jp_1622_;
}
v___jp_1622_:
{
size_t v___x_1624_; size_t v___x_1625_; lean_object* v___x_1626_; 
v___x_1624_ = ((size_t)1ULL);
v___x_1625_ = lean_usize_add(v_i_1616_, v___x_1624_);
v___x_1626_ = lean_array_uset(v_bs_x27_1621_, v_i_1616_, v___y_1623_);
v_i_1616_ = v___x_1625_;
v_bs_1617_ = v___x_1626_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5___boxed(lean_object* v_sz_1635_, lean_object* v_i_1636_, lean_object* v_bs_1637_){
_start:
{
size_t v_sz_boxed_1638_; size_t v_i_boxed_1639_; lean_object* v_res_1640_; 
v_sz_boxed_1638_ = lean_unbox_usize(v_sz_1635_);
lean_dec(v_sz_1635_);
v_i_boxed_1639_ = lean_unbox_usize(v_i_1636_);
lean_dec(v_i_1636_);
v_res_1640_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(v_sz_boxed_1638_, v_i_boxed_1639_, v_bs_1637_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(size_t v_sz_1641_, size_t v_i_1642_, lean_object* v_bs_1643_, lean_object* v___y_1644_){
_start:
{
uint8_t v___x_1645_; 
v___x_1645_ = lean_usize_dec_lt(v_i_1642_, v_sz_1641_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; 
v___x_1646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1646_, 0, v_bs_1643_);
lean_ctor_set(v___x_1646_, 1, v___y_1644_);
return v___x_1646_;
}
else
{
lean_object* v_v_1647_; lean_object* v___x_1648_; lean_object* v_bs_x27_1649_; lean_object* v_fst_1651_; lean_object* v_snd_1652_; 
v_v_1647_ = lean_array_uget(v_bs_1643_, v_i_1642_);
v___x_1648_ = lean_unsigned_to_nat(0u);
v_bs_x27_1649_ = lean_array_uset(v_bs_1643_, v_i_1642_, v___x_1648_);
if (lean_obj_tag(v_v_1647_) == 2)
{
lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1665_; 
v_isSharedCheck_1665_ = !lean_is_exclusive(v_v_1647_);
if (v_isSharedCheck_1665_ == 0)
{
lean_object* v_unused_1666_; 
v_unused_1666_ = lean_ctor_get(v_v_1647_, 0);
lean_dec(v_unused_1666_);
v___x_1658_ = v_v_1647_;
v_isShared_1659_ = v_isSharedCheck_1665_;
goto v_resetjp_1657_;
}
else
{
lean_dec(v_v_1647_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1665_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1663_; 
v___x_1660_ = lean_unsigned_to_nat(1u);
v___x_1661_ = lean_nat_add(v___y_1644_, v___x_1660_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 0, v___y_1644_);
v___x_1663_ = v___x_1658_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v___y_1644_);
v___x_1663_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
v_fst_1651_ = v___x_1663_;
v_snd_1652_ = v___x_1661_;
goto v___jp_1650_;
}
}
}
else
{
v_fst_1651_ = v_v_1647_;
v_snd_1652_ = v___y_1644_;
goto v___jp_1650_;
}
v___jp_1650_:
{
size_t v___x_1653_; size_t v___x_1654_; lean_object* v___x_1655_; 
v___x_1653_ = ((size_t)1ULL);
v___x_1654_ = lean_usize_add(v_i_1642_, v___x_1653_);
v___x_1655_ = lean_array_uset(v_bs_x27_1649_, v_i_1642_, v_fst_1651_);
v_i_1642_ = v___x_1654_;
v_bs_1643_ = v___x_1655_;
v___y_1644_ = v_snd_1652_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4___boxed(lean_object* v_sz_1667_, lean_object* v_i_1668_, lean_object* v_bs_1669_, lean_object* v___y_1670_){
_start:
{
size_t v_sz_boxed_1671_; size_t v_i_boxed_1672_; lean_object* v_res_1673_; 
v_sz_boxed_1671_ = lean_unbox_usize(v_sz_1667_);
lean_dec(v_sz_1667_);
v_i_boxed_1672_ = lean_unbox_usize(v_i_1668_);
lean_dec(v_i_1668_);
v_res_1673_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(v_sz_boxed_1671_, v_i_boxed_1672_, v_bs_1669_, v___y_1670_);
return v_res_1673_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1675_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_1676_ = lean_unsigned_to_nat(15u);
v___x_1677_ = lean_unsigned_to_nat(270u);
v___x_1678_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0));
v___x_1679_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_1680_ = l_mkPanicMessageWithDecl(v___x_1679_, v___x_1678_, v___x_1677_, v___x_1676_, v___x_1675_);
return v___x_1680_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(lean_object* v___f_1681_, lean_object* v_fst_1682_, lean_object* v_fst_1683_, lean_object* v_fst_1684_, lean_object* v_fst_1685_, lean_object* v_snd_1686_, lean_object* v_x_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
lean_object* v___x_1693_; lean_object* v___y_1694_; uint8_t v___y_1695_; 
v___x_1693_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(v___x_1693_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
if (v___y_1695_ == 0)
{
lean_object* v___x_1696_; 
lean_inc(v___y_1691_);
lean_inc_ref(v___y_1690_);
lean_inc(v___y_1689_);
lean_inc_ref(v___y_1688_);
v___x_1696_ = lean_apply_11(v___f_1681_, v___y_1694_, v_fst_1682_, v_fst_1683_, v_fst_1684_, v_fst_1685_, v_snd_1686_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1696_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1696_);
lean_dec_ref(v___x_1696_);
return _res;
}
else
{
uint8_t v_tag_1697_; 
lean_dec(v_snd_1686_);
lean_dec(v_fst_1685_);
lean_dec(v_fst_1684_);
lean_dec(v_fst_1683_);
lean_dec(v_fst_1682_);
lean_dec_ref(v___f_1681_);
v_tag_1697_ = 1;
struct lean_results_1 _res = {v___y_1694_, v_tag_1697_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___boxed(lean_object* v___f_1698_, lean_object* v_fst_1699_, lean_object* v_fst_1700_, lean_object* v_fst_1701_, lean_object* v_fst_1702_, lean_object* v_snd_1703_, lean_object* v_x_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1698_, v_fst_1699_, v_fst_1700_, v_fst_1701_, v_fst_1702_, v_snd_1703_, v_x_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec(v___y_1708_);
lean_dec_ref(v___y_1707_);
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec_ref(v_x_1704_);
return v_res_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(lean_object* v_fst_1711_, lean_object* v_ctorField_1712_, lean_object* v_nextIdx_1713_, uint8_t v_has1BScalar_1714_, uint8_t v_has2BScalar_1715_, uint8_t v_has4BScalar_1716_, uint8_t v_has8BScalar_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; uint8_t v_tag_1734_; 
v___x_1723_ = lean_array_push(v_fst_1711_, v_ctorField_1712_);
v___x_1724_ = lean_box(v_has4BScalar_1716_);
v___x_1725_ = lean_box(v_has8BScalar_1717_);
v___x_1726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1724_);
lean_ctor_set(v___x_1726_, 1, v___x_1725_);
v___x_1727_ = lean_box(v_has2BScalar_1715_);
v___x_1728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
lean_ctor_set(v___x_1728_, 1, v___x_1726_);
v___x_1729_ = lean_box(v_has1BScalar_1714_);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
lean_ctor_set(v___x_1730_, 1, v___x_1728_);
v___x_1731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1731_, 0, v_nextIdx_1713_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1723_);
lean_ctor_set(v___x_1732_, 1, v___x_1731_);
v___x_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___x_1733_, v_tag_1734_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0___boxed(lean_object* v_fst_1735_, lean_object* v_ctorField_1736_, lean_object* v_nextIdx_1737_, lean_object* v_has1BScalar_1738_, lean_object* v_has2BScalar_1739_, lean_object* v_has4BScalar_1740_, lean_object* v_has8BScalar_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
uint8_t v_has1BScalar_boxed_1747_; uint8_t v_has2BScalar_boxed_1748_; uint8_t v_has4BScalar_boxed_1749_; uint8_t v_has8BScalar_boxed_1750_; lean_object* v_res_1751_; 
v_has1BScalar_boxed_1747_ = lean_unbox(v_has1BScalar_1738_);
v_has2BScalar_boxed_1748_ = lean_unbox(v_has2BScalar_1739_);
v_has4BScalar_boxed_1749_ = lean_unbox(v_has4BScalar_1740_);
v_has8BScalar_boxed_1750_ = lean_unbox(v_has8BScalar_1741_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1735_, v_ctorField_1736_, v_nextIdx_1737_, v_has1BScalar_boxed_1747_, v_has2BScalar_boxed_1748_, v_has4BScalar_boxed_1749_, v_has8BScalar_boxed_1750_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
v_res_1751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1751_, 0, _res.v0);
}
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
return v_res_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(lean_object* v_fst_1752_, lean_object* v___x_1753_, lean_object* v_a_1754_, lean_object* v___f_1755_, lean_object* v_fst_1756_, lean_object* v_fst_1757_, lean_object* v_fst_1758_, lean_object* v_snd_1759_, lean_object* v_00___1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1766_ = lean_nat_add(v_fst_1752_, v___x_1753_);
v___x_1767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1767_, 0, v_fst_1752_);
lean_ctor_set(v___x_1767_, 1, v_a_1754_);
lean_inc(v___y_1764_);
lean_inc_ref(v___y_1763_);
lean_inc(v___y_1762_);
lean_inc_ref(v___y_1761_);
v___x_1768_ = lean_apply_11(v___f_1755_, v___x_1767_, v___x_1766_, v_fst_1756_, v_fst_1757_, v_fst_1758_, v_snd_1759_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1768_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1768_);
lean_dec_ref(v___x_1768_);
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2___boxed(lean_object* v_fst_1769_, lean_object* v___x_1770_, lean_object* v_a_1771_, lean_object* v___f_1772_, lean_object* v_fst_1773_, lean_object* v_fst_1774_, lean_object* v_fst_1775_, lean_object* v_snd_1776_, lean_object* v_00___1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_){
_start:
{
lean_object* v_res_1783_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1769_, v___x_1770_, v_a_1771_, v___f_1772_, v_fst_1773_, v_fst_1774_, v_fst_1775_, v_snd_1776_, v_00___1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_);
v_res_1783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1783_, 0, _res.v0);
}
lean_dec(v___y_1781_);
lean_dec_ref(v___y_1780_);
lean_dec(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_dec(v___x_1770_);
return v_res_1783_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(lean_object* v_a_1786_, lean_object* v_b_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
lean_object* v_array_1793_; lean_object* v_start_1794_; lean_object* v_stop_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1981_; 
v_array_1793_ = lean_ctor_get(v_a_1786_, 0);
v_start_1794_ = lean_ctor_get(v_a_1786_, 1);
v_stop_1795_ = lean_ctor_get(v_a_1786_, 2);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_a_1786_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1797_ = v_a_1786_;
v_isShared_1798_ = v_isSharedCheck_1981_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_stop_1795_);
lean_inc(v_start_1794_);
lean_inc(v_array_1793_);
lean_dec(v_a_1786_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1981_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
uint8_t v___x_1799_; 
v___x_1799_ = lean_nat_dec_lt(v_start_1794_, v_stop_1795_);
if (v___x_1799_ == 0)
{
uint8_t v_tag_1800_; 
lean_del_object(v___x_1797_);
lean_dec(v_stop_1795_);
lean_dec(v_start_1794_);
lean_dec_ref(v_array_1793_);
v_tag_1800_ = 0;
struct lean_results_1 _res = {v_b_1787_, v_tag_1800_};
return _res;
}
else
{
lean_object* v_snd_1801_; lean_object* v_snd_1802_; lean_object* v_snd_1803_; lean_object* v_snd_1804_; lean_object* v_fst_1805_; lean_object* v_fst_1806_; lean_object* v_fst_1807_; lean_object* v_fst_1808_; lean_object* v_fst_1809_; lean_object* v_snd_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1815_; 
v_snd_1801_ = lean_ctor_get(v_b_1787_, 1);
lean_inc(v_snd_1801_);
v_snd_1802_ = lean_ctor_get(v_snd_1801_, 1);
lean_inc(v_snd_1802_);
v_snd_1803_ = lean_ctor_get(v_snd_1802_, 1);
lean_inc(v_snd_1803_);
v_snd_1804_ = lean_ctor_get(v_snd_1803_, 1);
lean_inc(v_snd_1804_);
v_fst_1805_ = lean_ctor_get(v_b_1787_, 0);
lean_inc(v_fst_1805_);
lean_dec_ref(v_b_1787_);
v_fst_1806_ = lean_ctor_get(v_snd_1801_, 0);
lean_inc(v_fst_1806_);
lean_dec(v_snd_1801_);
v_fst_1807_ = lean_ctor_get(v_snd_1802_, 0);
lean_inc(v_fst_1807_);
lean_dec(v_snd_1802_);
v_fst_1808_ = lean_ctor_get(v_snd_1803_, 0);
lean_inc(v_fst_1808_);
lean_dec(v_snd_1803_);
v_fst_1809_ = lean_ctor_get(v_snd_1804_, 0);
lean_inc(v_fst_1809_);
v_snd_1810_ = lean_ctor_get(v_snd_1804_, 1);
lean_inc(v_snd_1810_);
lean_dec(v_snd_1804_);
v___x_1811_ = lean_unsigned_to_nat(0u);
v___x_1812_ = lean_unsigned_to_nat(1u);
v___x_1813_ = lean_nat_add(v_start_1794_, v___x_1812_);
lean_inc_ref(v_array_1793_);
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 1, v___x_1813_);
v___x_1815_ = v___x_1797_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_array_1793_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1980_, 2, v_stop_1795_);
v___x_1815_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
lean_object* v___y_1817_; lean_object* v___x_1826_; lean_object* v___f_1827_; lean_object* v___x_1828_; lean_object* v___y_1829_; uint8_t v___y_1830_; 
v___x_1826_ = lean_array_fget(v_array_1793_, v_start_1794_);
lean_dec(v_start_1794_);
lean_dec_ref(v_array_1793_);
lean_inc(v_fst_1805_);
v___f_1827_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_1827_, 0, v_fst_1805_);
v___x_1828_ = l_Lean_Expr_fvarId_x21(v___x_1826_);
lean_dec(v___x_1826_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_1828_, v___y_1788_, v___y_1790_, v___y_1791_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
if (v___y_1830_ == 0)
{
lean_object* v___y_1831_; uint8_t v___y_1832_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v___y_1829_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
if (v___y_1832_ == 0)
{
lean_object* v___y_1833_; uint8_t v___y_1834_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v___y_1831_, v___y_1790_, v___y_1791_);
v___y_1833_ = _res.v0;
v___y_1834_ = _res.v1;
}
lean_dec(v___y_1831_);
if (v___y_1834_ == 0)
{
lean_object* v___y_1835_; uint8_t v___y_1836_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v___y_1833_, v___y_1790_, v___y_1791_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
if (v___y_1836_ == 0)
{
if (lean_obj_tag(v___y_1835_) == 4)
{
lean_object* v_declName_1837_; 
v_declName_1837_ = lean_ctor_get(v___y_1835_, 0);
if (lean_obj_tag(v_declName_1837_) == 1)
{
lean_object* v_pre_1838_; 
v_pre_1838_ = lean_ctor_get(v_declName_1837_, 0);
if (lean_obj_tag(v_pre_1838_) == 0)
{
lean_object* v_us_1839_; lean_object* v_str_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; 
v_us_1839_ = lean_ctor_get(v___y_1835_, 1);
v_str_1840_ = lean_ctor_get(v_declName_1837_, 1);
v___x_1841_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__0));
v___x_1842_ = lean_string_dec_eq(v_str_1840_, v___x_1841_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1843_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__0));
v___x_1844_ = lean_string_dec_eq(v_str_1840_, v___x_1843_);
if (v___x_1844_ == 0)
{
lean_object* v___x_1845_; uint8_t v___x_1846_; 
v___x_1845_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__10));
v___x_1846_ = lean_string_dec_eq(v_str_1840_, v___x_1845_);
if (v___x_1846_ == 0)
{
lean_object* v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1));
v___x_1848_ = lean_string_dec_eq(v_str_1840_, v___x_1847_);
if (v___x_1848_ == 0)
{
lean_object* v___x_1849_; uint8_t v___x_1850_; 
v___x_1849_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4));
v___x_1850_ = lean_string_dec_eq(v_str_1840_, v___x_1849_);
if (v___x_1850_ == 0)
{
lean_object* v___x_1851_; uint8_t v___x_1852_; 
v___x_1851_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6));
v___x_1852_ = lean_string_dec_eq(v_str_1840_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9));
v___x_1854_ = lean_string_dec_eq(v_str_1840_, v___x_1853_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6));
v___x_1856_ = lean_string_dec_eq(v_str_1840_, v___x_1855_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3));
v___x_1858_ = lean_string_dec_eq(v_str_1840_, v___x_1857_);
if (v___x_1858_ == 0)
{
lean_object* v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0));
v___x_1860_ = lean_string_dec_eq(v_str_1840_, v___x_1859_);
if (v___x_1860_ == 0)
{
lean_object* v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3));
v___x_1862_ = lean_string_dec_eq(v_str_1840_, v___x_1861_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; uint8_t v___x_1864_; 
v___x_1863_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2));
v___x_1864_ = lean_string_dec_eq(v_str_1840_, v___x_1863_);
if (v___x_1864_ == 0)
{
lean_object* v___x_1865_; 
lean_dec(v_fst_1805_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___y_1835_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1865_, 0, _res.v0);
}
lean_dec_ref_known(v___y_1835_, 2);
v___y_1817_ = v___x_1865_;
goto v___jp_1816_;
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; uint8_t v___x_1870_; uint8_t v___x_1871_; uint8_t v___x_1872_; lean_object* v___x_1873_; 
lean_dec_ref(v___f_1827_);
lean_dec(v_snd_1810_);
v___x_1866_ = lean_unsigned_to_nat(8u);
v___x_1867_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__20));
v___x_1868_ = l_Lean_Expr_const___override(v___x_1867_, v_us_1839_);
v___x_1869_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1866_);
lean_ctor_set(v___x_1869_, 1, v___x_1811_);
lean_ctor_set(v___x_1869_, 2, v___x_1868_);
v___x_1870_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1871_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1872_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1869_, v_fst_1806_, v___x_1870_, v___x_1871_, v___x_1872_, v___x_1864_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1873_, 0, _res.v0);
}
v___y_1817_ = v___x_1873_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
lean_dec(v_fst_1805_);
v___x_1874_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1863_);
v___x_1875_ = l_Lean_Expr_const___override(v___x_1874_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1875_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1876_, 0, _res.v0);
}
lean_dec_ref(v___x_1875_);
v___y_1817_ = v___x_1876_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; uint8_t v___x_1881_; uint8_t v___x_1882_; uint8_t v___x_1883_; lean_object* v___x_1884_; 
lean_dec_ref(v___f_1827_);
lean_dec(v_fst_1809_);
v___x_1877_ = lean_unsigned_to_nat(4u);
v___x_1878_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__17));
v___x_1879_ = l_Lean_Expr_const___override(v___x_1878_, v_us_1839_);
v___x_1880_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1877_);
lean_ctor_set(v___x_1880_, 1, v___x_1811_);
lean_ctor_set(v___x_1880_, 2, v___x_1879_);
v___x_1881_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1882_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1883_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1880_, v_fst_1806_, v___x_1881_, v___x_1882_, v___x_1862_, v___x_1883_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1884_, 0, _res.v0);
}
v___y_1817_ = v___x_1884_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; 
lean_dec(v_fst_1805_);
v___x_1885_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1861_);
v___x_1886_ = l_Lean_Expr_const___override(v___x_1885_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1886_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1887_, 0, _res.v0);
}
lean_dec_ref(v___x_1886_);
v___y_1817_ = v___x_1887_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; uint8_t v___x_1893_; uint8_t v___x_1894_; lean_object* v___x_1895_; 
lean_dec_ref(v___f_1827_);
lean_dec(v_snd_1810_);
v___x_1888_ = lean_unsigned_to_nat(8u);
v___x_1889_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__26));
v___x_1890_ = l_Lean_Expr_const___override(v___x_1889_, v_us_1839_);
v___x_1891_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1891_, 0, v___x_1888_);
lean_ctor_set(v___x_1891_, 1, v___x_1811_);
lean_ctor_set(v___x_1891_, 2, v___x_1890_);
v___x_1892_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1893_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1894_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1891_, v_fst_1806_, v___x_1892_, v___x_1893_, v___x_1894_, v___x_1860_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1895_, 0, _res.v0);
}
v___y_1817_ = v___x_1895_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
lean_dec(v_fst_1805_);
v___x_1896_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1859_);
v___x_1897_ = l_Lean_Expr_const___override(v___x_1896_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1897_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1898_, 0, _res.v0);
}
lean_dec_ref(v___x_1897_);
v___y_1817_ = v___x_1898_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; uint8_t v___x_1903_; uint8_t v___x_1904_; uint8_t v___x_1905_; lean_object* v___x_1906_; 
lean_dec_ref(v___f_1827_);
lean_dec(v_fst_1809_);
v___x_1899_ = lean_unsigned_to_nat(4u);
v___x_1900_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__4));
v___x_1901_ = l_Lean_Expr_const___override(v___x_1900_, v_us_1839_);
v___x_1902_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1899_);
lean_ctor_set(v___x_1902_, 1, v___x_1811_);
lean_ctor_set(v___x_1902_, 2, v___x_1901_);
v___x_1903_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1904_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1905_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1902_, v_fst_1806_, v___x_1903_, v___x_1904_, v___x_1858_, v___x_1905_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1906_, 0, _res.v0);
}
v___y_1817_ = v___x_1906_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
lean_dec(v_fst_1805_);
v___x_1907_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1857_);
v___x_1908_ = l_Lean_Expr_const___override(v___x_1907_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1908_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1909_, 0, _res.v0);
}
lean_dec_ref(v___x_1908_);
v___y_1817_ = v___x_1909_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; uint8_t v___x_1914_; uint8_t v___x_1915_; uint8_t v___x_1916_; lean_object* v___x_1917_; 
lean_dec_ref(v___f_1827_);
lean_dec(v_fst_1808_);
v___x_1910_ = lean_unsigned_to_nat(2u);
v___x_1911_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__7));
v___x_1912_ = l_Lean_Expr_const___override(v___x_1911_, v_us_1839_);
v___x_1913_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1910_);
lean_ctor_set(v___x_1913_, 1, v___x_1811_);
lean_ctor_set(v___x_1913_, 2, v___x_1912_);
v___x_1914_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1915_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
v___x_1916_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1913_, v_fst_1806_, v___x_1914_, v___x_1856_, v___x_1915_, v___x_1916_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1917_, 0, _res.v0);
}
v___y_1817_ = v___x_1917_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_dec(v_fst_1805_);
v___x_1918_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1855_);
v___x_1919_ = l_Lean_Expr_const___override(v___x_1918_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1919_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1920_, 0, _res.v0);
}
lean_dec_ref(v___x_1919_);
v___y_1817_ = v___x_1920_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; uint8_t v___x_1925_; uint8_t v___x_1926_; lean_object* v___x_1927_; 
lean_dec_ref(v___f_1827_);
lean_dec(v_fst_1807_);
v___x_1921_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__10));
v___x_1922_ = l_Lean_Expr_const___override(v___x_1921_, v_us_1839_);
v___x_1923_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1812_);
lean_ctor_set(v___x_1923_, 1, v___x_1811_);
lean_ctor_set(v___x_1923_, 2, v___x_1922_);
v___x_1924_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1925_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
v___x_1926_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1923_, v_fst_1806_, v___x_1854_, v___x_1924_, v___x_1925_, v___x_1926_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1927_, 0, _res.v0);
}
v___y_1817_ = v___x_1927_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
lean_dec(v_fst_1805_);
v___x_1928_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1853_);
v___x_1929_ = l_Lean_Expr_const___override(v___x_1928_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1929_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1930_, 0, _res.v0);
}
lean_dec_ref(v___x_1929_);
v___y_1817_ = v___x_1930_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1931_; uint8_t v___x_1932_; uint8_t v___x_1933_; uint8_t v___x_1934_; uint8_t v___x_1935_; lean_object* v___x_1936_; 
lean_dec_ref(v___f_1827_);
v___x_1931_ = lean_box(4);
v___x_1932_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1933_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1934_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
v___x_1935_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1931_, v_fst_1806_, v___x_1932_, v___x_1933_, v___x_1934_, v___x_1935_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1936_, 0, _res.v0);
}
v___y_1817_ = v___x_1936_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; 
lean_dec(v_fst_1805_);
v___x_1937_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1851_);
v___x_1938_ = l_Lean_Expr_const___override(v___x_1937_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1938_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1939_, 0, _res.v0);
}
lean_dec_ref(v___x_1938_);
v___y_1817_ = v___x_1939_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1940_; uint8_t v___x_1941_; uint8_t v___x_1942_; uint8_t v___x_1943_; uint8_t v___x_1944_; lean_object* v___x_1945_; 
lean_dec_ref(v___f_1827_);
v___x_1940_ = lean_box(0);
v___x_1941_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1942_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1943_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
v___x_1944_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1940_, v_fst_1806_, v___x_1941_, v___x_1942_, v___x_1943_, v___x_1944_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1945_, 0, _res.v0);
}
v___y_1817_ = v___x_1945_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
lean_dec(v_fst_1805_);
v___x_1946_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1849_);
v___x_1947_ = l_Lean_Expr_const___override(v___x_1946_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1947_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1948_, 0, _res.v0);
}
lean_dec_ref(v___x_1947_);
v___y_1817_ = v___x_1948_;
goto v___jp_1816_;
}
}
}
else
{
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1949_; uint8_t v___x_1950_; uint8_t v___x_1951_; uint8_t v___x_1952_; uint8_t v___x_1953_; lean_object* v___x_1954_; 
lean_dec_ref(v___f_1827_);
v___x_1949_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___closed__0));
v___x_1950_ = lean_unbox(v_fst_1807_);
lean_dec(v_fst_1807_);
v___x_1951_ = lean_unbox(v_fst_1808_);
lean_dec(v_fst_1808_);
v___x_1952_ = lean_unbox(v_fst_1809_);
lean_dec(v_fst_1809_);
v___x_1953_ = lean_unbox(v_snd_1810_);
lean_dec(v_snd_1810_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1805_, v___x_1949_, v_fst_1806_, v___x_1950_, v___x_1951_, v___x_1952_, v___x_1953_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1954_, 0, _res.v0);
}
v___y_1817_ = v___x_1954_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; 
lean_dec(v_fst_1805_);
v___x_1955_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1847_);
v___x_1956_ = l_Lean_Expr_const___override(v___x_1955_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1956_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1957_, 0, _res.v0);
}
lean_dec_ref(v___x_1956_);
v___y_1817_ = v___x_1957_;
goto v___jp_1816_;
}
}
}
else
{
lean_dec(v_fst_1805_);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1958_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1806_, v___x_1812_, v___y_1835_, v___f_1827_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1958_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1959_, 0, _res.v0);
}
v___y_1817_ = v___x_1959_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
v___x_1960_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1845_);
v___x_1961_ = l_Lean_Expr_const___override(v___x_1960_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1961_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1962_, 0, _res.v0);
}
lean_dec_ref(v___x_1961_);
v___y_1817_ = v___x_1962_;
goto v___jp_1816_;
}
}
}
else
{
lean_dec(v_fst_1805_);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1963_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1806_, v___x_1812_, v___y_1835_, v___f_1827_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1963_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1964_, 0, _res.v0);
}
v___y_1817_ = v___x_1964_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
v___x_1965_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1843_);
v___x_1966_ = l_Lean_Expr_const___override(v___x_1965_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1966_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1967_, 0, _res.v0);
}
lean_dec_ref(v___x_1966_);
v___y_1817_ = v___x_1967_;
goto v___jp_1816_;
}
}
}
else
{
lean_dec(v_fst_1805_);
if (lean_obj_tag(v_us_1839_) == 0)
{
lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1968_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1806_, v___x_1812_, v___y_1835_, v___f_1827_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1968_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1969_, 0, _res.v0);
}
v___y_1817_ = v___x_1969_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
lean_inc(v_pre_1838_);
lean_inc(v_us_1839_);
lean_dec_ref_known(v___y_1835_, 2);
v___x_1970_ = l_Lean_Name_str___override(v_pre_1838_, v___x_1841_);
v___x_1971_ = l_Lean_Expr_const___override(v___x_1970_, v_us_1839_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___x_1971_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1972_, 0, _res.v0);
}
lean_dec_ref(v___x_1971_);
v___y_1817_ = v___x_1972_;
goto v___jp_1816_;
}
}
}
else
{
lean_object* v___x_1973_; 
lean_dec(v_fst_1805_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___y_1835_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1973_, 0, _res.v0);
}
lean_dec_ref_known(v___y_1835_, 2);
v___y_1817_ = v___x_1973_;
goto v___jp_1816_;
}
}
else
{
lean_object* v___x_1974_; 
lean_dec(v_fst_1805_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___y_1835_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1974_, 0, _res.v0);
}
lean_dec_ref_known(v___y_1835_, 2);
v___y_1817_ = v___x_1974_;
goto v___jp_1816_;
}
}
else
{
lean_object* v___x_1975_; 
lean_dec(v_fst_1805_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1827_, v_fst_1806_, v_fst_1807_, v_fst_1808_, v_fst_1809_, v_snd_1810_, v___y_1835_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___x_1975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1975_, 0, _res.v0);
}
lean_dec(v___y_1835_);
v___y_1817_ = v___x_1975_;
goto v___jp_1816_;
}
}
else
{
uint8_t v_tag_1976_; 
lean_dec_ref(v___f_1827_);
lean_dec_ref(v___x_1815_);
lean_dec(v_snd_1810_);
lean_dec(v_fst_1809_);
lean_dec(v_fst_1808_);
lean_dec(v_fst_1807_);
lean_dec(v_fst_1806_);
lean_dec(v_fst_1805_);
v_tag_1976_ = 1;
struct lean_results_1 _res = {v___y_1835_, v_tag_1976_};
return _res;
}
}
else
{
uint8_t v_tag_1977_; 
lean_dec_ref(v___f_1827_);
lean_dec_ref(v___x_1815_);
lean_dec(v_snd_1810_);
lean_dec(v_fst_1809_);
lean_dec(v_fst_1808_);
lean_dec(v_fst_1807_);
lean_dec(v_fst_1806_);
lean_dec(v_fst_1805_);
v_tag_1977_ = 1;
struct lean_results_1 _res = {v___y_1833_, v_tag_1977_};
return _res;
}
}
else
{
uint8_t v_tag_1978_; 
lean_dec_ref(v___f_1827_);
lean_dec_ref(v___x_1815_);
lean_dec(v_snd_1810_);
lean_dec(v_fst_1809_);
lean_dec(v_fst_1808_);
lean_dec(v_fst_1807_);
lean_dec(v_fst_1806_);
lean_dec(v_fst_1805_);
v_tag_1978_ = 1;
struct lean_results_1 _res = {v___y_1831_, v_tag_1978_};
return _res;
}
}
else
{
uint8_t v_tag_1979_; 
lean_dec_ref(v___f_1827_);
lean_dec_ref(v___x_1815_);
lean_dec(v_snd_1810_);
lean_dec(v_fst_1809_);
lean_dec(v_fst_1808_);
lean_dec(v_fst_1807_);
lean_dec(v_fst_1806_);
lean_dec(v_fst_1805_);
v_tag_1979_ = 1;
struct lean_results_1 _res = {v___y_1829_, v_tag_1979_};
return _res;
}
v___jp_1816_:
{
if (lean_ptr_tag(v___y_1817_) == 0)
{
lean_object* v_a_1818_; 
v_a_1818_ = lean_ctor_get(v___y_1817_, 0);
lean_inc(v_a_1818_);
lean_dec_ref_known(v___y_1817_, 1);
if (lean_obj_tag(v_a_1818_) == 0)
{
lean_object* v_a_1819_; uint8_t v_tag_1820_; 
lean_dec_ref(v___x_1815_);
v_a_1819_ = lean_ctor_get(v_a_1818_, 0);
lean_inc(v_a_1819_);
lean_dec_ref_known(v_a_1818_, 1);
v_tag_1820_ = 0;
struct lean_results_1 _res = {v_a_1819_, v_tag_1820_};
return _res;
}
else
{
lean_object* v_a_1821_; 
v_a_1821_ = lean_ctor_get(v_a_1818_, 0);
lean_inc(v_a_1821_);
lean_dec_ref_known(v_a_1818_, 1);
v_a_1786_ = v___x_1815_;
v_b_1787_ = v_a_1821_;
goto _start;
}
}
else
{
lean_object* v_a_1824_; uint8_t v_tag_1825_; 
lean_dec_ref(v___x_1815_);
v_a_1824_ = lean_ctor_get(v___y_1817_, 0);
lean_inc(v_a_1824_);
lean_dec_ref_known(v___y_1817_, 1);
v_tag_1825_ = 1;
struct lean_results_1 _res = {v_a_1824_, v_tag_1825_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___boxed(lean_object* v_a_1982_, lean_object* v_b_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(v_a_1982_, v_b_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
return v_res_1989_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1990_ = lean_unsigned_to_nat(1u);
v___x_1991_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_1992_ = lean_nat_add(v___x_1991_, v___x_1990_);
return v___x_1992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1(lean_object* v_ctorName_1993_, lean_object* v_cidx_1994_, lean_object* v_numFields_1995_, lean_object* v_numParams_1996_, uint8_t v___x_1997_, lean_object* v___f_1998_, lean_object* v_params_1999_, lean_object* v_x_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_){
_start:
{
lean_object* v___y_2007_; lean_object* v___y_2008_; lean_object* v_fields_2009_; lean_object* v_nextOffset_2010_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___y_2027_; uint8_t v___y_2028_; 
v___x_2014_ = lean_mk_empty_array_with_capacity(v_numFields_1995_);
v___x_2015_ = lean_unsigned_to_nat(0u);
v___x_2016_ = lean_nat_add(v_numParams_1996_, v_numFields_1995_);
v___x_2017_ = l_Array_toSubarray___redArg(v_params_1999_, v_numParams_1996_, v___x_2016_);
v___x_2018_ = lean_box(v___x_1997_);
v___x_2019_ = lean_box(v___x_1997_);
v___x_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2018_);
lean_ctor_set(v___x_2020_, 1, v___x_2019_);
v___x_2021_ = lean_box(v___x_1997_);
v___x_2022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2021_);
lean_ctor_set(v___x_2022_, 1, v___x_2020_);
v___x_2023_ = lean_box(v___x_1997_);
v___x_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2023_);
lean_ctor_set(v___x_2024_, 1, v___x_2022_);
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2015_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v___x_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2014_);
lean_ctor_set(v___x_2026_, 1, v___x_2025_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(v___x_2017_, v___x_2026_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_);
v___y_2027_ = _res.v0;
v___y_2028_ = _res.v1;
}
if (v___y_2028_ == 0)
{
lean_object* v_snd_2029_; lean_object* v_snd_2030_; lean_object* v_fst_2031_; lean_object* v_fst_2032_; lean_object* v_fst_2033_; lean_object* v_snd_2034_; lean_object* v___y_2036_; lean_object* v___y_2037_; lean_object* v_fields_2038_; lean_object* v_nextOffset_2039_; lean_object* v_fst_2045_; lean_object* v_snd_2046_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v_fields_2050_; lean_object* v_nextOffset_2051_; lean_object* v_fst_2057_; lean_object* v_snd_2058_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v_fields_2062_; lean_object* v_nextOffset_2063_; lean_object* v_fields_2070_; lean_object* v_nextIdx_2071_; lean_object* v___x_2083_; uint8_t v___x_2084_; 
v_snd_2029_ = lean_ctor_get(v___y_2027_, 1);
lean_inc(v_snd_2029_);
v_snd_2030_ = lean_ctor_get(v_snd_2029_, 1);
lean_inc(v_snd_2030_);
v_fst_2031_ = lean_ctor_get(v___y_2027_, 0);
lean_inc(v_fst_2031_);
lean_dec(v___y_2027_);
v_fst_2032_ = lean_ctor_get(v_snd_2029_, 0);
lean_inc(v_fst_2032_);
lean_dec(v_snd_2029_);
v_fst_2033_ = lean_ctor_get(v_snd_2030_, 0);
lean_inc(v_fst_2033_);
v_snd_2034_ = lean_ctor_get(v_snd_2030_, 1);
lean_inc(v_snd_2034_);
lean_dec(v_snd_2030_);
v_fst_2045_ = lean_ctor_get(v_snd_2034_, 0);
lean_inc(v_fst_2045_);
v_snd_2046_ = lean_ctor_get(v_snd_2034_, 1);
lean_inc(v_snd_2046_);
lean_dec(v_snd_2034_);
v_fst_2057_ = lean_ctor_get(v_snd_2046_, 0);
lean_inc(v_fst_2057_);
v_snd_2058_ = lean_ctor_get(v_snd_2046_, 1);
lean_inc(v_snd_2058_);
lean_dec(v_snd_2046_);
v___x_2083_ = l_Lean_Compiler_LCNF_numSpillObjs(v_fst_2032_);
v___x_2084_ = lean_nat_dec_lt(v___x_2015_, v___x_2083_);
lean_dec(v___x_2083_);
if (v___x_2084_ == 0)
{
v_fields_2070_ = v_fst_2031_;
v_nextIdx_2071_ = v_fst_2032_;
goto v___jp_2069_;
}
else
{
size_t v_sz_2085_; size_t v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; 
lean_dec(v_fst_2032_);
v_sz_2085_ = lean_array_size(v_fst_2031_);
v___x_2086_ = ((size_t)0ULL);
v___x_2087_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(v_sz_2085_, v___x_2086_, v_fst_2031_);
v___x_2088_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0);
v_fields_2070_ = v___x_2087_;
v_nextIdx_2071_ = v___x_2088_;
goto v___jp_2069_;
}
v___jp_2035_:
{
uint8_t v___x_2040_; 
v___x_2040_ = lean_unbox(v_fst_2033_);
lean_dec(v_fst_2033_);
if (v___x_2040_ == 0)
{
lean_dec_ref(v___f_1998_);
v___y_2007_ = v___y_2036_;
v___y_2008_ = v___y_2037_;
v_fields_2009_ = v_fields_2038_;
v_nextOffset_2010_ = v_nextOffset_2039_;
goto v___jp_2006_;
}
else
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v_fst_2043_; lean_object* v_snd_2044_; 
v___x_2041_ = lean_unsigned_to_nat(1u);
v___x_2042_ = lean_apply_3(v___f_1998_, v_fields_2038_, v___x_2041_, v_nextOffset_2039_);
v_fst_2043_ = lean_ctor_get(v___x_2042_, 0);
lean_inc(v_fst_2043_);
v_snd_2044_ = lean_ctor_get(v___x_2042_, 1);
lean_inc(v_snd_2044_);
lean_dec_ref(v___x_2042_);
v___y_2007_ = v___y_2036_;
v___y_2008_ = v___y_2037_;
v_fields_2009_ = v_fst_2043_;
v_nextOffset_2010_ = v_snd_2044_;
goto v___jp_2006_;
}
}
v___jp_2047_:
{
uint8_t v___x_2052_; 
v___x_2052_ = lean_unbox(v_fst_2045_);
lean_dec(v_fst_2045_);
if (v___x_2052_ == 0)
{
v___y_2036_ = v___y_2048_;
v___y_2037_ = v___y_2049_;
v_fields_2038_ = v_fields_2050_;
v_nextOffset_2039_ = v_nextOffset_2051_;
goto v___jp_2035_;
}
else
{
lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v_fst_2055_; lean_object* v_snd_2056_; 
v___x_2053_ = lean_unsigned_to_nat(2u);
lean_inc_ref(v___f_1998_);
v___x_2054_ = lean_apply_3(v___f_1998_, v_fields_2050_, v___x_2053_, v_nextOffset_2051_);
v_fst_2055_ = lean_ctor_get(v___x_2054_, 0);
lean_inc(v_fst_2055_);
v_snd_2056_ = lean_ctor_get(v___x_2054_, 1);
lean_inc(v_snd_2056_);
lean_dec_ref(v___x_2054_);
v___y_2036_ = v___y_2048_;
v___y_2037_ = v___y_2049_;
v_fields_2038_ = v_fst_2055_;
v_nextOffset_2039_ = v_snd_2056_;
goto v___jp_2035_;
}
}
v___jp_2059_:
{
uint8_t v___x_2064_; 
v___x_2064_ = lean_unbox(v_fst_2057_);
lean_dec(v_fst_2057_);
if (v___x_2064_ == 0)
{
v___y_2048_ = v___y_2060_;
v___y_2049_ = v___y_2061_;
v_fields_2050_ = v_fields_2062_;
v_nextOffset_2051_ = v_nextOffset_2063_;
goto v___jp_2047_;
}
else
{
lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v_fst_2067_; lean_object* v_snd_2068_; 
v___x_2065_ = lean_unsigned_to_nat(4u);
lean_inc_ref(v___f_1998_);
v___x_2066_ = lean_apply_3(v___f_1998_, v_fields_2062_, v___x_2065_, v_nextOffset_2063_);
v_fst_2067_ = lean_ctor_get(v___x_2066_, 0);
lean_inc(v_fst_2067_);
v_snd_2068_ = lean_ctor_get(v___x_2066_, 1);
lean_inc(v_snd_2068_);
lean_dec_ref(v___x_2066_);
v___y_2048_ = v___y_2060_;
v___y_2049_ = v___y_2061_;
v_fields_2050_ = v_fst_2067_;
v_nextOffset_2051_ = v_snd_2068_;
goto v___jp_2047_;
}
}
v___jp_2069_:
{
size_t v_sz_2072_; size_t v___x_2073_; lean_object* v___x_2074_; lean_object* v_fst_2075_; lean_object* v_snd_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; 
v_sz_2072_ = lean_array_size(v_fields_2070_);
v___x_2073_ = ((size_t)0ULL);
lean_inc(v_nextIdx_2071_);
v___x_2074_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(v_sz_2072_, v___x_2073_, v_fields_2070_, v_nextIdx_2071_);
v_fst_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_fst_2075_);
v_snd_2076_ = lean_ctor_get(v___x_2074_, 1);
lean_inc(v_snd_2076_);
lean_dec_ref(v___x_2074_);
v___x_2077_ = lean_nat_sub(v_snd_2076_, v_nextIdx_2071_);
lean_dec(v_snd_2076_);
v___x_2078_ = lean_unbox(v_snd_2058_);
lean_dec(v_snd_2058_);
if (v___x_2078_ == 0)
{
v___y_2060_ = v___x_2077_;
v___y_2061_ = v_nextIdx_2071_;
v_fields_2062_ = v_fst_2075_;
v_nextOffset_2063_ = v___x_2015_;
goto v___jp_2059_;
}
else
{
lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v_fst_2081_; lean_object* v_snd_2082_; 
v___x_2079_ = lean_unsigned_to_nat(8u);
lean_inc_ref(v___f_1998_);
v___x_2080_ = lean_apply_3(v___f_1998_, v_fst_2075_, v___x_2079_, v___x_2015_);
v_fst_2081_ = lean_ctor_get(v___x_2080_, 0);
lean_inc(v_fst_2081_);
v_snd_2082_ = lean_ctor_get(v___x_2080_, 1);
lean_inc(v_snd_2082_);
lean_dec_ref(v___x_2080_);
v___y_2060_ = v___x_2077_;
v___y_2061_ = v_nextIdx_2071_;
v_fields_2062_ = v_fst_2081_;
v_nextOffset_2063_ = v_snd_2082_;
goto v___jp_2059_;
}
}
}
else
{
uint8_t v_tag_2089_; 
lean_dec_ref(v___f_1998_);
lean_dec(v_cidx_1994_);
lean_dec(v_ctorName_1993_);
v_tag_2089_ = 1;
struct lean_results_1 _res = {v___y_2027_, v_tag_2089_};
return _res;
}
v___jp_2006_:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; uint8_t v_tag_2013_; 
v___x_2011_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2011_, 0, v_ctorName_1993_);
lean_ctor_set(v___x_2011_, 1, v_cidx_1994_);
lean_ctor_set(v___x_2011_, 2, v___y_2008_);
lean_ctor_set(v___x_2011_, 3, v___y_2007_);
lean_ctor_set(v___x_2011_, 4, v_nextOffset_2010_);
v___x_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2011_);
lean_ctor_set(v___x_2012_, 1, v_fields_2009_);
v_tag_2013_ = 0;
struct lean_results_1 _res = {v___x_2012_, v_tag_2013_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___boxed(lean_object* v_ctorName_2090_, lean_object* v_cidx_2091_, lean_object* v_numFields_2092_, lean_object* v_numParams_2093_, lean_object* v___x_2094_, lean_object* v___f_2095_, lean_object* v_params_2096_, lean_object* v_x_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
uint8_t v___x_11430__boxed_2103_; lean_object* v_res_2104_; 
v___x_11430__boxed_2103_ = lean_unbox(v___x_2094_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1(v_ctorName_2090_, v_cidx_2091_, v_numFields_2092_, v_numParams_2093_, v___x_11430__boxed_2103_, v___f_2095_, v_params_2096_, v_x_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v_res_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2104_, 0, _res.v0);
}
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2100_);
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec_ref(v_x_2097_);
lean_dec(v_numFields_2092_);
return v_res_2104_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0(void){
_start:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2105_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_2106_ = lean_unsigned_to_nat(66u);
v___x_2107_ = lean_unsigned_to_nat(231u);
v___x_2108_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0));
v___x_2109_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_2110_ = l_mkPanicMessageWithDecl(v___x_2109_, v___x_2108_, v___x_2107_, v___x_2106_, v___x_2105_);
return v___x_2110_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(lean_object* v_ctorName_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___f_2122_; lean_object* v___x_2123_; lean_object* v_env_2124_; uint8_t v___x_2125_; lean_object* v___x_2126_; 
v___f_2122_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__1));
v___x_2123_ = lean_st_ref_get(v_a_2114_);
v_env_2124_ = lean_ctor_get(v___x_2123_, 0);
lean_inc_ref(v_env_2124_);
lean_dec(v___x_2123_);
v___x_2125_ = 0;
v___x_2126_ = l_Lean_Environment_find_x3f(v_env_2124_, v_ctorName_2112_, v___x_2125_);
lean_dec_ref(v_env_2124_);
if (lean_obj_tag(v___x_2126_) == 1)
{
lean_object* v_val_2127_; 
v_val_2127_ = lean_ctor_get(v___x_2126_, 0);
lean_inc(v_val_2127_);
lean_dec_ref_known(v___x_2126_, 1);
if (lean_obj_tag(v_val_2127_) == 6)
{
lean_object* v_val_2128_; lean_object* v_toConstantVal_2129_; lean_object* v_cidx_2130_; lean_object* v_numParams_2131_; lean_object* v_numFields_2132_; lean_object* v_type_2133_; lean_object* v___x_2134_; lean_object* v___f_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___y_2139_; uint8_t v___y_2140_; 
v_val_2128_ = lean_ctor_get(v_val_2127_, 0);
lean_inc_ref(v_val_2128_);
lean_dec_ref_known(v_val_2127_, 1);
v_toConstantVal_2129_ = lean_ctor_get(v_val_2128_, 0);
lean_inc_ref(v_toConstantVal_2129_);
v_cidx_2130_ = lean_ctor_get(v_val_2128_, 2);
lean_inc(v_cidx_2130_);
v_numParams_2131_ = lean_ctor_get(v_val_2128_, 3);
lean_inc(v_numParams_2131_);
v_numFields_2132_ = lean_ctor_get(v_val_2128_, 4);
lean_inc(v_numFields_2132_);
lean_dec_ref(v_val_2128_);
v_type_2133_ = lean_ctor_get(v_toConstantVal_2129_, 2);
lean_inc_ref(v_type_2133_);
lean_dec_ref(v_toConstantVal_2129_);
v___x_2134_ = lean_box(v___x_2125_);
v___f_2135_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___boxed), 13, 6);
lean_closure_set(v___f_2135_, 0, v_ctorName_2112_);
lean_closure_set(v___f_2135_, 1, v_cidx_2130_);
lean_closure_set(v___f_2135_, 2, v_numFields_2132_);
lean_closure_set(v___f_2135_, 3, v_numParams_2131_);
lean_closure_set(v___f_2135_, 4, v___x_2134_);
lean_closure_set(v___f_2135_, 5, v___f_2122_);
v___x_2136_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8);
v___x_2137_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16);
v___x_2138_ = lean_st_mk_ref(v___x_2137_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__6___redArg(v_type_2133_, v___f_2135_, v___x_2125_, v___x_2125_, v___x_2136_, v___x_2138_, v_a_2113_, v_a_2114_);
v___y_2139_ = _res.v0;
v___y_2140_ = _res.v1;
}
if (v___y_2140_ == 0)
{
lean_object* v___x_2141_; uint8_t v_tag_2142_; 
v___x_2141_ = lean_st_ref_get(v___x_2138_);
lean_dec(v___x_2138_);
lean_dec(v___x_2141_);
v_tag_2142_ = 0;
struct lean_results_1 _res = {v___y_2139_, v_tag_2142_};
return _res;
}
else
{
lean_dec(v___x_2138_);
struct lean_results_1 _res = {v___y_2139_, v___y_2140_};
return _res;
}
}
else
{
lean_dec(v_val_2127_);
lean_dec(v_ctorName_2112_);
v___y_2117_ = v_a_2113_;
v___y_2118_ = v_a_2114_;
goto v___jp_2116_;
}
}
else
{
lean_dec(v___x_2126_);
lean_dec(v_ctorName_2112_);
v___y_2117_ = v_a_2113_;
v___y_2118_ = v_a_2114_;
goto v___jp_2116_;
}
v___jp_2116_:
{
lean_object* v___x_2119_; 
v___x_2119_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(v___x_2119_, v___y_2117_, v___y_2118_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___boxed(lean_object* v_ctorName_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v_res_2147_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(v_ctorName_2143_, v_a_2144_, v_a_2145_);
v_res_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2147_, 0, _res.v0);
}
lean_dec(v_a_2145_);
lean_dec_ref(v_a_2144_);
return v_res_2147_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3(lean_object* v_inst_2148_, lean_object* v_R_2149_, lean_object* v_a_2150_, lean_object* v_b_2151_, lean_object* v_c_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(v_a_2150_, v_b_2151_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___boxed(lean_object* v_inst_2160_, lean_object* v_R_2161_, lean_object* v_a_2162_, lean_object* v_b_2163_, lean_object* v_c_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v_res_2170_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3(v_inst_2160_, v_R_2161_, v_a_2162_, v_b_2163_, v_c_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_);
v_res_2170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2170_, 0, _res.v0);
}
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
return v_res_2170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setCtorLayout(lean_object* v_ctorName_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_){
_start:
{
lean_object* v___x_2175_; lean_object* v_env_2176_; lean_object* v___x_2177_; lean_object* v_toEnvExtension_2178_; lean_object* v_asyncMode_2179_; uint8_t v___x_2180_; lean_object* v___x_2181_; 
v___x_2175_ = lean_st_ref_get(v_a_2173_);
v_env_2176_ = lean_ctor_get(v___x_2175_, 0);
lean_inc_ref(v_env_2176_);
lean_dec(v___x_2175_);
v___x_2177_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt;
v_toEnvExtension_2178_ = lean_ctor_get(v___x_2177_, 0);
v_asyncMode_2179_ = lean_ctor_get(v_toEnvExtension_2178_, 2);
v___x_2180_ = 0;
lean_inc(v_ctorName_2171_);
v___x_2181_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_2177_, v_env_2176_, v_ctorName_2171_, v_asyncMode_2179_, v___x_2180_);
lean_dec_ref(v_env_2176_);
if (!lean_is_scalar(v___x_2181_))
{
lean_object* v___x_2211_; uint8_t v_tag_2212_; 
lean_dec_ref_known(v___x_2181_, 1);
lean_dec(v_ctorName_2171_);
v___x_2211_ = lean_box(0);
v_tag_2212_ = 0;
struct lean_results_1 _res = {v___x_2211_, v_tag_2212_};
return _res;
}
else
{
uint8_t v___x_2182_; lean_object* v___y_2183_; uint8_t v___y_2184_; 
v___x_2182_ = 0;
lean_inc(v_ctorName_2171_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(v_ctorName_2171_, v_a_2172_, v_a_2173_);
v___y_2183_ = _res.v0;
v___y_2184_ = _res.v1;
}
if (v___y_2184_ == 0)
{
lean_object* v___y_2185_; uint8_t v___y_2186_; 
lean_inc(v___y_2183_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(v___y_2183_, v_a_2172_, v_a_2173_);
v___y_2185_ = _res.v0;
v___y_2186_ = _res.v1;
}
if (v___y_2186_ == 0)
{
lean_object* v___x_2187_; lean_object* v_env_2188_; lean_object* v_nextMacroScope_2189_; lean_object* v_ngen_2190_; lean_object* v_auxDeclNGen_2191_; lean_object* v_traceState_2192_; lean_object* v_recordedDeps_2193_; lean_object* v_messages_2194_; lean_object* v_infoState_2195_; lean_object* v_snapshotTasks_2196_; lean_object* v___x_2198_; uint8_t v_isShared_2199_; uint8_t v_isSharedCheck_2208_; 
lean_dec(v___y_2185_);
v___x_2187_ = lean_st_ref_take(v_a_2173_);
v_env_2188_ = lean_ctor_get(v___x_2187_, 0);
v_nextMacroScope_2189_ = lean_ctor_get(v___x_2187_, 1);
v_ngen_2190_ = lean_ctor_get(v___x_2187_, 2);
v_auxDeclNGen_2191_ = lean_ctor_get(v___x_2187_, 3);
v_traceState_2192_ = lean_ctor_get(v___x_2187_, 4);
v_recordedDeps_2193_ = lean_ctor_get(v___x_2187_, 6);
v_messages_2194_ = lean_ctor_get(v___x_2187_, 7);
v_infoState_2195_ = lean_ctor_get(v___x_2187_, 8);
v_snapshotTasks_2196_ = lean_ctor_get(v___x_2187_, 9);
v_isSharedCheck_2208_ = !lean_is_exclusive(v___x_2187_);
if (v_isSharedCheck_2208_ == 0)
{
lean_object* v_unused_2209_; 
v_unused_2209_ = lean_ctor_get(v___x_2187_, 5);
lean_dec(v_unused_2209_);
v___x_2198_ = v___x_2187_;
v_isShared_2199_ = v_isSharedCheck_2208_;
goto v_resetjp_2197_;
}
else
{
lean_inc(v_snapshotTasks_2196_);
lean_inc(v_infoState_2195_);
lean_inc(v_messages_2194_);
lean_inc(v_recordedDeps_2193_);
lean_inc(v_traceState_2192_);
lean_inc(v_auxDeclNGen_2191_);
lean_inc(v_ngen_2190_);
lean_inc(v_nextMacroScope_2189_);
lean_inc(v_env_2188_);
lean_dec(v___x_2187_);
v___x_2198_ = lean_box(0);
v_isShared_2199_ = v_isSharedCheck_2208_;
goto v_resetjp_2197_;
}
v_resetjp_2197_:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2200_ = lean_box(0);
v___x_2201_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2177_, v_env_2188_, v_ctorName_2171_, v___y_2183_, v___x_2182_);
v___x_2202_ = lean_obj_once(&l_Lean_Compiler_LCNF_setImpureType___closed__1, &l_Lean_Compiler_LCNF_setImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_setImpureType___closed__1);
if (v_isShared_2199_ == 0)
{
lean_ctor_set(v___x_2198_, 5, v___x_2202_);
lean_ctor_set(v___x_2198_, 0, v___x_2201_);
v___x_2204_ = v___x_2198_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v___x_2201_);
lean_ctor_set(v_reuseFailAlloc_2207_, 1, v_nextMacroScope_2189_);
lean_ctor_set(v_reuseFailAlloc_2207_, 2, v_ngen_2190_);
lean_ctor_set(v_reuseFailAlloc_2207_, 3, v_auxDeclNGen_2191_);
lean_ctor_set(v_reuseFailAlloc_2207_, 4, v_traceState_2192_);
lean_ctor_set(v_reuseFailAlloc_2207_, 5, v___x_2202_);
lean_ctor_set(v_reuseFailAlloc_2207_, 6, v_recordedDeps_2193_);
lean_ctor_set(v_reuseFailAlloc_2207_, 7, v_messages_2194_);
lean_ctor_set(v_reuseFailAlloc_2207_, 8, v_infoState_2195_);
lean_ctor_set(v_reuseFailAlloc_2207_, 9, v_snapshotTasks_2196_);
v___x_2204_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; uint8_t v_tag_2206_; 
v___x_2205_ = lean_st_ref_put(v_a_2173_, v___x_2204_);
v_tag_2206_ = 0;
struct lean_results_1 _res = {v___x_2200_, v_tag_2206_};
return _res;
}
}
}
else
{
lean_dec(v___y_2183_);
lean_dec(v_ctorName_2171_);
struct lean_results_1 _res = {v___y_2185_, v___y_2186_};
return _res;
}
}
else
{
uint8_t v_tag_2210_; 
lean_dec(v_ctorName_2171_);
v_tag_2210_ = 1;
struct lean_results_1 _res = {v___y_2183_, v_tag_2210_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setCtorLayout___boxed(lean_object* v_ctorName_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_){
_start:
{
lean_object* v_res_2217_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setCtorLayout(v_ctorName_2213_, v_a_2214_, v_a_2215_);
v_res_2217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2217_, 0, _res.v0);
}
lean_dec(v_a_2215_);
lean_dec_ref(v_a_2214_);
return v_res_2217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getCtorLayout(lean_object* v_ctorName_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_){
_start:
{
lean_object* v___x_2222_; lean_object* v_env_2223_; lean_object* v___x_2224_; lean_object* v_toEnvExtension_2225_; lean_object* v_asyncMode_2226_; uint8_t v___x_2227_; lean_object* v___x_2228_; 
v___x_2222_ = lean_st_ref_get(v_a_2220_);
v_env_2223_ = lean_ctor_get(v___x_2222_, 0);
lean_inc_ref(v_env_2223_);
lean_dec(v___x_2222_);
v___x_2224_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt;
v_toEnvExtension_2225_ = lean_ctor_get(v___x_2224_, 0);
v_asyncMode_2226_ = lean_ctor_get(v_toEnvExtension_2225_, 2);
v___x_2227_ = 0;
lean_inc(v_ctorName_2218_);
v___x_2228_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_2224_, v_env_2223_, v_ctorName_2218_, v_asyncMode_2226_, v___x_2227_);
lean_dec_ref(v_env_2223_);
if (lean_obj_tag(v___x_2228_) == 1)
{
lean_object* v_val_2229_; uint8_t v_tag_2230_; 
lean_dec(v_ctorName_2218_);
v_val_2229_ = lean_ctor_get(v___x_2228_, 0);
lean_inc(v_val_2229_);
lean_dec_ref_known(v___x_2228_, 1);
v_tag_2230_ = 0;
struct lean_results_1 _res = {v_val_2229_, v_tag_2230_};
return _res;
}
else
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
lean_dec(v___x_2228_);
v___x_2231_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__1, &l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1);
v___x_2232_ = l_Lean_MessageData_ofName(v_ctorName_2218_);
v___x_2233_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2231_);
lean_ctor_set(v___x_2233_, 1, v___x_2232_);
v___x_2234_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__3, &l_Lean_Compiler_LCNF_nameToImpureType___closed__3_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__3);
v___x_2235_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2233_);
lean_ctor_set(v___x_2235_, 1, v___x_2234_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v___x_2235_, v_a_2219_, v_a_2220_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getCtorLayout___boxed(lean_object* v_ctorName_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_){
_start:
{
lean_object* v_res_2242_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_ctorName_2238_, v_a_2239_, v_a_2240_);
v_res_2242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2242_, 0, _res.v0);
}
lean_dec(v_a_2240_);
lean_dec_ref(v_a_2239_);
return v_res_2242_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(lean_object* v_as_2243_, size_t v_sz_2244_, size_t v_i_2245_, lean_object* v_b_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
uint8_t v___x_2250_; 
v___x_2250_ = lean_usize_dec_lt(v_i_2245_, v_sz_2244_);
if (v___x_2250_ == 0)
{
uint8_t v_tag_2251_; 
v_tag_2251_ = 0;
struct lean_results_1 _res = {v_b_2246_, v_tag_2251_};
return _res;
}
else
{
lean_object* v___x_2252_; lean_object* v_a_2253_; lean_object* v___y_2254_; uint8_t v___y_2255_; 
v___x_2252_ = lean_box(0);
v_a_2253_ = lean_array_uget_borrowed(v_as_2243_, v_i_2245_);
lean_inc(v_a_2253_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setHasTrivialStructure_x3f(v_a_2253_, v___y_2247_, v___y_2248_);
v___y_2254_ = _res.v0;
v___y_2255_ = _res.v1;
}
if (v___y_2255_ == 0)
{
lean_object* v___y_2256_; uint8_t v___y_2257_; 
lean_dec(v___y_2254_);
lean_inc(v_a_2253_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f(v_a_2253_, v___y_2247_, v___y_2248_);
v___y_2256_ = _res.v0;
v___y_2257_ = _res.v1;
}
if (v___y_2257_ == 0)
{
size_t v___x_2258_; size_t v___x_2259_; 
lean_dec(v___y_2256_);
v___x_2258_ = ((size_t)1ULL);
v___x_2259_ = lean_usize_add(v_i_2245_, v___x_2258_);
v_i_2245_ = v___x_2259_;
v_b_2246_ = v___x_2252_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2256_, v___y_2257_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2254_, v___y_2255_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2___boxed(lean_object* v_as_2262_, lean_object* v_sz_2263_, lean_object* v_i_2264_, lean_object* v_b_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_){
_start:
{
size_t v_sz_boxed_2269_; size_t v_i_boxed_2270_; lean_object* v_res_2271_; 
v_sz_boxed_2269_ = lean_unbox_usize(v_sz_2263_);
lean_dec(v_sz_2263_);
v_i_boxed_2270_ = lean_unbox_usize(v_i_2264_);
lean_dec(v_i_2264_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(v_as_2262_, v_sz_boxed_2269_, v_i_boxed_2270_, v_b_2265_, v___y_2266_, v___y_2267_);
v_res_2271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2271_, 0, _res.v0);
}
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
lean_dec_ref(v_as_2262_);
return v_res_2271_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(uint8_t v_a_2272_, lean_object* v_as_x27_2273_, lean_object* v_b_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
if (!lean_is_scalar(v_as_x27_2273_))
{
lean_object* v_head_2279_; lean_object* v_tail_2280_; lean_object* v___x_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; 
v_head_2279_ = lean_ctor_get(v_as_x27_2273_, 0);
v_tail_2280_ = lean_ctor_get(v_as_x27_2273_, 1);
v___x_2281_ = lean_box(0);
lean_inc(v_head_2279_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setOtherDeclMonoType(v_head_2279_, v___y_2275_, v___y_2276_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
if (v___y_2283_ == 0)
{
lean_dec(v___y_2282_);
if (v_a_2272_ == 0)
{
lean_object* v___y_2284_; uint8_t v___y_2285_; 
lean_inc(v_head_2279_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setCtorLayout(v_head_2279_, v___y_2275_, v___y_2276_);
v___y_2284_ = _res.v0;
v___y_2285_ = _res.v1;
}
if (v___y_2285_ == 0)
{
lean_dec(v___y_2284_);
v_as_x27_2273_ = v_tail_2280_;
v_b_2274_ = v___x_2281_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2284_, v___y_2285_};
return _res;
}
}
else
{
v_as_x27_2273_ = v_tail_2280_;
v_b_2274_ = v___x_2281_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_2282_, v___y_2283_};
return _res;
}
}
else
{
uint8_t v_tag_2278_; 
v_tag_2278_ = 0;
struct lean_results_1 _res = {v_b_2274_, v_tag_2278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg___boxed(lean_object* v_a_2290_, lean_object* v_as_x27_2291_, lean_object* v_b_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_){
_start:
{
uint8_t v_a_6234__boxed_2296_; lean_object* v_res_2297_; 
v_a_6234__boxed_2296_ = lean_unbox(v_a_2290_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(v_a_6234__boxed_2296_, v_as_x27_2291_, v_b_2292_, v___y_2293_, v___y_2294_);
v_res_2297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2297_, 0, _res.v0);
}
lean_dec(v___y_2294_);
lean_dec_ref(v___y_2293_);
lean_dec(v_as_x27_2291_);
return v_res_2297_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2299_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__0));
v___x_2300_ = l_Lean_stringToMessageData(v___x_2299_);
return v___x_2300_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2302_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__2));
v___x_2303_ = l_Lean_stringToMessageData(v___x_2302_);
return v___x_2303_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5(void){
_start:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2305_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__4));
v___x_2306_ = l_Lean_stringToMessageData(v___x_2305_);
return v___x_2306_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2308_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__6));
v___x_2309_ = l_Lean_stringToMessageData(v___x_2308_);
return v___x_2309_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9(void){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__8));
v___x_2312_ = l_Lean_stringToMessageData(v___x_2311_);
return v___x_2312_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11(void){
_start:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2314_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__10));
v___x_2315_ = l_Lean_stringToMessageData(v___x_2314_);
return v___x_2315_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13(void){
_start:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2317_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__12));
v___x_2318_ = l_Lean_stringToMessageData(v___x_2317_);
return v___x_2318_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15(void){
_start:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2320_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__14));
v___x_2321_ = l_Lean_stringToMessageData(v___x_2320_);
return v___x_2321_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17(void){
_start:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2323_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__16));
v___x_2324_ = l_Lean_stringToMessageData(v___x_2323_);
return v___x_2324_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19(void){
_start:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; 
v___x_2326_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__18));
v___x_2327_ = l_Lean_stringToMessageData(v___x_2326_);
return v___x_2327_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21(void){
_start:
{
lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2329_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__20));
v___x_2330_ = l_Lean_stringToMessageData(v___x_2329_);
return v___x_2330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(lean_object* v_msg_2331_, lean_object* v_declHint_2332_, lean_object* v___y_2333_){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v_env_2337_; uint8_t v___x_2338_; 
v___x_2335_ = lean_box(0);
v___x_2336_ = lean_st_ref_get(v___y_2333_);
v_env_2337_ = lean_ctor_get(v___x_2336_, 0);
lean_inc_ref(v_env_2337_);
lean_dec(v___x_2336_);
v___x_2338_ = l_Lean_Name_isAnonymous(v_declHint_2332_);
if (v___x_2338_ == 0)
{
uint8_t v_isExporting_2339_; 
v_isExporting_2339_ = lean_ctor_get_uint8(v_env_2337_, sizeof(void*)*13);
if (v_isExporting_2339_ == 0)
{
uint8_t v_tag_2340_; 
lean_dec_ref(v_env_2337_);
lean_dec(v_declHint_2332_);
v_tag_2340_ = 0;
struct lean_results_1 _res = {v_msg_2331_, v_tag_2340_};
return _res;
}
else
{
lean_object* v___x_2341_; uint8_t v___x_2342_; 
lean_inc_ref(v_env_2337_);
v___x_2341_ = l_Lean_Environment_setExporting(v_env_2337_, v___x_2338_);
v___x_2342_ = l_Lean_Environment_contains(v___x_2341_, v_declHint_2332_, v_isExporting_2339_);
if (v___x_2342_ == 0)
{
uint8_t v_tag_2343_; 
lean_dec_ref(v___x_2341_);
lean_dec_ref(v_env_2337_);
lean_dec(v_declHint_2332_);
v_tag_2343_ = 0;
struct lean_results_1 _res = {v_msg_2331_, v_tag_2343_};
return _res;
}
else
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v_c_2349_; lean_object* v___x_2350_; 
v___x_2344_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1);
v___x_2345_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2);
v___x_2346_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2341_);
v___x_2347_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2341_);
lean_ctor_set(v___x_2347_, 1, v___x_2344_);
lean_ctor_set(v___x_2347_, 2, v___x_2345_);
lean_ctor_set(v___x_2347_, 3, v___x_2346_);
lean_inc(v_declHint_2332_);
v___x_2348_ = l_Lean_MessageData_ofConstName(v_declHint_2332_, v___x_2338_);
v_c_2349_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2349_, 0, v___x_2347_);
lean_ctor_set(v_c_2349_, 1, v___x_2348_);
v___x_2350_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2341_, v_declHint_2332_);
lean_dec_ref(v___x_2341_);
if (!lean_is_scalar(v___x_2350_))
{
lean_object* v_val_2358_; lean_object* v___x_2359_; lean_object* v_modules_2360_; lean_object* v_moduleNames_2361_; lean_object* v_mod_2362_; uint8_t v___x_2375_; 
v_val_2358_ = lean_ctor_get(v___x_2350_, 0);
lean_inc(v_val_2358_);
lean_dec_ref_known(v___x_2350_, 1);
v___x_2359_ = l_Lean_Environment_header(v_env_2337_);
lean_dec_ref(v_env_2337_);
v_modules_2360_ = lean_ctor_get(v___x_2359_, 3);
lean_inc_ref(v_modules_2360_);
v_moduleNames_2361_ = lean_ctor_get(v___x_2359_, 4);
lean_inc_ref(v_moduleNames_2361_);
lean_dec_ref(v___x_2359_);
v_mod_2362_ = lean_array_get(v___x_2335_, v_moduleNames_2361_, v_val_2358_);
lean_dec_ref(v_moduleNames_2361_);
v___x_2375_ = l_Lean_isPrivateName(v_declHint_2332_);
lean_dec(v_declHint_2332_);
if (v___x_2375_ == 0)
{
lean_object* v___x_2376_; uint8_t v___x_2377_; 
v___x_2376_ = lean_array_get_size(v_modules_2360_);
v___x_2377_ = lean_nat_dec_lt(v_val_2358_, v___x_2376_);
if (v___x_2377_ == 0)
{
lean_dec_ref(v_modules_2360_);
lean_dec(v_val_2358_);
goto v___jp_2363_;
}
else
{
lean_object* v___x_2378_; lean_object* v_toImport_2379_; uint8_t v_isExported_2380_; 
v___x_2378_ = lean_array_fget(v_modules_2360_, v_val_2358_);
lean_dec(v_val_2358_);
lean_dec_ref(v_modules_2360_);
v_toImport_2379_ = lean_ctor_get(v___x_2378_, 0);
lean_inc_ref(v_toImport_2379_);
lean_dec(v___x_2378_);
v_isExported_2380_ = lean_ctor_get_uint8(v_toImport_2379_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2379_);
if (v_isExported_2380_ == 0)
{
goto v___jp_2363_;
}
else
{
lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; uint8_t v_tag_2394_; 
v___x_2381_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11);
v___x_2382_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2381_);
lean_ctor_set(v___x_2382_, 1, v_c_2349_);
v___x_2383_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13);
v___x_2384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2382_);
lean_ctor_set(v___x_2384_, 1, v___x_2383_);
v___x_2385_ = l_Lean_MessageData_ofName(v_mod_2362_);
lean_inc_ref(v___x_2385_);
v___x_2386_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2384_);
lean_ctor_set(v___x_2386_, 1, v___x_2385_);
v___x_2387_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15);
v___x_2388_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2386_);
lean_ctor_set(v___x_2388_, 1, v___x_2387_);
v___x_2389_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2388_);
lean_ctor_set(v___x_2389_, 1, v___x_2385_);
v___x_2390_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17);
v___x_2391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2389_);
lean_ctor_set(v___x_2391_, 1, v___x_2390_);
v___x_2392_ = l_Lean_MessageData_note(v___x_2391_);
v___x_2393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2393_, 0, v_msg_2331_);
lean_ctor_set(v___x_2393_, 1, v___x_2392_);
v_tag_2394_ = 0;
struct lean_results_1 _res = {v___x_2393_, v_tag_2394_};
return _res;
}
}
}
else
{
lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; uint8_t v_tag_2405_; 
lean_dec_ref(v_modules_2360_);
lean_dec(v_val_2358_);
v___x_2395_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_2396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
lean_ctor_set(v___x_2396_, 1, v_c_2349_);
v___x_2397_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19);
v___x_2398_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2396_);
lean_ctor_set(v___x_2398_, 1, v___x_2397_);
v___x_2399_ = l_Lean_MessageData_ofName(v_mod_2362_);
v___x_2400_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___x_2398_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
v___x_2401_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21);
v___x_2402_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2400_);
lean_ctor_set(v___x_2402_, 1, v___x_2401_);
v___x_2403_ = l_Lean_MessageData_note(v___x_2402_);
v___x_2404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2404_, 0, v_msg_2331_);
lean_ctor_set(v___x_2404_, 1, v___x_2403_);
v_tag_2405_ = 0;
struct lean_results_1 _res = {v___x_2404_, v_tag_2405_};
return _res;
}
v___jp_2363_:
{
lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v_tag_2374_; 
v___x_2364_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5);
v___x_2365_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2364_);
lean_ctor_set(v___x_2365_, 1, v_c_2349_);
v___x_2366_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7);
v___x_2367_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2365_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
v___x_2368_ = l_Lean_MessageData_ofName(v_mod_2362_);
v___x_2369_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2367_);
lean_ctor_set(v___x_2369_, 1, v___x_2368_);
v___x_2370_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9);
v___x_2371_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2369_);
lean_ctor_set(v___x_2371_, 1, v___x_2370_);
v___x_2372_ = l_Lean_MessageData_note(v___x_2371_);
v___x_2373_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2373_, 0, v_msg_2331_);
lean_ctor_set(v___x_2373_, 1, v___x_2372_);
v_tag_2374_ = 0;
struct lean_results_1 _res = {v___x_2373_, v_tag_2374_};
return _res;
}
}
else
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; uint8_t v_tag_2357_; 
lean_dec_ref(v_env_2337_);
lean_dec(v_declHint_2332_);
v___x_2351_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_2352_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2352_, 0, v___x_2351_);
lean_ctor_set(v___x_2352_, 1, v_c_2349_);
v___x_2353_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_2354_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2352_);
lean_ctor_set(v___x_2354_, 1, v___x_2353_);
v___x_2355_ = l_Lean_MessageData_note(v___x_2354_);
v___x_2356_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2356_, 0, v_msg_2331_);
lean_ctor_set(v___x_2356_, 1, v___x_2355_);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v___x_2356_, v_tag_2357_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2406_; 
lean_dec_ref(v_env_2337_);
lean_dec(v_declHint_2332_);
v_tag_2406_ = 0;
struct lean_results_1 _res = {v_msg_2331_, v_tag_2406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_msg_2407_, lean_object* v_declHint_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_res_2411_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(v_msg_2407_, v_declHint_2408_, v___y_2409_);
v_res_2411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2411_, 0, _res.v0);
}
lean_dec(v___y_2409_);
return v_res_2411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(lean_object* v_msg_2412_, lean_object* v_declHint_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
lean_object* v___y_2417_; uint8_t v___y_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; uint8_t v_tag_2421_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(v_msg_2412_, v_declHint_2413_, v___y_2415_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
v___x_2419_ = l_Lean_unknownIdentifierMessageTag;
v___x_2420_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v___y_2417_);
v_tag_2421_ = 0;
struct lean_results_1 _res = {v___x_2420_, v_tag_2421_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8___boxed(lean_object* v_msg_2422_, lean_object* v_declHint_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_){
_start:
{
lean_object* v_res_2427_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(v_msg_2422_, v_declHint_2423_, v___y_2424_, v___y_2425_);
v_res_2427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2427_, 0, _res.v0);
}
lean_dec(v___y_2425_);
lean_dec_ref(v___y_2424_);
return v_res_2427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(lean_object* v_ref_2428_, lean_object* v_msg_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_){
_start:
{
lean_object* v_toCold_2433_; lean_object* v_currRecDepth_2434_; lean_object* v_ref_2435_; uint16_t v_optionFlags_2436_; uint8_t v_suppressElabErrors_2437_; uint8_t v_checkDeprecated_2438_; uint8_t v_isRecordingDeps_2439_; lean_object* v_ref_2440_; lean_object* v___x_2441_; lean_object* v___y_2442_; uint8_t v___y_2443_; 
v_toCold_2433_ = lean_ctor_get(v___y_2430_, 0);
v_currRecDepth_2434_ = lean_ctor_get(v___y_2430_, 1);
v_ref_2435_ = lean_ctor_get(v___y_2430_, 2);
v_optionFlags_2436_ = lean_ctor_get_uint16(v___y_2430_, sizeof(void*)*3);
v_suppressElabErrors_2437_ = lean_ctor_get_uint8(v___y_2430_, sizeof(void*)*3 + 2);
v_checkDeprecated_2438_ = lean_ctor_get_uint8(v___y_2430_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2439_ = lean_ctor_get_uint8(v___y_2430_, sizeof(void*)*3 + 4);
v_ref_2440_ = l_Lean_replaceRef(v_ref_2428_, v_ref_2435_);
lean_inc(v_currRecDepth_2434_);
lean_inc_ref(v_toCold_2433_);
v___x_2441_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2441_, 0, v_toCold_2433_);
lean_ctor_set(v___x_2441_, 1, v_currRecDepth_2434_);
lean_ctor_set(v___x_2441_, 2, v_ref_2440_);
lean_ctor_set_uint16(v___x_2441_, sizeof(void*)*3, v_optionFlags_2436_);
lean_ctor_set_uint8(v___x_2441_, sizeof(void*)*3 + 2, v_suppressElabErrors_2437_);
lean_ctor_set_uint8(v___x_2441_, sizeof(void*)*3 + 3, v_checkDeprecated_2438_);
lean_ctor_set_uint8(v___x_2441_, sizeof(void*)*3 + 4, v_isRecordingDeps_2439_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v_msg_2429_, v___x_2441_, v___y_2431_);
v___y_2442_ = _res.v0;
v___y_2443_ = _res.v1;
}
lean_dec_ref_known(v___x_2441_, 3);
struct lean_results_1 _res = {v___y_2442_, v___y_2443_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg___boxed(lean_object* v_ref_2444_, lean_object* v_msg_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_){
_start:
{
lean_object* v_res_2449_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(v_ref_2444_, v_msg_2445_, v___y_2446_, v___y_2447_);
v_res_2449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2449_, 0, _res.v0);
}
lean_dec(v___y_2447_);
lean_dec_ref(v___y_2446_);
lean_dec(v_ref_2444_);
return v_res_2449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(lean_object* v_ref_2450_, lean_object* v_msg_2451_, lean_object* v_declHint_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_){
_start:
{
lean_object* v___y_2456_; uint8_t v___y_2457_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(v_msg_2451_, v_declHint_2452_, v___y_2453_, v___y_2454_);
v___y_2456_ = _res.v0;
v___y_2457_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(v_ref_2450_, v___y_2456_, v___y_2453_, v___y_2454_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object* v_ref_2460_, lean_object* v_msg_2461_, lean_object* v_declHint_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_){
_start:
{
lean_object* v_res_2466_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(v_ref_2460_, v_msg_2461_, v_declHint_2462_, v___y_2463_, v___y_2464_);
v_res_2466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2466_, 0, _res.v0);
}
lean_dec(v___y_2464_);
lean_dec_ref(v___y_2463_);
lean_dec(v_ref_2460_);
return v_res_2466_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2468_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_2469_ = l_Lean_stringToMessageData(v___x_2468_);
return v___x_2469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_2470_, lean_object* v_constName_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_){
_start:
{
lean_object* v___x_2475_; uint8_t v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; 
v___x_2475_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_2476_ = 0;
lean_inc(v_constName_2471_);
v___x_2477_ = l_Lean_MessageData_ofConstName(v_constName_2471_, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2475_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v___x_2479_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__1, &l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1);
v___x_2480_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2478_);
lean_ctor_set(v___x_2480_, 1, v___x_2479_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(v_ref_2470_, v___x_2480_, v_constName_2471_, v___y_2472_, v___y_2473_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_2483_, lean_object* v_constName_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_){
_start:
{
lean_object* v_res_2488_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(v_ref_2483_, v_constName_2484_, v___y_2485_, v___y_2486_);
v_res_2488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2488_, 0, _res.v0);
}
lean_dec(v___y_2486_);
lean_dec_ref(v___y_2485_);
lean_dec(v_ref_2483_);
return v_res_2488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(lean_object* v_constName_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
lean_object* v_ref_2493_; 
v_ref_2493_ = lean_ctor_get(v___y_2490_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(v_ref_2493_, v_constName_2489_, v___y_2490_, v___y_2491_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg___boxed(lean_object* v_constName_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_){
_start:
{
lean_object* v_res_2500_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(v_constName_2496_, v___y_2497_, v___y_2498_);
v_res_2500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2500_, 0, _res.v0);
}
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
return v_res_2500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(lean_object* v_constName_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_){
_start:
{
lean_object* v___x_2505_; lean_object* v_env_2506_; uint8_t v___x_2507_; lean_object* v___x_2508_; 
v___x_2505_ = lean_st_ref_get(v___y_2503_);
v_env_2506_ = lean_ctor_get(v___x_2505_, 0);
lean_inc_ref(v_env_2506_);
lean_dec(v___x_2505_);
v___x_2507_ = 0;
v___x_2508_ = l_Lean_Environment_find_x3f(v_env_2506_, v_constName_2501_, v___x_2507_);
lean_dec_ref(v_env_2506_);
if (!lean_is_scalar(v___x_2508_))
{
lean_object* v_val_2511_; uint8_t v_tag_2512_; 
lean_dec(v_constName_2501_);
v_val_2511_ = lean_ctor_get(v___x_2508_, 0);
lean_inc(v_val_2511_);
lean_dec_ref_known(v___x_2508_, 1);
v_tag_2512_ = 0;
struct lean_results_1 _res = {v_val_2511_, v_tag_2512_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(v_constName_2501_, v___y_2502_, v___y_2503_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0___boxed(lean_object* v_constName_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
lean_object* v_res_2517_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(v_constName_2513_, v___y_2514_, v___y_2515_);
v_res_2517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2517_, 0, _res.v0);
}
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
return v_res_2517_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1(void){
_start:
{
lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2519_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_2520_ = lean_unsigned_to_nat(49u);
v___x_2521_ = lean_unsigned_to_nat(342u);
v___x_2522_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__0));
v___x_2523_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_2524_ = l_mkPanicMessageWithDecl(v___x_2523_, v___x_2522_, v___x_2521_, v___x_2520_, v___x_2519_);
return v___x_2524_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(lean_object* v_as_2525_, size_t v_sz_2526_, size_t v_i_2527_, lean_object* v_b_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_){
_start:
{
lean_object* v_a_2533_; uint8_t v___x_2538_; 
v___x_2538_ = lean_usize_dec_lt(v_i_2527_, v_sz_2526_);
if (v___x_2538_ == 0)
{
uint8_t v_tag_2539_; 
v_tag_2539_ = 0;
struct lean_results_1 _res = {v_b_2528_, v_tag_2539_};
return _res;
}
else
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v_a_2543_; lean_object* v___y_2544_; uint8_t v___y_2545_; 
v___x_2540_ = lean_box(1);
v___x_2541_ = lean_unsigned_to_nat(0u);
v___x_2542_ = lean_box(0);
v_a_2543_ = lean_array_uget_borrowed(v_as_2525_, v_i_2527_);
lean_inc(v_a_2543_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(v_a_2543_, v___y_2529_, v___y_2530_);
v___y_2544_ = _res.v0;
v___y_2545_ = _res.v1;
}
if (v___y_2545_ == 0)
{
if (lean_obj_tag(v___y_2544_) == 5)
{
lean_object* v_val_2546_; lean_object* v_toConstantVal_2547_; lean_object* v_ctors_2548_; lean_object* v_type_2549_; uint8_t v___x_2550_; uint8_t v___x_2551_; uint8_t v___x_2552_; uint8_t v___x_2553_; lean_object* v___x_2554_; uint64_t v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___y_2563_; uint8_t v___y_2564_; 
v_val_2546_ = lean_ctor_get(v___y_2544_, 0);
lean_inc_ref(v_val_2546_);
lean_dec_ref_known(v___y_2544_, 1);
v_toConstantVal_2547_ = lean_ctor_get(v_val_2546_, 0);
lean_inc_ref(v_toConstantVal_2547_);
v_ctors_2548_ = lean_ctor_get(v_val_2546_, 4);
lean_inc(v_ctors_2548_);
lean_dec_ref(v_val_2546_);
v_type_2549_ = lean_ctor_get(v_toConstantVal_2547_, 2);
lean_inc_ref(v_type_2549_);
lean_dec_ref(v_toConstantVal_2547_);
v___x_2550_ = 0;
v___x_2551_ = 1;
v___x_2552_ = 0;
v___x_2553_ = 2;
v___x_2554_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2554_, 0, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 1, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 2, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 3, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 4, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 5, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 6, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 7, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 8, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 9, v___x_2551_);
lean_ctor_set_uint8(v___x_2554_, 10, v___x_2552_);
lean_ctor_set_uint8(v___x_2554_, 11, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 12, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 13, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 14, v___x_2553_);
lean_ctor_set_uint8(v___x_2554_, 15, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 16, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 17, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 18, v___x_2538_);
lean_ctor_set_uint8(v___x_2554_, 19, v___x_2550_);
lean_ctor_set_uint8(v___x_2554_, 20, v___x_2538_);
v___x_2555_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2554_);
v___x_2556_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2556_, 0, v___x_2554_);
lean_ctor_set_uint64(v___x_2556_, sizeof(void*)*1, v___x_2555_);
v___x_2557_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6);
v___x_2558_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7));
v___x_2559_ = lean_box(0);
v___x_2560_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2560_, 0, v___x_2556_);
lean_ctor_set(v___x_2560_, 1, v___x_2540_);
lean_ctor_set(v___x_2560_, 2, v___x_2557_);
lean_ctor_set(v___x_2560_, 3, v___x_2558_);
lean_ctor_set(v___x_2560_, 4, v___x_2559_);
lean_ctor_set(v___x_2560_, 5, v___x_2541_);
lean_ctor_set(v___x_2560_, 6, v___x_2559_);
lean_ctor_set_uint8(v___x_2560_, sizeof(void*)*7, v___x_2550_);
lean_ctor_set_uint8(v___x_2560_, sizeof(void*)*7 + 1, v___x_2550_);
lean_ctor_set_uint8(v___x_2560_, sizeof(void*)*7 + 2, v___x_2550_);
lean_ctor_set_uint8(v___x_2560_, sizeof(void*)*7 + 3, v___x_2538_);
v___x_2561_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16);
v___x_2562_ = lean_st_mk_ref(v___x_2561_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_2549_, v___x_2560_, v___x_2562_, v___y_2529_, v___y_2530_);
v___y_2563_ = _res.v0;
v___y_2564_ = _res.v1;
}
lean_dec_ref_known(v___x_2560_, 7);
if (v___y_2564_ == 0)
{
lean_object* v___x_2565_; uint8_t v___x_2566_; lean_object* v___y_2567_; uint8_t v___y_2568_; 
v___x_2565_ = lean_st_ref_get(v___x_2562_);
lean_dec(v___x_2562_);
lean_dec(v___x_2565_);
v___x_2566_ = lean_unbox(v___y_2563_);
lean_dec(v___y_2563_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(v___x_2566_, v_ctors_2548_, v___x_2542_, v___y_2529_, v___y_2530_);
v___y_2567_ = _res.v0;
v___y_2568_ = _res.v1;
}
lean_dec(v_ctors_2548_);
if (v___y_2568_ == 0)
{
lean_dec(v___y_2567_);
v_a_2533_ = v___x_2542_;
goto v___jp_2532_;
}
else
{
struct lean_results_1 _res = {v___y_2567_, v___y_2568_};
return _res;
}
}
else
{
uint8_t v_tag_2569_; 
lean_dec(v___x_2562_);
lean_dec(v_ctors_2548_);
v_tag_2569_ = 1;
struct lean_results_1 _res = {v___y_2563_, v_tag_2569_};
return _res;
}
}
else
{
lean_object* v___x_2570_; lean_object* v___y_2571_; uint8_t v___y_2572_; 
lean_dec(v___y_2544_);
v___x_2570_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(v___x_2570_, v___y_2529_, v___y_2530_);
v___y_2571_ = _res.v0;
v___y_2572_ = _res.v1;
}
if (v___y_2572_ == 0)
{
lean_dec(v___y_2571_);
v_a_2533_ = v___x_2542_;
goto v___jp_2532_;
}
else
{
struct lean_results_1 _res = {v___y_2571_, v___y_2572_};
return _res;
}
}
}
else
{
uint8_t v_tag_2573_; 
v_tag_2573_ = 1;
struct lean_results_1 _res = {v___y_2544_, v_tag_2573_};
return _res;
}
}
v___jp_2532_:
{
size_t v___x_2534_; size_t v___x_2535_; 
v___x_2534_ = ((size_t)1ULL);
v___x_2535_ = lean_usize_add(v_i_2527_, v___x_2534_);
v_i_2527_ = v___x_2535_;
v_b_2528_ = v_a_2533_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___boxed(lean_object* v_as_2574_, lean_object* v_sz_2575_, lean_object* v_i_2576_, lean_object* v_b_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_){
_start:
{
size_t v_sz_boxed_2581_; size_t v_i_boxed_2582_; lean_object* v_res_2583_; 
v_sz_boxed_2581_ = lean_unbox_usize(v_sz_2575_);
lean_dec(v_sz_2575_);
v_i_boxed_2582_ = lean_unbox_usize(v_i_2576_);
lean_dec(v_i_2576_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(v_as_2574_, v_sz_boxed_2581_, v_i_boxed_2582_, v_b_2577_, v___y_2578_, v___y_2579_);
v_res_2583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2583_, 0, _res.v0);
}
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec_ref(v_as_2574_);
return v_res_2583_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(lean_object* v_as_2584_, size_t v_sz_2585_, size_t v_i_2586_, lean_object* v_b_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_){
_start:
{
uint8_t v___x_2591_; 
v___x_2591_ = lean_usize_dec_lt(v_i_2586_, v_sz_2585_);
if (v___x_2591_ == 0)
{
uint8_t v_tag_2592_; 
v_tag_2592_ = 0;
struct lean_results_1 _res = {v_b_2587_, v_tag_2592_};
return _res;
}
else
{
lean_object* v___x_2593_; lean_object* v_a_2594_; lean_object* v___y_2595_; uint8_t v___y_2596_; 
v___x_2593_ = lean_box(0);
v_a_2594_ = lean_array_uget_borrowed(v_as_2584_, v_i_2586_);
lean_inc(v_a_2594_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setOtherDeclMonoType(v_a_2594_, v___y_2588_, v___y_2589_);
v___y_2595_ = _res.v0;
v___y_2596_ = _res.v1;
}
if (v___y_2596_ == 0)
{
lean_object* v___y_2597_; uint8_t v___y_2598_; 
lean_dec(v___y_2595_);
lean_inc(v_a_2594_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setImpureType(v_a_2594_, v___y_2588_, v___y_2589_);
v___y_2597_ = _res.v0;
v___y_2598_ = _res.v1;
}
if (v___y_2598_ == 0)
{
size_t v___x_2599_; size_t v___x_2600_; 
lean_dec(v___y_2597_);
v___x_2599_ = ((size_t)1ULL);
v___x_2600_ = lean_usize_add(v_i_2586_, v___x_2599_);
v_i_2586_ = v___x_2600_;
v_b_2587_ = v___x_2593_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2597_, v___y_2598_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2595_, v___y_2596_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3___boxed(lean_object* v_as_2603_, lean_object* v_sz_2604_, lean_object* v_i_2605_, lean_object* v_b_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_){
_start:
{
size_t v_sz_boxed_2610_; size_t v_i_boxed_2611_; lean_object* v_res_2612_; 
v_sz_boxed_2610_ = lean_unbox_usize(v_sz_2604_);
lean_dec(v_sz_2604_);
v_i_boxed_2611_ = lean_unbox_usize(v_i_2605_);
lean_dec(v_i_2605_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(v_as_2603_, v_sz_boxed_2610_, v_i_boxed_2611_, v_b_2606_, v___y_2607_, v___y_2608_);
v_res_2612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2612_, 0, _res.v0);
}
lean_dec(v___y_2608_);
lean_dec_ref(v___y_2607_);
lean_dec_ref(v_as_2603_);
return v_res_2612_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(lean_object* v_as_2613_, size_t v_i_2614_, size_t v_stop_2615_, lean_object* v_b_2616_, lean_object* v___y_2617_){
_start:
{
lean_object* v_a_2620_; uint8_t v___x_2625_; 
v___x_2625_ = lean_usize_dec_eq(v_i_2614_, v_stop_2615_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v_env_2628_; lean_object* v___x_2629_; 
v___x_2626_ = lean_array_uget_borrowed(v_as_2613_, v_i_2614_);
v___x_2627_ = lean_st_ref_get(v___y_2617_);
v_env_2628_ = lean_ctor_get(v___x_2627_, 0);
lean_inc_ref(v_env_2628_);
lean_dec(v___x_2627_);
v___x_2629_ = l_Lean_Environment_find_x3f(v_env_2628_, v___x_2626_, v___x_2625_);
lean_dec_ref(v_env_2628_);
if (lean_obj_tag(v___x_2629_) == 1)
{
lean_object* v_val_2630_; 
v_val_2630_ = lean_ctor_get(v___x_2629_, 0);
lean_inc(v_val_2630_);
lean_dec_ref_known(v___x_2629_, 1);
if (lean_obj_tag(v_val_2630_) == 5)
{
lean_object* v___x_2631_; 
lean_dec_ref_known(v_val_2630_, 1);
lean_inc(v___x_2626_);
v___x_2631_ = lean_array_push(v_b_2616_, v___x_2626_);
v_a_2620_ = v___x_2631_;
goto v___jp_2619_;
}
else
{
lean_dec(v_val_2630_);
v_a_2620_ = v_b_2616_;
goto v___jp_2619_;
}
}
else
{
lean_dec(v___x_2629_);
v_a_2620_ = v_b_2616_;
goto v___jp_2619_;
}
}
else
{
uint8_t v_tag_2632_; 
v_tag_2632_ = 0;
struct lean_results_1 _res = {v_b_2616_, v_tag_2632_};
return _res;
}
v___jp_2619_:
{
size_t v___x_2621_; size_t v___x_2622_; 
v___x_2621_ = ((size_t)1ULL);
v___x_2622_ = lean_usize_add(v_i_2614_, v___x_2621_);
v_i_2614_ = v___x_2622_;
v_b_2616_ = v_a_2620_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg___boxed(lean_object* v_as_2633_, lean_object* v_i_2634_, lean_object* v_stop_2635_, lean_object* v_b_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_){
_start:
{
size_t v_i_boxed_2639_; size_t v_stop_boxed_2640_; lean_object* v_res_2641_; 
v_i_boxed_2639_ = lean_unbox_usize(v_i_2634_);
lean_dec(v_i_2634_);
v_stop_boxed_2640_ = lean_unbox_usize(v_stop_2635_);
lean_dec(v_stop_2635_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(v_as_2633_, v_i_boxed_2639_, v_stop_boxed_2640_, v_b_2636_, v___y_2637_);
v_res_2641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2641_, 0, _res.v0);
}
lean_dec(v___y_2637_);
lean_dec_ref(v_as_2633_);
return v_res_2641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_compileInductives(lean_object* v_typeNames_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_){
_start:
{
lean_object* v_a_2649_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; uint8_t v___x_2663_; 
v___x_2660_ = lean_unsigned_to_nat(0u);
v___x_2661_ = lean_array_get_size(v_typeNames_2644_);
v___x_2662_ = ((lean_object*)(l_Lean_Compiler_LCNF_compileInductives___closed__0));
v___x_2663_ = lean_nat_dec_lt(v___x_2660_, v___x_2661_);
if (v___x_2663_ == 0)
{
v_a_2649_ = v___x_2662_;
goto v___jp_2648_;
}
else
{
size_t v___x_2664_; size_t v___x_2665_; lean_object* v___y_2666_; uint8_t v___y_2667_; 
v___x_2664_ = ((size_t)0ULL);
v___x_2665_ = lean_usize_of_nat(v___x_2661_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(v_typeNames_2644_, v___x_2664_, v___x_2665_, v___x_2662_, v_a_2646_);
v___y_2666_ = _res.v0;
v___y_2667_ = _res.v1;
}
if (v___y_2667_ == 0)
{
v_a_2649_ = v___y_2666_;
goto v___jp_2648_;
}
else
{
uint8_t v_tag_2668_; 
v_tag_2668_ = 1;
struct lean_results_1 _res = {v___y_2666_, v_tag_2668_};
return _res;
}
}
v___jp_2648_:
{
lean_object* v___x_2650_; size_t v_sz_2651_; size_t v___x_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; 
v___x_2650_ = lean_box(0);
v_sz_2651_ = lean_array_size(v_a_2649_);
v___x_2652_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(v_a_2649_, v_sz_2651_, v___x_2652_, v___x_2650_, v_a_2645_, v_a_2646_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
if (v___y_2654_ == 0)
{
lean_object* v___y_2655_; uint8_t v___y_2656_; 
lean_dec(v___y_2653_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(v_a_2649_, v_sz_2651_, v___x_2652_, v___x_2650_, v_a_2645_, v_a_2646_);
v___y_2655_ = _res.v0;
v___y_2656_ = _res.v1;
}
if (v___y_2656_ == 0)
{
lean_object* v___y_2657_; uint8_t v___y_2658_; 
lean_dec(v___y_2655_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(v_a_2649_, v_sz_2651_, v___x_2652_, v___x_2650_, v_a_2645_, v_a_2646_);
v___y_2657_ = _res.v0;
v___y_2658_ = _res.v1;
}
lean_dec_ref(v_a_2649_);
if (v___y_2658_ == 0)
{
uint8_t v_tag_2659_; 
lean_dec(v___y_2657_);
v_tag_2659_ = 0;
struct lean_results_1 _res = {v___x_2650_, v_tag_2659_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2657_, v___y_2658_};
return _res;
}
}
else
{
lean_dec_ref(v_a_2649_);
struct lean_results_1 _res = {v___y_2655_, v___y_2656_};
return _res;
}
}
else
{
lean_dec_ref(v_a_2649_);
struct lean_results_1 _res = {v___y_2653_, v___y_2654_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_compileInductives___boxed(lean_object* v_typeNames_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_){
_start:
{
lean_object* v_res_2673_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_compileInductives(v_typeNames_2669_, v_a_2670_, v_a_2671_);
v_res_2673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2673_, 0, _res.v0);
}
lean_dec(v_a_2671_);
lean_dec_ref(v_a_2670_);
lean_dec_ref(v_typeNames_2669_);
return v_res_2673_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1(uint8_t v_a_2674_, lean_object* v_as_2675_, lean_object* v_as_x27_2676_, lean_object* v_b_2677_, lean_object* v_a_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(v_a_2674_, v_as_x27_2676_, v_b_2677_, v___y_2679_, v___y_2680_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___boxed(lean_object* v_a_2684_, lean_object* v_as_2685_, lean_object* v_as_x27_2686_, lean_object* v_b_2687_, lean_object* v_a_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_){
_start:
{
uint8_t v_a_7003__boxed_2692_; lean_object* v_res_2693_; 
v_a_7003__boxed_2692_ = lean_unbox(v_a_2684_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1(v_a_7003__boxed_2692_, v_as_2685_, v_as_x27_2686_, v_b_2687_, v_a_2688_, v___y_2689_, v___y_2690_);
v_res_2693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2693_, 0, _res.v0);
}
lean_dec(v___y_2690_);
lean_dec_ref(v___y_2689_);
lean_dec(v_as_x27_2686_);
lean_dec(v_as_2685_);
return v_res_2693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5(lean_object* v_as_2694_, size_t v_i_2695_, size_t v_stop_2696_, lean_object* v_b_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(v_as_2694_, v_i_2695_, v_stop_2696_, v_b_2697_, v___y_2699_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___boxed(lean_object* v_as_2703_, lean_object* v_i_2704_, lean_object* v_stop_2705_, lean_object* v_b_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_){
_start:
{
size_t v_i_boxed_2710_; size_t v_stop_boxed_2711_; lean_object* v_res_2712_; 
v_i_boxed_2710_ = lean_unbox_usize(v_i_2704_);
lean_dec(v_i_2704_);
v_stop_boxed_2711_ = lean_unbox_usize(v_stop_2705_);
lean_dec(v_stop_2705_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5(v_as_2703_, v_i_boxed_2710_, v_stop_boxed_2711_, v_b_2706_, v___y_2707_, v___y_2708_);
v_res_2712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2712_, 0, _res.v0);
}
lean_dec(v___y_2708_);
lean_dec_ref(v___y_2707_);
lean_dec_ref(v_as_2703_);
return v_res_2712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0(lean_object* v_00_u03b1_2713_, lean_object* v_constName_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(v_constName_2714_, v___y_2715_, v___y_2716_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2720_, lean_object* v_constName_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v_res_2725_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0(v_00_u03b1_2720_, v_constName_2721_, v___y_2722_, v___y_2723_);
v_res_2725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2725_, 0, _res.v0);
}
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
return v_res_2725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2726_, lean_object* v_ref_2727_, lean_object* v_constName_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(v_ref_2727_, v_constName_2728_, v___y_2729_, v___y_2730_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2734_, lean_object* v_ref_2735_, lean_object* v_constName_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_){
_start:
{
lean_object* v_res_2740_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1(v_00_u03b1_2734_, v_ref_2735_, v_constName_2736_, v___y_2737_, v___y_2738_);
v_res_2740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2740_, 0, _res.v0);
}
lean_dec(v___y_2738_);
lean_dec_ref(v___y_2737_);
lean_dec(v_ref_2735_);
return v_res_2740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7(lean_object* v_00_u03b1_2741_, lean_object* v_ref_2742_, lean_object* v_msg_2743_, lean_object* v_declHint_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(v_ref_2742_, v_msg_2743_, v_declHint_2744_, v___y_2745_, v___y_2746_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___boxed(lean_object* v_00_u03b1_2750_, lean_object* v_ref_2751_, lean_object* v_msg_2752_, lean_object* v_declHint_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_){
_start:
{
lean_object* v_res_2757_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7(v_00_u03b1_2750_, v_ref_2751_, v_msg_2752_, v_declHint_2753_, v___y_2754_, v___y_2755_);
v_res_2757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2757_, 0, _res.v0);
}
lean_dec(v___y_2755_);
lean_dec_ref(v___y_2754_);
lean_dec(v_ref_2751_);
return v_res_2757_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9(lean_object* v_msg_2758_, lean_object* v_declHint_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(v_msg_2758_, v_declHint_2759_, v___y_2761_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___boxed(lean_object* v_msg_2765_, lean_object* v_declHint_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
lean_object* v_res_2770_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9(v_msg_2765_, v_declHint_2766_, v___y_2767_, v___y_2768_);
v_res_2770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2770_, 0, _res.v0);
}
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2767_);
return v_res_2770_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9(lean_object* v_00_u03b1_2771_, lean_object* v_ref_2772_, lean_object* v_msg_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(v_ref_2772_, v_msg_2773_, v___y_2774_, v___y_2775_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2779_, lean_object* v_ref_2780_, lean_object* v_msg_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_){
_start:
{
lean_object* v_res_2785_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9(v_00_u03b1_2779_, v_ref_2780_, v_msg_2781_, v___y_2782_, v___y_2783_);
v_res_2785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2785_, 0, _res.v0);
}
lean_dec(v___y_2783_);
lean_dec_ref(v___y_2782_);
lean_dec(v_ref_2780_);
return v_res_2785_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Irrelevant(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_MonoTypes(uint8_t builtin);
lean_object* runtime_initialize_Lean_Runtime(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Irrelevant(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_MonoTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_809789689____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt);
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1487298532____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTrivialStructureInfoExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTrivialStructureInfoExt);
lean_dec_ref(res);
l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo_default = _init_l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo_default);
l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo = _init_l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo);
l_Lean_Compiler_LCNF_spillLinkIdx = _init_l_Lean_Compiler_LCNF_spillLinkIdx();
lean_mark_persistent(l_Lean_Compiler_LCNF_spillLinkIdx);
l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default = _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default);
l_Lean_Compiler_LCNF_instInhabitedCtorLayout = _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedCtorLayout);
res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Irrelevant(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_MonoTypes(uint8_t builtin);
lean_object* initialize_Lean_Runtime(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Irrelevant(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_MonoTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
}
#ifdef __cplusplus
}
#endif
