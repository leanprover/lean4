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
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_toMonoType(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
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
lean_object* l_Lean_Expr_getAppFn(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Compiler_LCNF_Irrelevant_hasTrivialStructure_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getOtherDeclBaseType(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getParamTypes(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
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
uint8_t l_Lean_Expr_isVoid(lean_object*);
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
static const lean_array_object l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_toImpureType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Compiler.LCNF.toImpureType"};
static const lean_object* l_Lean_Compiler_LCNF_toImpureType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toImpureType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toImpureType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toImpureType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpureType(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead(lean_object* v_type_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
if (lean_ptr_tag(v_type_494_) == 10)
{
lean_object* v_expr_498_; 
v_expr_498_ = lean_ctor_get(v_type_494_, 1);
lean_inc_ref(v_expr_498_);
lean_dec_ref_known(v_type_494_, 2);
v_type_494_ = v_expr_498_;
goto _start;
}
else
{
lean_object* v_head_501_; 
v_head_501_ = l_Lean_Expr_getAppFn(v_type_494_);
if (lean_ptr_tag(v_head_501_) == 4)
{
lean_object* v_declName_502_; lean_object* v___x_503_; lean_object* v___y_504_; uint8_t v___y_505_; 
v_declName_502_ = lean_ctor_get(v_head_501_, 0);
v___x_503_ = l_Lean_instInhabitedExpr;
lean_inc(v_declName_502_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialImpureStructure_x3f(v_declName_502_, v_a_495_, v_a_496_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
if (v___y_505_ == 0)
{
if (lean_obj_tag(v___y_504_) == 1)
{
lean_object* v_val_506_; lean_object* v_ctorName_507_; lean_object* v_numParams_508_; lean_object* v_fieldIdx_509_; lean_object* v___x_510_; lean_object* v___y_511_; uint8_t v___y_512_; 
lean_dec_ref_known(v_head_501_, 2);
v_val_506_ = lean_ctor_get(v___y_504_, 0);
lean_inc(v_val_506_);
lean_dec_ref_known(v___y_504_, 1);
v_ctorName_507_ = lean_ctor_get(v_val_506_, 0);
lean_inc(v_ctorName_507_);
v_numParams_508_ = lean_ctor_get(v_val_506_, 1);
lean_inc(v_numParams_508_);
v_fieldIdx_509_ = lean_ctor_get(v_val_506_, 2);
lean_inc(v_fieldIdx_509_);
lean_dec(v_val_506_);
v___x_510_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getOtherDeclBaseType(v_ctorName_507_, v___x_510_, v_a_495_, v_a_496_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
lean_object* v___y_514_; uint8_t v___x_526_; 
v___x_526_ = l_Lean_Expr_isApp(v_type_494_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; 
lean_dec_ref(v_type_494_);
v___x_527_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead___closed__0));
v___y_514_ = v___x_527_;
goto v___jp_513_;
}
else
{
lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_528_ = l_Lean_Expr_getAppNumArgs(v_type_494_);
v___x_529_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_528_, v_type_494_);
lean_dec_ref(v_type_494_);
lean_dec(v___x_528_);
v___y_514_ = v___x_529_;
goto v___jp_513_;
}
v___jp_513_:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___y_518_; uint8_t v___y_519_; 
v___x_515_ = lean_unsigned_to_nat(0u);
v___x_516_ = l_Array_toSubarray___redArg(v___y_514_, v___x_515_, v_numParams_508_);
v___x_517_ = l_Subarray_copy___redArg(v___x_516_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instantiateForall(v___y_511_, v___x_517_, v_a_495_, v_a_496_);
v___y_518_ = _res.v0;
v___y_519_ = _res.v1;
}
lean_dec_ref(v___x_517_);
if (v___y_519_ == 0)
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___y_522_; uint8_t v___y_523_; 
v___x_520_ = l_Lean_Compiler_LCNF_getParamTypes(v___y_518_);
v___x_521_ = lean_array_get(v___x_503_, v___x_520_, v_fieldIdx_509_);
lean_dec(v_fieldIdx_509_);
lean_dec_ref(v___x_520_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v___x_521_, v_a_495_, v_a_496_);
v___y_522_ = _res.v0;
v___y_523_ = _res.v1;
}
lean_dec(v___x_521_);
if (v___y_523_ == 0)
{
v_type_494_ = v___y_522_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_522_, v___y_523_};
return _res;
}
}
else
{
lean_dec(v_fieldIdx_509_);
struct lean_results_1 _res = {v___y_518_, v___y_519_};
return _res;
}
}
}
else
{
lean_dec(v_fieldIdx_509_);
lean_dec(v_numParams_508_);
lean_dec_ref(v_type_494_);
struct lean_results_1 _res = {v___y_511_, v___y_512_};
return _res;
}
}
else
{
uint8_t v_tag_530_; 
lean_dec(v___y_504_);
lean_dec_ref(v_type_494_);
v_tag_530_ = 0;
struct lean_results_1 _res = {v_head_501_, v_tag_530_};
return _res;
}
}
else
{
uint8_t v_tag_531_; 
lean_dec_ref_known(v_head_501_, 2);
lean_dec_ref(v_type_494_);
v_tag_531_ = 1;
struct lean_results_1 _res = {v___y_504_, v_tag_531_};
return _res;
}
}
else
{
uint8_t v_tag_532_; 
lean_dec_ref(v_type_494_);
v_tag_532_ = 0;
struct lean_results_1 _res = {v_head_501_, v_tag_532_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead___boxed(lean_object* v_type_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_){
_start:
{
lean_object* v_res_537_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead(v_type_533_, v_a_534_, v_a_535_);
v_res_537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_537_, 0, _res.v0);
}
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
return v_res_537_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType(lean_object* v_field_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v___x_544_; lean_object* v___y_545_; uint8_t v___y_546_; 
v___x_544_ = l_Lean_Expr_fvarId_x21(v_field_538_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_544_, v_a_539_, v_a_541_, v_a_542_);
v___y_545_ = _res.v0;
v___y_546_ = _res.v1;
}
if (v___y_546_ == 0)
{
lean_object* v___y_547_; uint8_t v___y_548_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v___y_545_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
v___y_547_ = _res.v0;
v___y_548_ = _res.v1;
}
if (v___y_548_ == 0)
{
lean_object* v___y_549_; uint8_t v___y_550_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v___y_547_, v_a_541_, v_a_542_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
lean_dec(v___y_547_);
struct lean_results_1 _res = {v___y_549_, v___y_550_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_547_, v___y_548_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_545_, v___y_546_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType___boxed(lean_object* v_field_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_){
_start:
{
lean_object* v_res_557_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType(v_field_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v_res_557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_557_, 0, _res.v0);
}
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec_ref(v_field_551_);
return v_res_557_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_558_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg(){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__1);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___boxed(lean_object* v___dummy_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg();
return v_res_564_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0(void){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg();
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2(lean_object* v_00_u03b2_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0);
return v___x_567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0(lean_object* v_k_568_, lean_object* v_b_569_, lean_object* v_c_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
lean_object* v___x_576_; 
lean_inc(v___y_574_);
lean_inc_ref(v___y_573_);
lean_inc(v___y_572_);
lean_inc_ref(v___y_571_);
v___x_576_ = lean_apply_7(v_k_568_, v_b_569_, v_c_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_576_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_576_);
lean_dec_ref(v___x_576_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed(lean_object* v_k_577_, lean_object* v_b_578_, lean_object* v_c_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0(v_k_577_, v_b_578_, v_c_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
return v_res_585_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(lean_object* v_type_586_, lean_object* v_k_587_, uint8_t v_cleanupAnnotations_588_, uint8_t v_whnfType_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v___f_595_; lean_object* v___y_596_; uint8_t v___y_597_; 
v___f_595_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_595_, 0, v_k_587_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_586_, v___f_595_, v_cleanupAnnotations_588_, v_whnfType_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
uint8_t v_tag_598_; 
v_tag_598_ = 0;
struct lean_results_1 _res = {v___y_596_, v_tag_598_};
return _res;
}
else
{
uint8_t v_tag_599_; 
v_tag_599_ = 1;
struct lean_results_1 _res = {v___y_596_, v_tag_599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg___boxed(lean_object* v_type_600_, lean_object* v_k_601_, lean_object* v_cleanupAnnotations_602_, lean_object* v_whnfType_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_609_; uint8_t v_whnfType_boxed_610_; lean_object* v_res_611_; 
v_cleanupAnnotations_boxed_609_ = lean_unbox(v_cleanupAnnotations_602_);
v_whnfType_boxed_610_ = lean_unbox(v_whnfType_603_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_600_, v_k_601_, v_cleanupAnnotations_boxed_609_, v_whnfType_boxed_610_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3(lean_object* v_00_u03b1_612_, lean_object* v_type_613_, lean_object* v_k_614_, uint8_t v_cleanupAnnotations_615_, uint8_t v_whnfType_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_613_, v_k_614_, v_cleanupAnnotations_615_, v_whnfType_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___boxed(lean_object* v_00_u03b1_624_, lean_object* v_type_625_, lean_object* v_k_626_, lean_object* v_cleanupAnnotations_627_, lean_object* v_whnfType_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_634_; uint8_t v_whnfType_boxed_635_; lean_object* v_res_636_; 
v_cleanupAnnotations_boxed_634_ = lean_unbox(v_cleanupAnnotations_627_);
v_whnfType_boxed_635_ = lean_unbox(v_whnfType_628_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3(v_00_u03b1_624_, v_type_625_, v_k_626_, v_cleanupAnnotations_boxed_634_, v_whnfType_boxed_635_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v_res_636_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(lean_object* v_a_640_, lean_object* v_b_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_array_647_; lean_object* v_start_648_; lean_object* v_stop_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_679_; 
v_array_647_ = lean_ctor_get(v_a_640_, 0);
v_start_648_ = lean_ctor_get(v_a_640_, 1);
v_stop_649_ = lean_ctor_get(v_a_640_, 2);
v_isSharedCheck_679_ = !lean_is_exclusive(v_a_640_);
if (v_isSharedCheck_679_ == 0)
{
v___x_651_ = v_a_640_;
v_isShared_652_ = v_isSharedCheck_679_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_stop_649_);
lean_inc(v_start_648_);
lean_inc(v_array_647_);
lean_dec(v_a_640_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_679_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
uint8_t v___x_653_; 
v___x_653_ = lean_nat_dec_lt(v_start_648_, v_stop_649_);
if (v___x_653_ == 0)
{
uint8_t v_tag_654_; 
lean_del_object(v___x_651_);
lean_dec(v_stop_649_);
lean_dec(v_start_648_);
lean_dec_ref(v_array_647_);
v_tag_654_ = 0;
struct lean_results_1 _res = {v_b_641_, v_tag_654_};
return _res;
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_660_; 
lean_dec_ref(v_b_641_);
v___x_655_ = lean_box(0);
v___x_656_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0));
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_nat_add(v_start_648_, v___x_657_);
lean_inc_ref(v_array_647_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 1, v___x_658_);
v___x_660_ = v___x_651_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v_array_647_);
lean_ctor_set(v_reuseFailAlloc_678_, 1, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_678_, 2, v_stop_649_);
v___x_660_ = v_reuseFailAlloc_678_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_661_; lean_object* v___y_662_; uint8_t v___y_663_; 
v___x_661_ = lean_array_fget(v_array_647_, v_start_648_);
lean_dec(v_start_648_);
lean_dec_ref(v_array_647_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType(v___x_661_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
v___y_662_ = _res.v0;
v___y_663_ = _res.v1;
}
lean_dec(v___x_661_);
if (v___y_663_ == 0)
{
lean_object* v___y_664_; uint8_t v___y_665_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead(v___y_662_, v___y_644_, v___y_645_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
uint8_t v___x_666_; 
v___x_666_ = l_Lean_Expr_isErased(v___y_664_);
if (v___x_666_ == 0)
{
uint8_t v___x_667_; 
v___x_667_ = l_Lean_Expr_isVoid(v___y_664_);
lean_dec(v___y_664_);
if (v___x_667_ == 0)
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; uint8_t v_tag_671_; 
lean_dec_ref(v___x_660_);
v___x_668_ = lean_box(v___x_653_);
v___x_669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_669_, 0, v___x_668_);
v___x_670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_670_, 0, v___x_669_);
lean_ctor_set(v___x_670_, 1, v___x_655_);
v_tag_671_ = 0;
struct lean_results_1 _res = {v___x_670_, v_tag_671_};
return _res;
}
else
{
v_a_640_ = v___x_660_;
v_b_641_ = v___x_656_;
goto _start;
}
}
else
{
lean_dec(v___y_664_);
v_a_640_ = v___x_660_;
v_b_641_ = v___x_656_;
goto _start;
}
}
else
{
uint8_t v_tag_676_; 
lean_dec_ref(v___x_660_);
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_664_, v_tag_676_};
return _res;
}
}
else
{
uint8_t v_tag_677_; 
lean_dec_ref(v___x_660_);
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_662_, v_tag_677_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___boxed(lean_object* v_a_680_, lean_object* v_b_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v_res_687_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(v_a_680_, v_b_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
return v_res_687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0(lean_object* v_numParams_688_, lean_object* v_numFields_689_, lean_object* v_params_690_, lean_object* v_x_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___y_700_; uint8_t v___y_701_; 
v___x_697_ = lean_nat_add(v_numParams_688_, v_numFields_689_);
v___x_698_ = l_Array_toSubarray___redArg(v_params_690_, v_numParams_688_, v___x_697_);
v___x_699_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(v___x_698_, v___x_699_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
lean_object* v_fst_702_; 
v_fst_702_ = lean_ctor_get(v___y_700_, 0);
lean_inc(v_fst_702_);
lean_dec(v___y_700_);
if (!lean_is_scalar(v_fst_702_))
{
lean_object* v_val_706_; uint8_t v_tag_707_; 
v_val_706_ = lean_ctor_get(v_fst_702_, 0);
lean_inc(v_val_706_);
lean_dec_ref_known(v_fst_702_, 1);
v_tag_707_ = 0;
struct lean_results_1 _res = {v_val_706_, v_tag_707_};
return _res;
}
else
{
uint8_t v___x_703_; uint8_t v_tag_704_; lean_object* v___x_705_; 
v___x_703_ = 0;
v_tag_704_ = 0;
v___x_705_ = lean_box(v___x_703_);
struct lean_results_1 _res = {v___x_705_, v_tag_704_};
return _res;
}
}
else
{
uint8_t v_tag_708_; 
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_700_, v_tag_708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0___boxed(lean_object* v_numParams_709_, lean_object* v_numFields_710_, lean_object* v_params_711_, lean_object* v_x_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0(v_numParams_709_, v_numFields_710_, v_params_711_, v_x_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v_x_712_);
lean_dec(v_numFields_710_);
return v_res_718_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___closed__0);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg();
return v_res_724_;
}
}
static uint64_t _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1(void){
_start:
{
lean_object* v___x_731_; uint64_t v___x_732_; 
v___x_731_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0));
v___x_732_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_731_);
return v___x_732_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2(void){
_start:
{
uint64_t v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_733_ = lean_uint64_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__1);
v___x_734_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__0));
v___x_735_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set_uint64(v___x_735_, sizeof(void*)*1, v___x_733_);
return v___x_735_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
return v___x_737_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_738_ = lean_unsigned_to_nat(32u);
v___x_739_ = lean_mk_empty_array_with_capacity(v___x_738_);
v___x_740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_740_, 0, v___x_739_);
return v___x_740_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5(void){
_start:
{
size_t v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_741_ = ((size_t)5ULL);
v___x_742_ = lean_unsigned_to_nat(0u);
v___x_743_ = lean_unsigned_to_nat(32u);
v___x_744_ = lean_mk_empty_array_with_capacity(v___x_743_);
v___x_745_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__4);
v___x_746_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_746_, 0, v___x_745_);
lean_ctor_set(v___x_746_, 1, v___x_744_);
lean_ctor_set(v___x_746_, 2, v___x_742_);
lean_ctor_set(v___x_746_, 3, v___x_742_);
lean_ctor_set_usize(v___x_746_, 4, v___x_741_);
return v___x_746_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_747_ = lean_box(1);
v___x_748_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5);
v___x_749_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_750_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_750_, 0, v___x_749_);
lean_ctor_set(v___x_750_, 1, v___x_748_);
lean_ctor_set(v___x_750_, 2, v___x_747_);
return v___x_750_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8(void){
_start:
{
uint8_t v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_753_ = 1;
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_box(0);
v___x_756_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7));
v___x_757_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6);
v___x_758_ = lean_box(1);
v___x_759_ = 0;
v___x_760_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__2);
v___x_761_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_761_, 0, v___x_760_);
lean_ctor_set(v___x_761_, 1, v___x_758_);
lean_ctor_set(v___x_761_, 2, v___x_757_);
lean_ctor_set(v___x_761_, 3, v___x_756_);
lean_ctor_set(v___x_761_, 4, v___x_755_);
lean_ctor_set(v___x_761_, 5, v___x_754_);
lean_ctor_set(v___x_761_, 6, v___x_755_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*7, v___x_759_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*7 + 1, v___x_759_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*7 + 2, v___x_759_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*7 + 3, v___x_753_);
return v___x_761_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9(void){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_762_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_763_ = lean_unsigned_to_nat(0u);
v___x_764_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
lean_ctor_set(v___x_764_, 2, v___x_763_);
lean_ctor_set(v___x_764_, 3, v___x_763_);
lean_ctor_set(v___x_764_, 4, v___x_762_);
lean_ctor_set(v___x_764_, 5, v___x_762_);
lean_ctor_set(v___x_764_, 6, v___x_762_);
lean_ctor_set(v___x_764_, 7, v___x_762_);
lean_ctor_set(v___x_764_, 8, v___x_762_);
lean_ctor_set(v___x_764_, 9, v___x_762_);
lean_ctor_set(v___x_764_, 10, v___x_762_);
return v___x_764_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10(void){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1___redArg();
return v___x_765_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11(void){
_start:
{
lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_766_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_767_, 0, v___x_766_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
return v___x_767_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12(void){
_start:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_768_ = lean_unsigned_to_nat(0u);
v___x_769_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_770_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
lean_ctor_set(v___x_770_, 1, v___x_769_);
lean_ctor_set(v___x_770_, 2, v___x_768_);
return v___x_770_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13(void){
_start:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
lean_ctor_set(v___x_772_, 1, v___x_771_);
return v___x_772_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14(void){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_773_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___closed__0);
v___x_774_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__13);
v___x_775_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__12);
v___x_776_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__11);
v___x_777_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_778_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
v___x_779_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v___x_777_);
lean_ctor_set(v___x_779_, 2, v___x_776_);
lean_ctor_set(v___x_779_, 3, v___x_777_);
lean_ctor_set(v___x_779_, 4, v___x_777_);
lean_ctor_set(v___x_779_, 5, v___x_777_);
lean_ctor_set(v___x_779_, 6, v___x_775_);
lean_ctor_set(v___x_779_, 7, v___x_774_);
lean_ctor_set(v___x_779_, 8, v___x_773_);
return v___x_779_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_780_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__3);
v___x_781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
lean_ctor_set(v___x_781_, 2, v___x_780_);
lean_ctor_set(v___x_781_, 3, v___x_780_);
lean_ctor_set(v___x_781_, 4, v___x_780_);
return v___x_781_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16(void){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_782_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__15);
v___x_783_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5);
v___x_784_ = lean_box(1);
v___x_785_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__14);
v___x_786_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__9);
v___x_787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_787_, 0, v___x_786_);
lean_ctor_set(v___x_787_, 1, v___x_785_);
lean_ctor_set(v___x_787_, 2, v___x_784_);
lean_ctor_set(v___x_787_, 3, v___x_783_);
lean_ctor_set(v___x_787_, 4, v___x_782_);
return v___x_787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField(lean_object* v_ctorInfo_788_, lean_object* v_a_789_, lean_object* v_a_790_){
_start:
{
lean_object* v_toConstantVal_792_; lean_object* v_numParams_793_; lean_object* v_numFields_794_; lean_object* v_type_795_; lean_object* v___f_796_; uint8_t v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___y_801_; uint8_t v___y_802_; 
v_toConstantVal_792_ = lean_ctor_get(v_ctorInfo_788_, 0);
lean_inc_ref(v_toConstantVal_792_);
v_numParams_793_ = lean_ctor_get(v_ctorInfo_788_, 3);
lean_inc(v_numParams_793_);
v_numFields_794_ = lean_ctor_get(v_ctorInfo_788_, 4);
lean_inc(v_numFields_794_);
lean_dec_ref(v_ctorInfo_788_);
v_type_795_ = lean_ctor_get(v_toConstantVal_792_, 2);
lean_inc_ref(v_type_795_);
lean_dec_ref(v_toConstantVal_792_);
v___f_796_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___lam__0___boxed), 9, 2);
lean_closure_set(v___f_796_, 0, v_numParams_793_);
lean_closure_set(v___f_796_, 1, v_numFields_794_);
v___x_797_ = 0;
v___x_798_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8);
v___x_799_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16);
v___x_800_ = lean_st_mk_ref(v___x_799_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_795_, v___f_796_, v___x_797_, v___x_797_, v___x_798_, v___x_800_, v_a_789_, v_a_790_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
if (v___y_802_ == 0)
{
lean_object* v___x_803_; uint8_t v_tag_804_; 
v___x_803_ = lean_st_ref_get(v___x_800_);
lean_dec(v___x_800_);
lean_dec(v___x_803_);
v_tag_804_ = 0;
struct lean_results_1 _res = {v___y_801_, v_tag_804_};
return _res;
}
else
{
lean_dec(v___x_800_);
struct lean_results_1 _res = {v___y_801_, v___y_802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField___boxed(lean_object* v_ctorInfo_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField(v_ctorInfo_805_, v_a_806_, v_a_807_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
return v_res_809_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0(lean_object* v_inst_810_, lean_object* v_R_811_, lean_object* v_a_812_, lean_object* v_b_813_, lean_object* v_c_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___redArg(v_a_812_, v_b_813_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0___boxed(lean_object* v_inst_822_, lean_object* v_R_823_, lean_object* v_a_824_, lean_object* v_b_825_, lean_object* v_c_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v_res_832_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__0(v_inst_822_, v_R_823_, v_a_824_, v_b_825_, v_c_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1_spec__1(lean_object* v_00_u03b2_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg(){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg___boxed(lean_object* v___dummy_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1___redArg();
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__1(lean_object* v_00_u03b2_839_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__10);
return v___x_840_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(lean_object* v_msg_842_, lean_object* v___y_843_, lean_object* v___y_844_){
_start:
{
lean_object* v___f_846_; lean_object* v___x_1191__overap_847_; lean_object* v___x_848_; 
v___f_846_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0));
v___x_1191__overap_847_ = lean_panic_fn_borrowed(v___f_846_, v_msg_842_);
lean_inc(v___y_844_);
lean_inc_ref(v___y_843_);
v___x_848_ = lean_apply_3(v___x_1191__overap_847_, v___y_843_, v___y_844_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_848_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_848_);
lean_dec_ref(v___x_848_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___boxed(lean_object* v_msg_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(v_msg_849_, v___y_850_, v___y_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
return v_res_853_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_857_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_858_ = lean_unsigned_to_nat(58u);
v___x_859_ = lean_unsigned_to_nat(143u);
v___x_860_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__1));
v___x_861_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_862_ = l_mkPanicMessageWithDecl(v___x_861_, v___x_860_, v___x_859_, v___x_858_, v___x_857_);
return v___x_862_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(lean_object* v___x_863_, lean_object* v_as_x27_864_, lean_object* v_b_865_, lean_object* v___y_866_, lean_object* v___y_867_){
_start:
{
if (!lean_is_scalar(v_as_x27_864_))
{
lean_object* v_head_870_; lean_object* v_tail_871_; lean_object* v___y_873_; lean_object* v___y_874_; uint8_t v___x_881_; lean_object* v___x_882_; 
v_head_870_ = lean_ctor_get(v_as_x27_864_, 0);
v_tail_871_ = lean_ctor_get(v_as_x27_864_, 1);
v___x_881_ = 0;
v___x_882_ = l_Lean_Environment_find_x3f(v___x_863_, v_head_870_, v___x_881_);
if (lean_obj_tag(v___x_882_) == 1)
{
lean_object* v_val_883_; 
v_val_883_ = lean_ctor_get(v___x_882_, 0);
lean_inc(v_val_883_);
lean_dec_ref_known(v___x_882_, 1);
if (lean_obj_tag(v_val_883_) == 6)
{
lean_object* v_val_884_; lean_object* v___y_885_; uint8_t v___y_886_; 
v_val_884_ = lean_ctor_get(v_val_883_, 0);
lean_inc_ref(v_val_884_);
lean_dec_ref_known(v_val_883_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField(v_val_884_, v___y_866_, v___y_867_);
v___y_885_ = _res.v0;
v___y_886_ = _res.v1;
}
if (v___y_886_ == 0)
{
uint8_t v___x_887_; 
v___x_887_ = lean_unbox(v___y_885_);
lean_dec(v___y_885_);
if (v___x_887_ == 0)
{
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = lean_unsigned_to_nat(1u);
v___x_889_ = lean_nat_add(v_b_865_, v___x_888_);
lean_dec(v_b_865_);
v_as_x27_864_ = v_tail_871_;
v_b_865_ = v___x_889_;
goto _start;
}
else
{
v_as_x27_864_ = v_tail_871_;
goto _start;
}
}
else
{
uint8_t v_tag_894_; 
lean_dec(v_b_865_);
v_tag_894_ = 1;
struct lean_results_1 _res = {v___y_885_, v_tag_894_};
return _res;
}
}
else
{
lean_dec(v_val_883_);
v___y_873_ = v___y_866_;
v___y_874_ = v___y_867_;
goto v___jp_872_;
}
}
else
{
lean_dec(v___x_882_);
v___y_873_ = v___y_866_;
v___y_874_ = v___y_867_;
goto v___jp_872_;
}
v___jp_872_:
{
lean_object* v___x_875_; lean_object* v___y_876_; uint8_t v___y_877_; 
v___x_875_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(v___x_875_, v___y_873_, v___y_874_);
v___y_876_ = _res.v0;
v___y_877_ = _res.v1;
}
if (v___y_877_ == 0)
{
lean_dec(v___y_876_);
v_as_x27_864_ = v_tail_871_;
goto _start;
}
else
{
uint8_t v_tag_880_; 
lean_dec(v_b_865_);
v_tag_880_ = 1;
struct lean_results_1 _res = {v___y_876_, v_tag_880_};
return _res;
}
}
}
else
{
uint8_t v_tag_869_; 
v_tag_869_ = 0;
struct lean_results_1 _res = {v_b_865_, v_tag_869_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___boxed(lean_object* v___x_895_, lean_object* v_as_x27_896_, lean_object* v_b_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
lean_object* v_res_901_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(v___x_895_, v_as_x27_896_, v_b_897_, v___y_898_, v___y_899_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v_as_x27_896_);
lean_dec_ref(v___x_895_);
return v_res_901_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2(void){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_905_ = lean_box(0);
v___x_906_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__1));
v___x_907_ = l_Lean_Expr_const___override(v___x_906_, v___x_905_);
return v___x_907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(lean_object* v_name_908_, lean_object* v_a_909_, lean_object* v_a_910_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_name_908_);
if (lean_obj_tag(v___x_915_) == 1)
{
lean_object* v_val_916_; uint8_t v_tag_917_; 
v_val_916_ = lean_ctor_get(v___x_915_, 0);
lean_inc(v_val_916_);
lean_dec_ref_known(v___x_915_, 1);
v_tag_917_ = 0;
struct lean_results_1 _res = {v_val_916_, v_tag_917_};
return _res;
}
else
{
uint32_t v_idx_918_; lean_object* v_env_919_; uint8_t v___x_920_; lean_object* v___x_921_; 
lean_dec(v___x_915_);
v_idx_918_ = 0;
v_env_919_ = lean_st_ref_get_field(v_a_910_, v_idx_918_);
v___x_920_ = 0;
v___x_921_ = l_Lean_Environment_find_x3f(v_env_919_, v_name_908_, v___x_920_);
if (lean_obj_tag(v___x_921_) == 1)
{
lean_object* v_val_922_; 
v_val_922_ = lean_ctor_get(v___x_921_, 0);
lean_inc(v_val_922_);
lean_dec_ref_known(v___x_921_, 1);
if (lean_obj_tag(v_val_922_) == 5)
{
lean_object* v_val_923_; lean_object* v_ctors_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___y_927_; uint8_t v___y_928_; 
v_val_923_ = lean_ctor_get(v_val_922_, 0);
lean_inc_ref(v_val_923_);
lean_dec_ref_known(v_val_922_, 1);
v_ctors_924_ = lean_ctor_get(v_val_923_, 4);
lean_inc(v_ctors_924_);
lean_dec_ref(v_val_923_);
v___x_925_ = l_List_lengthTR___redArg(v_ctors_924_);
v___x_926_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(v_env_919_, v_ctors_924_, v___x_926_, v_a_909_, v_a_910_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
lean_dec(v_ctors_924_);
lean_dec_ref(v_env_919_);
if (v___y_928_ == 0)
{
uint8_t v___x_929_; 
v___x_929_ = lean_nat_dec_eq(v___y_927_, v___x_925_);
if (v___x_929_ == 0)
{
uint8_t v___x_930_; 
lean_dec(v___x_925_);
v___x_930_ = lean_nat_dec_eq(v___y_927_, v___x_926_);
lean_dec(v___y_927_);
if (v___x_930_ == 0)
{
lean_object* v___x_931_; uint8_t v_tag_932_; 
v___x_931_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_932_ = 0;
struct lean_results_1 _res = {v___x_931_, v_tag_932_};
return _res;
}
else
{
lean_object* v___x_933_; uint8_t v_tag_934_; 
v___x_933_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2);
v_tag_934_ = 0;
struct lean_results_1 _res = {v___x_933_, v_tag_934_};
return _res;
}
}
else
{
lean_object* v___x_935_; uint8_t v_tag_936_; 
lean_dec(v___y_927_);
v___x_935_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum(v___x_925_);
lean_dec(v___x_925_);
v_tag_936_ = 0;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
}
else
{
uint8_t v_tag_937_; 
lean_dec(v___x_925_);
v_tag_937_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_937_};
return _res;
}
}
else
{
lean_dec(v_val_922_);
lean_dec_ref(v_env_919_);
goto v___jp_912_;
}
}
else
{
lean_dec(v___x_921_);
lean_dec_ref(v_env_919_);
goto v___jp_912_;
}
}
v___jp_912_:
{
lean_object* v___x_913_; uint8_t v_tag_914_; 
v___x_913_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_914_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___boxed(lean_object* v_name_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_){
_start:
{
lean_object* v_res_942_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(v_name_938_, v_a_939_, v_a_940_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_name_938_);
return v_res_942_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1(lean_object* v___x_943_, lean_object* v_as_944_, lean_object* v_as_x27_945_, lean_object* v_b_946_, lean_object* v_a_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg(v___x_943_, v_as_x27_945_, v_b_946_, v___y_948_, v___y_949_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___boxed(lean_object* v___x_953_, lean_object* v_as_954_, lean_object* v_as_x27_955_, lean_object* v_b_956_, lean_object* v_a_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v_res_961_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1(v___x_953_, v_as_954_, v_as_x27_955_, v_b_956_, v_a_957_, v___y_958_, v___y_959_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v_as_x27_955_);
lean_dec(v_as_954_);
lean_dec_ref(v___x_953_);
return v_res_961_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_setImpureType___closed__0(void){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
return v___x_963_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_setImpureType___closed__1(void){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = lean_obj_once(&l_Lean_Compiler_LCNF_setImpureType___closed__0, &l_Lean_Compiler_LCNF_setImpureType___closed__0_once, _init_l_Lean_Compiler_LCNF_setImpureType___closed__0);
v___x_965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_965_, 0, v___x_964_);
lean_ctor_set(v___x_965_, 1, v___x_964_);
return v___x_965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setImpureType(lean_object* v_name_966_, lean_object* v_a_967_, lean_object* v_a_968_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_name_966_);
if (!lean_is_scalar(v___x_970_))
{
lean_object* v___x_1007_; uint8_t v_tag_1008_; 
lean_dec_ref_known(v___x_970_, 1);
lean_dec(v_name_966_);
v___x_1007_ = lean_box(0);
v_tag_1008_ = 0;
struct lean_results_1 _res = {v___x_1007_, v_tag_1008_};
return _res;
}
else
{
uint8_t v___x_971_; uint32_t v_idx_972_; lean_object* v_env_973_; lean_object* v___x_974_; lean_object* v_toEnvExtension_975_; lean_object* v_asyncMode_976_; uint8_t v___x_977_; lean_object* v___x_978_; 
v___x_971_ = 0;
v_idx_972_ = 0;
v_env_973_ = lean_st_ref_get_field(v_a_968_, v_idx_972_);
v___x_974_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt;
v_toEnvExtension_975_ = lean_ctor_get(v___x_974_, 0);
v_asyncMode_976_ = lean_ctor_get(v_toEnvExtension_975_, 2);
v___x_977_ = 0;
lean_inc(v_name_966_);
v___x_978_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_974_, v_env_973_, v_name_966_, v_asyncMode_976_, v___x_977_);
lean_dec_ref(v_env_973_);
if (!lean_is_scalar(v___x_978_))
{
lean_object* v___x_1005_; uint8_t v_tag_1006_; 
lean_dec_ref_known(v___x_978_, 1);
lean_dec(v_name_966_);
v___x_1005_ = lean_box(0);
v_tag_1006_ = 0;
struct lean_results_1 _res = {v___x_1005_, v_tag_1006_};
return _res;
}
else
{
lean_object* v___y_979_; uint8_t v___y_980_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType(v_name_966_, v_a_967_, v_a_968_);
v___y_979_ = _res.v0;
v___y_980_ = _res.v1;
}
if (v___y_980_ == 0)
{
lean_object* v___x_981_; lean_object* v_env_982_; lean_object* v_nextMacroScope_983_; lean_object* v_ngen_984_; lean_object* v_auxDeclNGen_985_; lean_object* v_traceState_986_; lean_object* v_recordedDeps_987_; lean_object* v_messages_988_; lean_object* v_infoState_989_; lean_object* v_snapshotTasks_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1002_; 
v___x_981_ = lean_st_ref_take(v_a_968_);
v_env_982_ = lean_ctor_get(v___x_981_, 0);
v_nextMacroScope_983_ = lean_ctor_get(v___x_981_, 1);
v_ngen_984_ = lean_ctor_get(v___x_981_, 2);
v_auxDeclNGen_985_ = lean_ctor_get(v___x_981_, 3);
v_traceState_986_ = lean_ctor_get(v___x_981_, 4);
v_recordedDeps_987_ = lean_ctor_get(v___x_981_, 6);
v_messages_988_ = lean_ctor_get(v___x_981_, 7);
v_infoState_989_ = lean_ctor_get(v___x_981_, 8);
v_snapshotTasks_990_ = lean_ctor_get(v___x_981_, 9);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_1002_ == 0)
{
lean_object* v_unused_1003_; 
v_unused_1003_ = lean_ctor_get(v___x_981_, 5);
lean_dec(v_unused_1003_);
v___x_992_ = v___x_981_;
v_isShared_993_ = v_isSharedCheck_1002_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_snapshotTasks_990_);
lean_inc(v_infoState_989_);
lean_inc(v_messages_988_);
lean_inc(v_recordedDeps_987_);
lean_inc(v_traceState_986_);
lean_inc(v_auxDeclNGen_985_);
lean_inc(v_ngen_984_);
lean_inc(v_nextMacroScope_983_);
lean_inc(v_env_982_);
lean_dec(v___x_981_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1002_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_998_; 
v___x_994_ = lean_box(0);
v___x_995_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_974_, v_env_982_, v_name_966_, v___y_979_, v___x_971_);
v___x_996_ = lean_obj_once(&l_Lean_Compiler_LCNF_setImpureType___closed__1, &l_Lean_Compiler_LCNF_setImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_setImpureType___closed__1);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 5, v___x_996_);
lean_ctor_set(v___x_992_, 0, v___x_995_);
v___x_998_ = v___x_992_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v_nextMacroScope_983_);
lean_ctor_set(v_reuseFailAlloc_1001_, 2, v_ngen_984_);
lean_ctor_set(v_reuseFailAlloc_1001_, 3, v_auxDeclNGen_985_);
lean_ctor_set(v_reuseFailAlloc_1001_, 4, v_traceState_986_);
lean_ctor_set(v_reuseFailAlloc_1001_, 5, v___x_996_);
lean_ctor_set(v_reuseFailAlloc_1001_, 6, v_recordedDeps_987_);
lean_ctor_set(v_reuseFailAlloc_1001_, 7, v_messages_988_);
lean_ctor_set(v_reuseFailAlloc_1001_, 8, v_infoState_989_);
lean_ctor_set(v_reuseFailAlloc_1001_, 9, v_snapshotTasks_990_);
v___x_998_ = v_reuseFailAlloc_1001_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
lean_object* v___x_999_; uint8_t v_tag_1000_; 
v___x_999_ = lean_st_ref_put(v_a_968_, v___x_998_);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___x_994_, v_tag_1000_};
return _res;
}
}
}
else
{
uint8_t v_tag_1004_; 
lean_dec(v_name_966_);
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___y_979_, v_tag_1004_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setImpureType___boxed(lean_object* v_name_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v_res_1013_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setImpureType(v_name_1009_, v_a_1010_, v_a_1011_);
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
lean_dec(v_a_1011_);
lean_dec_ref(v_a_1010_);
return v_res_1013_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1014_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__2___redArg___closed__0);
v___x_1015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1014_);
return v___x_1015_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1016_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0);
v___x_1017_ = lean_unsigned_to_nat(0u);
v___x_1018_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1017_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
lean_ctor_set(v___x_1018_, 2, v___x_1017_);
lean_ctor_set(v___x_1018_, 3, v___x_1017_);
lean_ctor_set(v___x_1018_, 4, v___x_1016_);
lean_ctor_set(v___x_1018_, 5, v___x_1016_);
lean_ctor_set(v___x_1018_, 6, v___x_1016_);
lean_ctor_set(v___x_1018_, 7, v___x_1016_);
lean_ctor_set(v___x_1018_, 8, v___x_1016_);
lean_ctor_set(v___x_1018_, 9, v___x_1016_);
lean_ctor_set(v___x_1018_, 10, v___x_1016_);
return v___x_1018_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1019_ = lean_box(1);
v___x_1020_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__5);
v___x_1021_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__0);
v___x_1022_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1021_);
lean_ctor_set(v___x_1022_, 1, v___x_1020_);
lean_ctor_set(v___x_1022_, 2, v___x_1019_);
return v___x_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(lean_object* v_msgData_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v___x_1027_; lean_object* v_toCold_1028_; lean_object* v_env_1029_; lean_object* v_options_1030_; uint8_t v___x_1031_; lean_object* v_env_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v_tag_1037_; 
v___x_1027_ = lean_st_ref_get(v___y_1025_);
v_toCold_1028_ = lean_ctor_get(v___y_1024_, 0);
v_env_1029_ = lean_ctor_get(v___x_1027_, 0);
lean_inc_ref(v_env_1029_);
lean_dec(v___x_1027_);
v_options_1030_ = lean_ctor_get(v_toCold_1028_, 2);
v___x_1031_ = 0;
v_env_1032_ = l_Lean_Environment_setRecordingDeps(v_env_1029_, v___x_1031_);
v___x_1033_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1);
v___x_1034_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2);
lean_inc_ref(v_options_1030_);
v___x_1035_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1035_, 0, v_env_1032_);
lean_ctor_set(v___x_1035_, 1, v___x_1033_);
lean_ctor_set(v___x_1035_, 2, v___x_1034_);
lean_ctor_set(v___x_1035_, 3, v_options_1030_);
v___x_1036_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
lean_ctor_set(v___x_1036_, 1, v_msgData_1023_);
v_tag_1037_ = 0;
struct lean_results_1 _res = {v___x_1036_, v_tag_1037_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___boxed(lean_object* v_msgData_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(v_msgData_1038_, v___y_1039_, v___y_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
return v_res_1042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(lean_object* v_msg_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
lean_object* v_ref_1047_; lean_object* v___y_1048_; uint8_t v___y_1049_; lean_object* v___x_1050_; uint8_t v_tag_1051_; 
v_ref_1047_ = lean_ctor_get(v___y_1044_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0(v_msg_1043_, v___y_1044_, v___y_1045_);
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
lean_inc(v_ref_1047_);
v___x_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1050_, 0, v_ref_1047_);
lean_ctor_set(v___x_1050_, 1, v___y_1048_);
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg___boxed(lean_object* v_msg_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v_msg_1052_, v___y_1053_, v___y_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
return v_res_1056_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1058_ = ((lean_object*)(l_Lean_Compiler_LCNF_nameToImpureType___closed__0));
v___x_1059_ = l_Lean_stringToMessageData(v___x_1058_);
return v___x_1059_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__3(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = ((lean_object*)(l_Lean_Compiler_LCNF_nameToImpureType___closed__2));
v___x_1062_ = l_Lean_stringToMessageData(v___x_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_nameToImpureType(lean_object* v_name_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f(v_name_1063_);
if (lean_obj_tag(v___x_1070_) == 1)
{
lean_object* v_val_1071_; uint8_t v_tag_1072_; 
lean_dec(v_name_1063_);
v_val_1071_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_val_1071_);
lean_dec_ref_known(v___x_1070_, 1);
v_tag_1072_ = 0;
struct lean_results_1 _res = {v_val_1071_, v_tag_1072_};
return _res;
}
else
{
uint32_t v_idx_1073_; lean_object* v_env_1074_; uint8_t v___x_1075_; lean_object* v___x_1076_; 
lean_dec(v___x_1070_);
v_idx_1073_ = 0;
v_env_1074_ = lean_st_ref_get_field(v_a_1065_, v_idx_1073_);
v___x_1075_ = 0;
v___x_1076_ = l_Lean_Environment_find_x3f(v_env_1074_, v_name_1063_, v___x_1075_);
lean_dec_ref(v_env_1074_);
if (lean_obj_tag(v___x_1076_) == 1)
{
lean_object* v_val_1077_; 
v_val_1077_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_val_1077_);
lean_dec_ref_known(v___x_1076_, 1);
if (lean_obj_tag(v_val_1077_) == 5)
{
uint32_t v_idx_1078_; lean_object* v_env_1079_; lean_object* v___x_1080_; lean_object* v_toEnvExtension_1081_; lean_object* v_asyncMode_1082_; uint8_t v___x_1083_; lean_object* v___x_1084_; 
lean_dec_ref_known(v_val_1077_, 1);
v_idx_1078_ = 0;
v_env_1079_ = lean_st_ref_get_field(v_a_1065_, v_idx_1078_);
v___x_1080_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt;
v_toEnvExtension_1081_ = lean_ctor_get(v___x_1080_, 0);
v_asyncMode_1082_ = lean_ctor_get(v_toEnvExtension_1081_, 2);
v___x_1083_ = 0;
lean_inc(v_name_1063_);
v___x_1084_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1080_, v_env_1079_, v_name_1063_, v_asyncMode_1082_, v___x_1083_);
lean_dec_ref(v_env_1079_);
if (lean_obj_tag(v___x_1084_) == 1)
{
lean_object* v_val_1085_; uint8_t v_tag_1086_; 
lean_dec(v_name_1063_);
v_val_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_val_1085_);
lean_dec_ref_known(v___x_1084_, 1);
v_tag_1086_ = 0;
struct lean_results_1 _res = {v_val_1085_, v_tag_1086_};
return _res;
}
else
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
lean_dec(v___x_1084_);
v___x_1087_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__1, &l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1);
v___x_1088_ = l_Lean_MessageData_ofName(v_name_1063_);
v___x_1089_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1087_);
lean_ctor_set(v___x_1089_, 1, v___x_1088_);
v___x_1090_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__3, &l_Lean_Compiler_LCNF_nameToImpureType___closed__3_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__3);
v___x_1091_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1089_);
lean_ctor_set(v___x_1091_, 1, v___x_1090_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v___x_1091_, v_a_1064_, v_a_1065_);
}
}
else
{
lean_dec(v_val_1077_);
lean_dec(v_name_1063_);
goto v___jp_1067_;
}
}
else
{
lean_dec(v___x_1076_);
lean_dec(v_name_1063_);
goto v___jp_1067_;
}
}
v___jp_1067_:
{
lean_object* v___x_1068_; uint8_t v_tag_1069_; 
v___x_1068_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_1069_ = 0;
struct lean_results_1 _res = {v___x_1068_, v_tag_1069_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_nameToImpureType___boxed(lean_object* v_name_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_nameToImpureType(v_name_1094_, v_a_1095_, v_a_1096_);
v_res_1098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1098_, 0, _res.v0);
}
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
return v_res_1098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0(lean_object* v_00_u03b1_1099_, lean_object* v_msg_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v_msg_1100_, v___y_1101_, v___y_1102_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___boxed(lean_object* v_00_u03b1_1106_, lean_object* v_msg_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0(v_00_u03b1_1106_, v_msg_1107_, v___y_1108_, v___y_1109_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
return v_res_1111_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(lean_object* v_type_1113_){
_start:
{
switch(lean_ptr_tag(v_type_1113_))
{
case 4:
{
lean_object* v_declName_1114_; 
v_declName_1114_ = lean_ctor_get(v_type_1113_, 0);
if (lean_obj_tag(v_declName_1114_) == 1)
{
lean_object* v_pre_1115_; 
v_pre_1115_ = lean_ctor_get(v_declName_1114_, 0);
if (lean_obj_tag(v_pre_1115_) == 0)
{
lean_object* v_str_1116_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v_str_1116_ = lean_ctor_get(v_declName_1114_, 1);
v___x_1117_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___closed__0));
v___x_1118_ = lean_string_dec_eq(v_str_1116_, v___x_1117_);
return v___x_1118_;
}
else
{
uint8_t v___x_1119_; 
v___x_1119_ = 0;
return v___x_1119_;
}
}
else
{
uint8_t v___x_1120_; 
v___x_1120_ = 0;
return v___x_1120_;
}
}
case 7:
{
lean_object* v_body_1121_; 
v_body_1121_ = lean_ctor_get(v_type_1113_, 2);
v_type_1113_ = v_body_1121_;
goto _start;
}
default: 
{
uint8_t v___x_1123_; 
v___x_1123_ = 0;
return v___x_1123_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType___boxed(lean_object* v_type_1124_){
_start:
{
uint8_t v_res_1125_; lean_object* v_r_1126_; 
v_res_1125_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(v_type_1124_);
lean_dec_ref(v_type_1124_);
v_r_1126_ = lean_box(v_res_1125_);
return v_r_1126_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__0(lean_object* v_msg_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v___f_1131_; lean_object* v___x_247__overap_1132_; lean_object* v___x_1133_; 
v___f_1131_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0));
v___x_247__overap_1132_ = lean_panic_fn_borrowed(v___f_1131_, v_msg_1127_);
lean_inc(v___y_1129_);
lean_inc_ref(v___y_1128_);
v___x_1133_ = lean_apply_3(v___x_247__overap_1132_, v___y_1128_, v___y_1129_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1133_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1133_);
lean_dec_ref(v___x_1133_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__0___boxed(lean_object* v_msg_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__0(v_msg_1134_, v___y_1135_, v___y_1136_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
return v_res_1138_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toImpureType___closed__1(void){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1140_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_1141_ = lean_unsigned_to_nat(9u);
v___x_1142_ = lean_unsigned_to_nat(188u);
v___x_1143_ = ((lean_object*)(l_Lean_Compiler_LCNF_toImpureType___closed__0));
v___x_1144_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_1145_ = l_mkPanicMessageWithDecl(v___x_1144_, v___x_1143_, v___x_1142_, v___x_1141_, v___x_1140_);
return v___x_1145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toImpureType(lean_object* v_type_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v___y_1150_; uint8_t v___y_1151_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getImpureTypeHead(v_type_1146_, v_a_1147_, v_a_1148_);
v___y_1150_ = _res.v0;
v___y_1151_ = _res.v1;
}
if (v___y_1151_ == 0)
{
switch(lean_obj_tag(v___y_1150_))
{
case 4:
{
lean_object* v_declName_1152_; 
v_declName_1152_ = lean_ctor_get(v___y_1150_, 0);
lean_inc(v_declName_1152_);
lean_dec_ref_known(v___y_1150_, 2);
return l_Lean_Compiler_LCNF_nameToImpureType(v_declName_1152_, v_a_1147_, v_a_1148_);
}
case 7:
{
lean_object* v_body_1155_; uint8_t v___x_1156_; 
v_body_1155_ = lean_ctor_get(v___y_1150_, 2);
lean_inc_ref(v_body_1155_);
lean_dec_ref_known(v___y_1150_, 3);
v___x_1156_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_isAnyProducingType(v_body_1155_);
lean_dec_ref(v_body_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; uint8_t v_tag_1158_; 
v___x_1157_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__2);
v_tag_1158_ = 0;
struct lean_results_1 _res = {v___x_1157_, v_tag_1158_};
return _res;
}
else
{
lean_object* v___x_1159_; uint8_t v_tag_1160_; 
v___x_1159_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__12);
v_tag_1160_ = 0;
struct lean_results_1 _res = {v___x_1159_, v_tag_1160_};
return _res;
}
}
default: 
{
lean_object* v___x_1161_; 
lean_dec(v___y_1150_);
v___x_1161_ = lean_obj_once(&l_Lean_Compiler_LCNF_toImpureType___closed__1, &l_Lean_Compiler_LCNF_toImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_toImpureType___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_toImpureType_spec__0(v___x_1161_, v_a_1147_, v_a_1148_);
}
}
}
else
{
struct lean_results_1 _res = {v___y_1150_, v___y_1151_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toImpureType___boxed(lean_object* v_type_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v_res_1168_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v_type_1164_, v_a_1165_, v_a_1166_);
v_res_1168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1168_, 0, _res.v0);
}
lean_dec(v_a_1166_);
lean_dec_ref(v_a_1165_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl(lean_object* v_x_1169_){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = lean_obj_tag_nat(v_x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl___boxed(lean_object* v_x_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorIdx___impl(v_x_1171_);
lean_dec(v_x_1171_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(lean_object* v_t_1173_, lean_object* v_k_1174_){
_start:
{
switch(lean_obj_tag(v_t_1173_))
{
case 1:
{
lean_object* v_i_1175_; lean_object* v_type_1176_; lean_object* v___x_1177_; 
v_i_1175_ = lean_ctor_get(v_t_1173_, 0);
lean_inc(v_i_1175_);
v_type_1176_ = lean_ctor_get(v_t_1173_, 1);
lean_inc_ref(v_type_1176_);
lean_dec_ref_known(v_t_1173_, 2);
v___x_1177_ = lean_apply_2(v_k_1174_, v_i_1175_, v_type_1176_);
return v___x_1177_;
}
case 2:
{
lean_object* v_i_1178_; lean_object* v___x_1179_; 
v_i_1178_ = lean_ctor_get(v_t_1173_, 0);
lean_inc(v_i_1178_);
lean_dec_ref_known(v_t_1173_, 1);
v___x_1179_ = lean_apply_1(v_k_1174_, v_i_1178_);
return v___x_1179_;
}
case 3:
{
lean_object* v_sz_1180_; lean_object* v_offset_1181_; lean_object* v_type_1182_; lean_object* v___x_1183_; 
v_sz_1180_ = lean_ctor_get(v_t_1173_, 0);
lean_inc(v_sz_1180_);
v_offset_1181_ = lean_ctor_get(v_t_1173_, 1);
lean_inc(v_offset_1181_);
v_type_1182_ = lean_ctor_get(v_t_1173_, 2);
lean_inc_ref(v_type_1182_);
lean_dec_ref_known(v_t_1173_, 3);
v___x_1183_ = lean_apply_3(v_k_1174_, v_sz_1180_, v_offset_1181_, v_type_1182_);
return v___x_1183_;
}
case 5:
{
lean_object* v_depth_1184_; lean_object* v_i_1185_; lean_object* v_type_1186_; lean_object* v___x_1187_; 
v_depth_1184_ = lean_ctor_get(v_t_1173_, 0);
lean_inc(v_depth_1184_);
v_i_1185_ = lean_ctor_get(v_t_1173_, 1);
lean_inc(v_i_1185_);
v_type_1186_ = lean_ctor_get(v_t_1173_, 2);
lean_inc_ref(v_type_1186_);
lean_dec_ref_known(v_t_1173_, 3);
v___x_1187_ = lean_apply_3(v_k_1174_, v_depth_1184_, v_i_1185_, v_type_1186_);
return v___x_1187_;
}
default: 
{
lean_dec(v_t_1173_);
return v_k_1174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim(lean_object* v_motive_1188_, lean_object* v_ctorIdx_1189_, lean_object* v_t_1190_, lean_object* v_h_1191_, lean_object* v_k_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1190_, v_k_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___boxed(lean_object* v_motive_1194_, lean_object* v_ctorIdx_1195_, lean_object* v_t_1196_, lean_object* v_h_1197_, lean_object* v_k_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim(v_motive_1194_, v_ctorIdx_1195_, v_t_1196_, v_h_1197_, v_k_1198_);
lean_dec(v_ctorIdx_1195_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_erased_elim___redArg(lean_object* v_t_1200_, lean_object* v_erased_1201_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1200_, v_erased_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_erased_elim(lean_object* v_motive_1203_, lean_object* v_t_1204_, lean_object* v_h_1205_, lean_object* v_erased_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1204_, v_erased_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_object_elim___redArg(lean_object* v_t_1208_, lean_object* v_object_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1208_, v_object_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_object_elim(lean_object* v_motive_1211_, lean_object* v_t_1212_, lean_object* v_h_1213_, lean_object* v_object_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1212_, v_object_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_usize_elim___redArg(lean_object* v_t_1216_, lean_object* v_usize_1217_){
_start:
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1216_, v_usize_1217_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_usize_elim(lean_object* v_motive_1219_, lean_object* v_t_1220_, lean_object* v_h_1221_, lean_object* v_usize_1222_){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1220_, v_usize_1222_);
return v___x_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_scalar_elim___redArg(lean_object* v_t_1224_, lean_object* v_scalar_1225_){
_start:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1224_, v_scalar_1225_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_scalar_elim(lean_object* v_motive_1227_, lean_object* v_t_1228_, lean_object* v_h_1229_, lean_object* v_scalar_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1228_, v_scalar_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_void_elim___redArg(lean_object* v_t_1232_, lean_object* v_void_1233_){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1232_, v_void_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_void_elim(lean_object* v_motive_1235_, lean_object* v_t_1236_, lean_object* v_h_1237_, lean_object* v_void_1238_){
_start:
{
lean_object* v___x_1239_; 
v___x_1239_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1236_, v_void_1238_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spilled_elim___redArg(lean_object* v_t_1240_, lean_object* v_spilled_1241_){
_start:
{
lean_object* v___x_1242_; 
v___x_1242_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1240_, v_spilled_1241_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spilled_elim(lean_object* v_motive_1243_, lean_object* v_t_1244_, lean_object* v_h_1245_, lean_object* v_spilled_1246_){
_start:
{
lean_object* v___x_1247_; 
v___x_1247_ = l_Lean_Compiler_LCNF_CtorFieldInfo_ctorElim___redArg(v_t_1244_, v_spilled_1246_);
return v___x_1247_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo_default(void){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = lean_box(0);
return v___x_1248_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorFieldInfo(void){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = lean_box(0);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format(lean_object* v_x_1274_){
_start:
{
switch(lean_obj_tag(v_x_1274_))
{
case 0:
{
lean_object* v___x_1275_; 
v___x_1275_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__1));
return v___x_1275_;
}
case 1:
{
lean_object* v_i_1276_; lean_object* v_type_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1292_; 
v_i_1276_ = lean_ctor_get(v_x_1274_, 0);
v_type_1277_ = lean_ctor_get(v_x_1274_, 1);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_x_1274_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1279_ = v_x_1274_;
v_isShared_1280_ = v_isSharedCheck_1292_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_type_1277_);
lean_inc(v_i_1276_);
lean_dec(v_x_1274_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1292_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1285_; 
v___x_1281_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3));
v___x_1282_ = l_Nat_reprFast(v_i_1276_);
lean_dec(v_i_1276_);
v___x_1283_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
if (v_isShared_1280_ == 0)
{
lean_ctor_set_tag(v___x_1279_, 5);
lean_ctor_set(v___x_1279_, 1, v___x_1283_);
lean_ctor_set(v___x_1279_, 0, v___x_1281_);
v___x_1285_ = v___x_1279_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v___x_1281_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v___x_1283_);
v___x_1285_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1286_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5));
v___x_1287_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1285_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
v___x_1288_ = lean_expr_dbg_to_string(v_type_1277_);
lean_dec_ref(v_type_1277_);
v___x_1289_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
v___x_1290_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1287_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
return v___x_1290_;
}
}
}
case 2:
{
lean_object* v_i_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1303_; 
v_i_1293_ = lean_ctor_get(v_x_1274_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v_x_1274_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1295_ = v_x_1274_;
v_isShared_1296_ = v_isSharedCheck_1303_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_i_1293_);
lean_dec(v_x_1274_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1303_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1300_; 
v___x_1297_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__7));
v___x_1298_ = l_Nat_reprFast(v_i_1293_);
lean_dec(v_i_1293_);
if (v_isShared_1296_ == 0)
{
lean_ctor_set_tag(v___x_1295_, 3);
lean_ctor_set(v___x_1295_, 0, v___x_1298_);
v___x_1300_ = v___x_1295_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1298_);
v___x_1300_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
lean_object* v___x_1301_; 
v___x_1301_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1297_);
lean_ctor_set(v___x_1301_, 1, v___x_1300_);
return v___x_1301_;
}
}
}
case 3:
{
lean_object* v_sz_1304_; lean_object* v_offset_1305_; lean_object* v_type_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v_sz_1304_ = lean_ctor_get(v_x_1274_, 0);
lean_inc(v_sz_1304_);
v_offset_1305_ = lean_ctor_get(v_x_1274_, 1);
lean_inc(v_offset_1305_);
v_type_1306_ = lean_ctor_get(v_x_1274_, 2);
lean_inc_ref(v_type_1306_);
lean_dec_ref_known(v_x_1274_, 3);
v___x_1307_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__9));
v___x_1308_ = l_Nat_reprFast(v_sz_1304_);
lean_dec(v_sz_1304_);
v___x_1309_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
v___x_1310_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1307_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
v___x_1311_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__11));
v___x_1312_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1310_);
lean_ctor_set(v___x_1312_, 1, v___x_1311_);
v___x_1313_ = l_Nat_reprFast(v_offset_1305_);
lean_dec(v_offset_1305_);
v___x_1314_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
v___x_1315_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1315_, 0, v___x_1312_);
lean_ctor_set(v___x_1315_, 1, v___x_1314_);
v___x_1316_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5));
v___x_1317_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1317_, 0, v___x_1315_);
lean_ctor_set(v___x_1317_, 1, v___x_1316_);
v___x_1318_ = lean_expr_dbg_to_string(v_type_1306_);
lean_dec_ref(v_type_1306_);
v___x_1319_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1318_);
v___x_1320_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1317_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
return v___x_1320_;
}
case 4:
{
lean_object* v___x_1321_; 
v___x_1321_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__13));
return v___x_1321_;
}
case 5:
{
lean_object* v_depth_1322_; lean_object* v_i_1323_; lean_object* v_type_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
v_depth_1322_ = lean_ctor_get(v_x_1274_, 0);
lean_inc(v_depth_1322_);
v_i_1323_ = lean_ctor_get(v_x_1274_, 1);
lean_inc(v_i_1323_);
v_type_1324_ = lean_ctor_get(v_x_1274_, 2);
lean_inc_ref(v_type_1324_);
lean_dec_ref_known(v_x_1274_, 3);
v___x_1325_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__3));
v___x_1326_ = l_Nat_reprFast(v_depth_1322_);
lean_dec(v_depth_1322_);
v___x_1327_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
v___x_1328_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1325_);
lean_ctor_set(v___x_1328_, 1, v___x_1327_);
v___x_1329_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__15));
v___x_1330_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1328_);
lean_ctor_set(v___x_1330_, 1, v___x_1329_);
v___x_1331_ = l_Nat_reprFast(v_i_1323_);
lean_dec(v_i_1323_);
v___x_1332_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
v___x_1333_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1330_);
lean_ctor_set(v___x_1333_, 1, v___x_1332_);
v___x_1334_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_CtorFieldInfo_format___closed__5));
v___x_1335_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1333_);
lean_ctor_set(v___x_1335_, 1, v___x_1334_);
v___x_1336_ = lean_expr_dbg_to_string(v_type_1324_);
lean_dec_ref(v_type_1324_);
v___x_1337_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
v___x_1338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1335_);
lean_ctor_set(v___x_1338_, 1, v___x_1337_);
return v___x_1338_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(lean_object* v_x_1339_){
_start:
{
if (lean_obj_tag(v_x_1339_) == 5)
{
lean_object* v_depth_1340_; 
v_depth_1340_ = lean_ctor_get(v_x_1339_, 0);
lean_inc(v_depth_1340_);
return v_depth_1340_;
}
else
{
lean_object* v___x_1341_; 
v___x_1341_ = lean_unsigned_to_nat(0u);
return v___x_1341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth___boxed(lean_object* v_x_1342_){
_start:
{
lean_object* v_res_1343_; 
v_res_1343_ = l_Lean_Compiler_LCNF_CtorFieldInfo_spillDepth(v_x_1342_);
lean_dec(v_x_1342_);
return v_res_1343_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_spillLinkIdx___closed__0(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1346_ = lean_unsigned_to_nat(1u);
v___x_1347_ = l_Lean_maxCtorNumObjs;
v___x_1348_ = lean_nat_sub(v___x_1347_, v___x_1346_);
return v___x_1348_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_spillLinkIdx(void){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = lean_obj_once(&l_Lean_Compiler_LCNF_spillLinkIdx___closed__0, &l_Lean_Compiler_LCNF_spillLinkIdx___closed__0_once, _init_l_Lean_Compiler_LCNF_spillLinkIdx___closed__0);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_numSpillObjs(lean_object* v_numObjs_1350_){
_start:
{
lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = l_Lean_maxCtorNumObjs;
v___x_1352_ = lean_nat_dec_le(v_numObjs_1350_, v___x_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1353_ = lean_unsigned_to_nat(1u);
v___x_1354_ = lean_nat_sub(v_numObjs_1350_, v___x_1353_);
v___x_1355_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_1356_ = lean_nat_div(v___x_1354_, v___x_1355_);
lean_dec(v___x_1354_);
return v___x_1356_;
}
else
{
lean_object* v___x_1357_; 
v___x_1357_ = lean_unsigned_to_nat(0u);
return v___x_1357_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_numSpillObjs___boxed(lean_object* v_numObjs_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l_Lean_Compiler_LCNF_numSpillObjs(v_numObjs_1358_);
lean_dec(v_numObjs_1358_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_spillCtorInfo(lean_object* v_ctorName_1363_, lean_object* v_size_1364_){
_start:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1365_ = ((lean_object*)(l_Lean_Compiler_LCNF_spillCtorInfo___closed__1));
v___x_1366_ = l_Lean_Name_append(v_ctorName_1363_, v___x_1365_);
v___x_1367_ = lean_unsigned_to_nat(0u);
v___x_1368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1368_, 0, v___x_1366_);
lean_ctor_set(v___x_1368_, 1, v___x_1367_);
lean_ctor_set(v___x_1368_, 2, v_size_1364_);
lean_ctor_set(v___x_1368_, 3, v___x_1367_);
lean_ctor_set(v___x_1368_, 4, v___x_1367_);
return v___x_1368_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1371_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__0));
v___x_1372_ = l_Lean_Compiler_LCNF_instInhabitedCtorInfo_default;
v___x_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
lean_ctor_set(v___x_1373_, 1, v___x_1371_);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default(void){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1, &l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1_once, _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default___closed__1);
return v___x_1374_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCtorLayout(void){
_start:
{
lean_object* v___x_1375_; 
v___x_1375_ = l_Lean_Compiler_LCNF_instInhabitedCtorLayout_default;
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(lean_object* v_init_1376_, lean_object* v_x_1377_){
_start:
{
if (!lean_is_scalar(v_x_1377_))
{
lean_object* v_k_1378_; lean_object* v_v_1379_; lean_object* v_l_1380_; lean_object* v_r_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v_k_1378_ = lean_ctor_get(v_x_1377_, 1);
v_v_1379_ = lean_ctor_get(v_x_1377_, 2);
v_l_1380_ = lean_ctor_get(v_x_1377_, 3);
v_r_1381_ = lean_ctor_get(v_x_1377_, 4);
v___x_1382_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v_init_1376_, v_l_1380_);
lean_inc(v_v_1379_);
lean_inc(v_k_1378_);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v_k_1378_);
lean_ctor_set(v___x_1383_, 1, v_v_1379_);
v___x_1384_ = lean_array_push(v___x_1382_, v___x_1383_);
v_init_1376_ = v___x_1384_;
v_x_1377_ = v_r_1381_;
goto _start;
}
else
{
return v_init_1376_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object* v_init_1386_, lean_object* v_x_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v_init_1386_, v_x_1387_);
lean_dec(v_x_1387_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(lean_object* v_env_1389_, lean_object* v_as_1390_, size_t v_i_1391_, size_t v_stop_1392_, lean_object* v_b_1393_){
_start:
{
lean_object* v___y_1395_; uint8_t v___x_1399_; 
v___x_1399_ = lean_usize_dec_eq(v_i_1391_, v_stop_1392_);
if (v___x_1399_ == 0)
{
lean_object* v___x_1400_; lean_object* v_fst_1401_; uint8_t v___x_1402_; 
v___x_1400_ = lean_array_uget_borrowed(v_as_1390_, v_i_1391_);
v_fst_1401_ = lean_ctor_get(v___x_1400_, 0);
v___x_1402_ = l_Lean_Environment_contains(v_env_1389_, v_fst_1401_, v___x_1399_);
if (v___x_1402_ == 0)
{
v___y_1395_ = v_b_1393_;
goto v___jp_1394_;
}
else
{
lean_object* v___x_1403_; 
lean_inc(v___x_1400_);
v___x_1403_ = lean_array_push(v_b_1393_, v___x_1400_);
v___y_1395_ = v___x_1403_;
goto v___jp_1394_;
}
}
else
{
return v_b_1393_;
}
v___jp_1394_:
{
size_t v___x_1396_; size_t v___x_1397_; 
v___x_1396_ = ((size_t)1ULL);
v___x_1397_ = lean_usize_add(v_i_1391_, v___x_1396_);
v_i_1391_ = v___x_1397_;
v_b_1393_ = v___y_1395_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2___boxed(lean_object* v_env_1404_, lean_object* v_as_1405_, lean_object* v_i_1406_, lean_object* v_stop_1407_, lean_object* v_b_1408_){
_start:
{
size_t v_i_boxed_1409_; size_t v_stop_boxed_1410_; lean_object* v_res_1411_; 
v_i_boxed_1409_ = lean_unbox_usize(v_i_1406_);
lean_dec(v_i_1406_);
v_stop_boxed_1410_ = lean_unbox_usize(v_stop_1407_);
lean_dec(v_stop_1407_);
v_res_1411_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(v_env_1404_, v_as_1405_, v_i_boxed_1409_, v_stop_boxed_1410_, v_b_1408_);
lean_dec_ref(v_as_1405_);
lean_dec_ref(v_env_1404_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(lean_object* v_env_1412_, lean_object* v_as_1413_, size_t v_i_1414_, size_t v_stop_1415_, lean_object* v_b_1416_){
_start:
{
lean_object* v___y_1418_; uint8_t v___x_1422_; 
v___x_1422_ = lean_usize_dec_eq(v_i_1414_, v_stop_1415_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; lean_object* v_fst_1424_; uint8_t v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1423_ = lean_array_uget_borrowed(v_as_1413_, v_i_1414_);
v_fst_1424_ = lean_ctor_get(v___x_1423_, 0);
v___x_1425_ = 1;
lean_inc_ref(v_env_1412_);
v___x_1426_ = l_Lean_Environment_setExporting(v_env_1412_, v___x_1425_);
v___x_1427_ = l_Lean_Environment_contains(v___x_1426_, v_fst_1424_, v___x_1425_);
lean_dec_ref(v___x_1426_);
if (v___x_1427_ == 0)
{
v___y_1418_ = v_b_1416_;
goto v___jp_1417_;
}
else
{
lean_object* v___x_1428_; 
lean_inc(v___x_1423_);
v___x_1428_ = lean_array_push(v_b_1416_, v___x_1423_);
v___y_1418_ = v___x_1428_;
goto v___jp_1417_;
}
}
else
{
lean_dec_ref(v_env_1412_);
return v_b_1416_;
}
v___jp_1417_:
{
size_t v___x_1419_; size_t v___x_1420_; 
v___x_1419_ = ((size_t)1ULL);
v___x_1420_ = lean_usize_add(v_i_1414_, v___x_1419_);
v_i_1414_ = v___x_1420_;
v_b_1416_ = v___y_1418_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_1429_, lean_object* v_as_1430_, lean_object* v_i_1431_, lean_object* v_stop_1432_, lean_object* v_b_1433_){
_start:
{
size_t v_i_boxed_1434_; size_t v_stop_boxed_1435_; lean_object* v_res_1436_; 
v_i_boxed_1434_ = lean_unbox_usize(v_i_1431_);
lean_dec(v_i_1431_);
v_stop_boxed_1435_ = lean_unbox_usize(v_stop_1432_);
lean_dec(v_stop_1432_);
v_res_1436_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(v_env_1429_, v_as_1430_, v_i_boxed_1434_, v_stop_boxed_1435_, v_b_1433_);
lean_dec_ref(v_as_1430_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(lean_object* v___x_1437_, lean_object* v_env_1438_, lean_object* v_s_1439_){
_start:
{
lean_object* v___y_1441_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; uint8_t v___x_1454_; 
v___x_1450_ = lean_mk_empty_array_with_capacity(v___x_1437_);
v___x_1451_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v___x_1450_, v_s_1439_);
v___x_1452_ = lean_array_get_size(v___x_1451_);
v___x_1453_ = lean_mk_empty_array_with_capacity(v___x_1437_);
v___x_1454_ = lean_nat_dec_lt(v___x_1437_, v___x_1452_);
if (v___x_1454_ == 0)
{
lean_dec_ref(v___x_1451_);
v___y_1441_ = v___x_1453_;
goto v___jp_1440_;
}
else
{
size_t v___x_1455_; size_t v___x_1456_; lean_object* v___x_1457_; 
v___x_1455_ = ((size_t)0ULL);
v___x_1456_ = lean_usize_of_nat(v___x_1452_);
v___x_1457_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__2(v_env_1438_, v___x_1451_, v___x_1455_, v___x_1456_, v___x_1453_);
lean_dec_ref(v___x_1451_);
v___y_1441_ = v___x_1457_;
goto v___jp_1440_;
}
v___jp_1440_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1442_ = lean_array_get_size(v___y_1441_);
v___x_1443_ = lean_mk_empty_array_with_capacity(v___x_1437_);
v___x_1444_ = lean_nat_dec_lt(v___x_1437_, v___x_1442_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; 
lean_dec_ref(v_env_1438_);
lean_inc_ref(v___x_1443_);
v___x_1445_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1443_);
lean_ctor_set(v___x_1445_, 1, v___x_1443_);
lean_ctor_set(v___x_1445_, 2, v___y_1441_);
return v___x_1445_;
}
else
{
size_t v___x_1446_; size_t v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
v___x_1446_ = ((size_t)0ULL);
v___x_1447_ = lean_usize_of_nat(v___x_1442_);
v___x_1448_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__0(v_env_1438_, v___y_1441_, v___x_1446_, v___x_1447_, v___x_1443_);
lean_inc_ref(v___x_1448_);
v___x_1449_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1448_);
lean_ctor_set(v___x_1449_, 1, v___x_1448_);
lean_ctor_set(v___x_1449_, 2, v___y_1441_);
return v___x_1449_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_object* v___x_1458_, lean_object* v_env_1459_, lean_object* v_s_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(v___x_1458_, v_env_1459_, v_s_1460_);
lean_dec(v_s_1460_);
lean_dec(v___x_1458_);
return v_res_1461_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; uint8_t v___x_1472_; 
v___f_1469_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_));
v___x_1470_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_));
v___x_1471_ = lean_box(0);
v___x_1472_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_1470_, v___x_1471_, v___x_1472_, v___f_1469_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2____boxed(lean_object* v_a_1475_){
_start:
{
lean_object* v_res_1476_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2_();
v_res_1476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1476_, 0, _res.v0);
}
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1(lean_object* v_init_1477_, lean_object* v_t_1478_){
_start:
{
lean_object* v___x_1479_; 
v___x_1479_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1_spec__1(v_init_1477_, v_t_1478_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1___boxed(lean_object* v_init_1480_, lean_object* v_t_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToImpureType_1917064764____hygCtx___hyg_2__spec__1(v_init_1480_, v_t_1481_);
lean_dec(v_t_1481_);
return v_res_1482_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(lean_object* v_layout_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_){
_start:
{
lean_object* v_ctorInfo_1487_; 
v_ctorInfo_1487_ = lean_ctor_get(v_layout_1483_, 0);
lean_inc_ref(v_ctorInfo_1487_);
lean_dec_ref(v_layout_1483_);
return l_Lean_Compiler_LCNF_CtorInfo_checkValid(v_ctorInfo_1487_, v_a_1484_, v_a_1485_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout___boxed(lean_object* v_layout_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v_res_1494_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(v_layout_1490_, v_a_1491_, v_a_1492_);
v_res_1494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1494_, 0, _res.v0);
}
lean_dec(v_a_1492_);
lean_dec_ref(v_a_1491_);
return v_res_1494_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(lean_object* v_msg_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v___f_1499_; lean_object* v___x_8425__overap_1500_; lean_object* v___x_1501_; 
v___f_1499_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0___closed__0));
v___x_8425__overap_1500_ = lean_panic_fn_borrowed(v___f_1499_, v_msg_1495_);
lean_inc(v___y_1497_);
lean_inc_ref(v___y_1496_);
v___x_1501_ = lean_apply_3(v___x_8425__overap_1500_, v___y_1496_, v___y_1497_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1501_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1501_);
lean_dec_ref(v___x_1501_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1___boxed(lean_object* v_msg_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v_res_1506_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(v_msg_1502_, v___y_1503_, v___y_1504_);
v_res_1506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1506_, 0, _res.v0);
}
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
return v_res_1506_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(lean_object* v_msg_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v___f_1514_; lean_object* v___x_8435__overap_1515_; lean_object* v___x_1516_; 
v___f_1514_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___closed__0));
v___x_8435__overap_1515_ = lean_panic_fn_borrowed(v___f_1514_, v_msg_1508_);
lean_inc(v___y_1512_);
lean_inc_ref(v___y_1511_);
lean_inc(v___y_1510_);
lean_inc_ref(v___y_1509_);
v___x_1516_ = lean_apply_5(v___x_8435__overap_1515_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1516_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1516_);
lean_dec_ref(v___x_1516_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2___boxed(lean_object* v_msg_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v_res_1523_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(v_msg_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(lean_object* v_size_1524_, size_t v_sz_1525_, size_t v_i_1526_, lean_object* v_bs_1527_, lean_object* v___y_1528_){
_start:
{
uint8_t v___x_1529_; 
v___x_1529_ = lean_usize_dec_lt(v_i_1526_, v_sz_1525_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1530_; 
v___x_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1530_, 0, v_bs_1527_);
lean_ctor_set(v___x_1530_, 1, v___y_1528_);
return v___x_1530_;
}
else
{
lean_object* v_v_1531_; lean_object* v___x_1532_; lean_object* v_bs_x27_1533_; lean_object* v_fst_1535_; lean_object* v_snd_1536_; 
v_v_1531_ = lean_array_uget(v_bs_1527_, v_i_1526_);
v___x_1532_ = lean_unsigned_to_nat(0u);
v_bs_x27_1533_ = lean_array_uset(v_bs_1527_, v_i_1526_, v___x_1532_);
if (lean_obj_tag(v_v_1531_) == 3)
{
lean_object* v_sz_1541_; lean_object* v_type_1542_; uint8_t v___x_1543_; 
v_sz_1541_ = lean_ctor_get(v_v_1531_, 0);
v_type_1542_ = lean_ctor_get(v_v_1531_, 2);
v___x_1543_ = lean_nat_dec_eq(v_sz_1541_, v_size_1524_);
if (v___x_1543_ == 0)
{
v_fst_1535_ = v_v_1531_;
v_snd_1536_ = v___y_1528_;
goto v___jp_1534_;
}
else
{
lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1551_; 
lean_inc_ref(v_type_1542_);
lean_inc(v_sz_1541_);
v_isSharedCheck_1551_ = !lean_is_exclusive(v_v_1531_);
if (v_isSharedCheck_1551_ == 0)
{
lean_object* v_unused_1552_; lean_object* v_unused_1553_; lean_object* v_unused_1554_; 
v_unused_1552_ = lean_ctor_get(v_v_1531_, 2);
lean_dec(v_unused_1552_);
v_unused_1553_ = lean_ctor_get(v_v_1531_, 1);
lean_dec(v_unused_1553_);
v_unused_1554_ = lean_ctor_get(v_v_1531_, 0);
lean_dec(v_unused_1554_);
v___x_1545_ = v_v_1531_;
v_isShared_1546_ = v_isSharedCheck_1551_;
goto v_resetjp_1544_;
}
else
{
lean_dec(v_v_1531_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1551_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1547_; lean_object* v___x_1549_; 
v___x_1547_ = lean_nat_add(v___y_1528_, v_sz_1541_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 1, v___y_1528_);
v___x_1549_ = v___x_1545_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_sz_1541_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v___y_1528_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_type_1542_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
v_fst_1535_ = v___x_1549_;
v_snd_1536_ = v___x_1547_;
goto v___jp_1534_;
}
}
}
}
else
{
v_fst_1535_ = v_v_1531_;
v_snd_1536_ = v___y_1528_;
goto v___jp_1534_;
}
v___jp_1534_:
{
size_t v___x_1537_; size_t v___x_1538_; lean_object* v___x_1539_; 
v___x_1537_ = ((size_t)1ULL);
v___x_1538_ = lean_usize_add(v_i_1526_, v___x_1537_);
v___x_1539_ = lean_array_uset(v_bs_x27_1533_, v_i_1526_, v_fst_1535_);
v_i_1526_ = v___x_1538_;
v_bs_1527_ = v___x_1539_;
v___y_1528_ = v_snd_1536_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0___boxed(lean_object* v_size_1555_, lean_object* v_sz_1556_, lean_object* v_i_1557_, lean_object* v_bs_1558_, lean_object* v___y_1559_){
_start:
{
size_t v_sz_boxed_1560_; size_t v_i_boxed_1561_; lean_object* v_res_1562_; 
v_sz_boxed_1560_ = lean_unbox_usize(v_sz_1556_);
lean_dec(v_sz_1556_);
v_i_boxed_1561_ = lean_unbox_usize(v_i_1557_);
lean_dec(v_i_1557_);
v_res_1562_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(v_size_1555_, v_sz_boxed_1560_, v_i_boxed_1561_, v_bs_1558_, v___y_1559_);
lean_dec(v_size_1555_);
return v_res_1562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0(lean_object* v_fields_1563_, lean_object* v_size_1564_, lean_object* v_nextOffset_1565_){
_start:
{
size_t v_sz_1566_; size_t v___x_1567_; lean_object* v___x_1568_; 
v_sz_1566_ = lean_array_size(v_fields_1563_);
v___x_1567_ = ((size_t)0ULL);
v___x_1568_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__0(v_size_1564_, v_sz_1566_, v___x_1567_, v_fields_1563_, v_nextOffset_1565_);
return v___x_1568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0___boxed(lean_object* v_fields_1569_, lean_object* v_size_1570_, lean_object* v_nextOffset_1571_){
_start:
{
lean_object* v_res_1572_; 
v_res_1572_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__0(v_fields_1569_, v_size_1570_, v_nextOffset_1571_);
lean_dec(v_size_1570_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(size_t v_sz_1573_, size_t v_i_1574_, lean_object* v_bs_1575_){
_start:
{
uint8_t v___x_1576_; 
v___x_1576_ = lean_usize_dec_lt(v_i_1574_, v_sz_1573_);
if (v___x_1576_ == 0)
{
return v_bs_1575_;
}
else
{
lean_object* v_v_1577_; lean_object* v___x_1578_; lean_object* v_bs_x27_1579_; lean_object* v___y_1581_; 
v_v_1577_ = lean_array_uget(v_bs_1575_, v_i_1574_);
v___x_1578_ = lean_unsigned_to_nat(0u);
v_bs_x27_1579_ = lean_array_uset(v_bs_1575_, v_i_1574_, v___x_1578_);
if (lean_obj_tag(v_v_1577_) == 1)
{
lean_object* v_i_1586_; lean_object* v_type_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v_i_1586_ = lean_ctor_get(v_v_1577_, 0);
v_type_1587_ = lean_ctor_get(v_v_1577_, 1);
v___x_1588_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_1589_ = lean_nat_div(v_i_1586_, v___x_1588_);
v___x_1590_ = lean_nat_dec_eq(v___x_1589_, v___x_1578_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_inc_ref(v_type_1587_);
lean_inc(v_i_1586_);
lean_dec_ref_known(v_v_1577_, 2);
v___x_1591_ = lean_nat_mod(v_i_1586_, v___x_1588_);
lean_dec(v_i_1586_);
v___x_1592_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1589_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
lean_ctor_set(v___x_1592_, 2, v_type_1587_);
v___y_1581_ = v___x_1592_;
goto v___jp_1580_;
}
else
{
lean_dec(v___x_1589_);
v___y_1581_ = v_v_1577_;
goto v___jp_1580_;
}
}
else
{
v___y_1581_ = v_v_1577_;
goto v___jp_1580_;
}
v___jp_1580_:
{
size_t v___x_1582_; size_t v___x_1583_; lean_object* v___x_1584_; 
v___x_1582_ = ((size_t)1ULL);
v___x_1583_ = lean_usize_add(v_i_1574_, v___x_1582_);
v___x_1584_ = lean_array_uset(v_bs_x27_1579_, v_i_1574_, v___y_1581_);
v_i_1574_ = v___x_1583_;
v_bs_1575_ = v___x_1584_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5___boxed(lean_object* v_sz_1593_, lean_object* v_i_1594_, lean_object* v_bs_1595_){
_start:
{
size_t v_sz_boxed_1596_; size_t v_i_boxed_1597_; lean_object* v_res_1598_; 
v_sz_boxed_1596_ = lean_unbox_usize(v_sz_1593_);
lean_dec(v_sz_1593_);
v_i_boxed_1597_ = lean_unbox_usize(v_i_1594_);
lean_dec(v_i_1594_);
v_res_1598_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(v_sz_boxed_1596_, v_i_boxed_1597_, v_bs_1595_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(size_t v_sz_1599_, size_t v_i_1600_, lean_object* v_bs_1601_, lean_object* v___y_1602_){
_start:
{
uint8_t v___x_1603_; 
v___x_1603_ = lean_usize_dec_lt(v_i_1600_, v_sz_1599_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; 
v___x_1604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1604_, 0, v_bs_1601_);
lean_ctor_set(v___x_1604_, 1, v___y_1602_);
return v___x_1604_;
}
else
{
lean_object* v_v_1605_; lean_object* v___x_1606_; lean_object* v_bs_x27_1607_; lean_object* v_fst_1609_; lean_object* v_snd_1610_; 
v_v_1605_ = lean_array_uget(v_bs_1601_, v_i_1600_);
v___x_1606_ = lean_unsigned_to_nat(0u);
v_bs_x27_1607_ = lean_array_uset(v_bs_1601_, v_i_1600_, v___x_1606_);
if (lean_obj_tag(v_v_1605_) == 2)
{
lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1623_; 
v_isSharedCheck_1623_ = !lean_is_exclusive(v_v_1605_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; 
v_unused_1624_ = lean_ctor_get(v_v_1605_, 0);
lean_dec(v_unused_1624_);
v___x_1616_ = v_v_1605_;
v_isShared_1617_ = v_isSharedCheck_1623_;
goto v_resetjp_1615_;
}
else
{
lean_dec(v_v_1605_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1623_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1621_; 
v___x_1618_ = lean_unsigned_to_nat(1u);
v___x_1619_ = lean_nat_add(v___y_1602_, v___x_1618_);
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 0, v___y_1602_);
v___x_1621_ = v___x_1616_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___y_1602_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
v_fst_1609_ = v___x_1621_;
v_snd_1610_ = v___x_1619_;
goto v___jp_1608_;
}
}
}
else
{
v_fst_1609_ = v_v_1605_;
v_snd_1610_ = v___y_1602_;
goto v___jp_1608_;
}
v___jp_1608_:
{
size_t v___x_1611_; size_t v___x_1612_; lean_object* v___x_1613_; 
v___x_1611_ = ((size_t)1ULL);
v___x_1612_ = lean_usize_add(v_i_1600_, v___x_1611_);
v___x_1613_ = lean_array_uset(v_bs_x27_1607_, v_i_1600_, v_fst_1609_);
v_i_1600_ = v___x_1612_;
v_bs_1601_ = v___x_1613_;
v___y_1602_ = v_snd_1610_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4___boxed(lean_object* v_sz_1625_, lean_object* v_i_1626_, lean_object* v_bs_1627_, lean_object* v___y_1628_){
_start:
{
size_t v_sz_boxed_1629_; size_t v_i_boxed_1630_; lean_object* v_res_1631_; 
v_sz_boxed_1629_ = lean_unbox_usize(v_sz_1625_);
lean_dec(v_sz_1625_);
v_i_boxed_1630_ = lean_unbox_usize(v_i_1626_);
lean_dec(v_i_1626_);
v_res_1631_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(v_sz_boxed_1629_, v_i_boxed_1630_, v_bs_1627_, v___y_1628_);
return v_res_1631_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1633_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_1634_ = lean_unsigned_to_nat(15u);
v___x_1635_ = lean_unsigned_to_nat(292u);
v___x_1636_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0));
v___x_1637_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_1638_ = l_mkPanicMessageWithDecl(v___x_1637_, v___x_1636_, v___x_1635_, v___x_1634_, v___x_1633_);
return v___x_1638_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(lean_object* v___f_1639_, lean_object* v_fst_1640_, lean_object* v_fst_1641_, lean_object* v_fst_1642_, lean_object* v_fst_1643_, lean_object* v_snd_1644_, lean_object* v_x_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v___x_1651_; lean_object* v___y_1652_; uint8_t v___y_1653_; 
v___x_1651_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__2(v___x_1651_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
v___y_1652_ = _res.v0;
v___y_1653_ = _res.v1;
}
if (v___y_1653_ == 0)
{
lean_object* v___x_1654_; 
lean_inc(v___y_1649_);
lean_inc_ref(v___y_1648_);
lean_inc(v___y_1647_);
lean_inc_ref(v___y_1646_);
v___x_1654_ = lean_apply_11(v___f_1639_, v___y_1652_, v_fst_1640_, v_fst_1641_, v_fst_1642_, v_fst_1643_, v_snd_1644_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1654_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1654_);
lean_dec_ref(v___x_1654_);
return _res;
}
else
{
uint8_t v_tag_1655_; 
lean_dec(v_snd_1644_);
lean_dec(v_fst_1643_);
lean_dec(v_fst_1642_);
lean_dec(v_fst_1641_);
lean_dec(v_fst_1640_);
lean_dec_ref(v___f_1639_);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v___y_1652_, v_tag_1655_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___boxed(lean_object* v___f_1656_, lean_object* v_fst_1657_, lean_object* v_fst_1658_, lean_object* v_fst_1659_, lean_object* v_fst_1660_, lean_object* v_snd_1661_, lean_object* v_x_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
lean_object* v_res_1668_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1656_, v_fst_1657_, v_fst_1658_, v_fst_1659_, v_fst_1660_, v_snd_1661_, v_x_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
v_res_1668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1668_, 0, _res.v0);
}
lean_dec(v___y_1666_);
lean_dec_ref(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1663_);
lean_dec_ref(v_x_1662_);
return v_res_1668_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(lean_object* v_fst_1669_, lean_object* v_ctorField_1670_, lean_object* v_nextIdx_1671_, uint8_t v_has1BScalar_1672_, uint8_t v_has2BScalar_1673_, uint8_t v_has4BScalar_1674_, uint8_t v_has8BScalar_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; uint8_t v_tag_1692_; 
v___x_1681_ = lean_array_push(v_fst_1669_, v_ctorField_1670_);
v___x_1682_ = lean_box(v_has4BScalar_1674_);
v___x_1683_ = lean_box(v_has8BScalar_1675_);
v___x_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1682_);
lean_ctor_set(v___x_1684_, 1, v___x_1683_);
v___x_1685_ = lean_box(v_has2BScalar_1673_);
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1685_);
lean_ctor_set(v___x_1686_, 1, v___x_1684_);
v___x_1687_ = lean_box(v_has1BScalar_1672_);
v___x_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
lean_ctor_set(v___x_1688_, 1, v___x_1686_);
v___x_1689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1689_, 0, v_nextIdx_1671_);
lean_ctor_set(v___x_1689_, 1, v___x_1688_);
v___x_1690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1690_, 0, v___x_1681_);
lean_ctor_set(v___x_1690_, 1, v___x_1689_);
v___x_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
v_tag_1692_ = 0;
struct lean_results_1 _res = {v___x_1691_, v_tag_1692_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0___boxed(lean_object* v_fst_1693_, lean_object* v_ctorField_1694_, lean_object* v_nextIdx_1695_, lean_object* v_has1BScalar_1696_, lean_object* v_has2BScalar_1697_, lean_object* v_has4BScalar_1698_, lean_object* v_has8BScalar_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
uint8_t v_has1BScalar_boxed_1705_; uint8_t v_has2BScalar_boxed_1706_; uint8_t v_has4BScalar_boxed_1707_; uint8_t v_has8BScalar_boxed_1708_; lean_object* v_res_1709_; 
v_has1BScalar_boxed_1705_ = lean_unbox(v_has1BScalar_1696_);
v_has2BScalar_boxed_1706_ = lean_unbox(v_has2BScalar_1697_);
v_has4BScalar_boxed_1707_ = lean_unbox(v_has4BScalar_1698_);
v_has8BScalar_boxed_1708_ = lean_unbox(v_has8BScalar_1699_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1693_, v_ctorField_1694_, v_nextIdx_1695_, v_has1BScalar_boxed_1705_, v_has2BScalar_boxed_1706_, v_has4BScalar_boxed_1707_, v_has8BScalar_boxed_1708_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_);
v_res_1709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1709_, 0, _res.v0);
}
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
return v_res_1709_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(lean_object* v_fst_1710_, lean_object* v___x_1711_, lean_object* v_a_1712_, lean_object* v___f_1713_, lean_object* v_fst_1714_, lean_object* v_fst_1715_, lean_object* v_fst_1716_, lean_object* v_snd_1717_, lean_object* v_00___1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1724_ = lean_nat_add(v_fst_1710_, v___x_1711_);
v___x_1725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1725_, 0, v_fst_1710_);
lean_ctor_set(v___x_1725_, 1, v_a_1712_);
lean_inc(v___y_1722_);
lean_inc_ref(v___y_1721_);
lean_inc(v___y_1720_);
lean_inc_ref(v___y_1719_);
v___x_1726_ = lean_apply_11(v___f_1713_, v___x_1725_, v___x_1724_, v_fst_1714_, v_fst_1715_, v_fst_1716_, v_snd_1717_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1726_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1726_);
lean_dec_ref(v___x_1726_);
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2___boxed(lean_object* v_fst_1727_, lean_object* v___x_1728_, lean_object* v_a_1729_, lean_object* v___f_1730_, lean_object* v_fst_1731_, lean_object* v_fst_1732_, lean_object* v_fst_1733_, lean_object* v_snd_1734_, lean_object* v_00___1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_){
_start:
{
lean_object* v_res_1741_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1727_, v___x_1728_, v_a_1729_, v___f_1730_, v_fst_1731_, v_fst_1732_, v_fst_1733_, v_snd_1734_, v_00___1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_);
v_res_1741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1741_, 0, _res.v0);
}
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1738_);
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___x_1728_);
return v_res_1741_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(lean_object* v_a_1744_, lean_object* v_b_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_array_1751_; lean_object* v_start_1752_; lean_object* v_stop_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1932_; 
v_array_1751_ = lean_ctor_get(v_a_1744_, 0);
v_start_1752_ = lean_ctor_get(v_a_1744_, 1);
v_stop_1753_ = lean_ctor_get(v_a_1744_, 2);
v_isSharedCheck_1932_ = !lean_is_exclusive(v_a_1744_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1755_ = v_a_1744_;
v_isShared_1756_ = v_isSharedCheck_1932_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_stop_1753_);
lean_inc(v_start_1752_);
lean_inc(v_array_1751_);
lean_dec(v_a_1744_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1932_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
uint8_t v___x_1757_; 
v___x_1757_ = lean_nat_dec_lt(v_start_1752_, v_stop_1753_);
if (v___x_1757_ == 0)
{
uint8_t v_tag_1758_; 
lean_del_object(v___x_1755_);
lean_dec(v_stop_1753_);
lean_dec(v_start_1752_);
lean_dec_ref(v_array_1751_);
v_tag_1758_ = 0;
struct lean_results_1 _res = {v_b_1745_, v_tag_1758_};
return _res;
}
else
{
lean_object* v_snd_1759_; lean_object* v_snd_1760_; lean_object* v_snd_1761_; lean_object* v_snd_1762_; lean_object* v_fst_1763_; lean_object* v_fst_1764_; lean_object* v_fst_1765_; lean_object* v_fst_1766_; lean_object* v_fst_1767_; lean_object* v_snd_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1773_; 
v_snd_1759_ = lean_ctor_get(v_b_1745_, 1);
lean_inc(v_snd_1759_);
v_snd_1760_ = lean_ctor_get(v_snd_1759_, 1);
lean_inc(v_snd_1760_);
v_snd_1761_ = lean_ctor_get(v_snd_1760_, 1);
lean_inc(v_snd_1761_);
v_snd_1762_ = lean_ctor_get(v_snd_1761_, 1);
lean_inc(v_snd_1762_);
v_fst_1763_ = lean_ctor_get(v_b_1745_, 0);
lean_inc(v_fst_1763_);
lean_dec_ref(v_b_1745_);
v_fst_1764_ = lean_ctor_get(v_snd_1759_, 0);
lean_inc(v_fst_1764_);
lean_dec(v_snd_1759_);
v_fst_1765_ = lean_ctor_get(v_snd_1760_, 0);
lean_inc(v_fst_1765_);
lean_dec(v_snd_1760_);
v_fst_1766_ = lean_ctor_get(v_snd_1761_, 0);
lean_inc(v_fst_1766_);
lean_dec(v_snd_1761_);
v_fst_1767_ = lean_ctor_get(v_snd_1762_, 0);
lean_inc(v_fst_1767_);
v_snd_1768_ = lean_ctor_get(v_snd_1762_, 1);
lean_inc(v_snd_1768_);
lean_dec(v_snd_1762_);
v___x_1769_ = lean_unsigned_to_nat(0u);
v___x_1770_ = lean_unsigned_to_nat(1u);
v___x_1771_ = lean_nat_add(v_start_1752_, v___x_1770_);
lean_inc_ref(v_array_1751_);
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 1, v___x_1771_);
v___x_1773_ = v___x_1755_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v_array_1751_);
lean_ctor_set(v_reuseFailAlloc_1931_, 1, v___x_1771_);
lean_ctor_set(v_reuseFailAlloc_1931_, 2, v_stop_1753_);
v___x_1773_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___y_1775_; lean_object* v___x_1784_; lean_object* v___f_1785_; lean_object* v___y_1786_; uint8_t v___y_1787_; 
v___x_1784_ = lean_array_fget(v_array_1751_, v_start_1752_);
lean_dec(v_start_1752_);
lean_dec_ref(v_array_1751_);
lean_inc(v_fst_1763_);
v___f_1785_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_1785_, 0, v_fst_1763_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_getMonoFieldType(v___x_1784_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___y_1786_ = _res.v0;
v___y_1787_ = _res.v1;
}
lean_dec(v___x_1784_);
if (v___y_1787_ == 0)
{
lean_object* v___y_1788_; uint8_t v___y_1789_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toImpureType(v___y_1786_, v___y_1748_, v___y_1749_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
if (v___y_1789_ == 0)
{
if (lean_obj_tag(v___y_1788_) == 4)
{
lean_object* v_declName_1790_; 
v_declName_1790_ = lean_ctor_get(v___y_1788_, 0);
if (lean_obj_tag(v_declName_1790_) == 1)
{
lean_object* v_pre_1791_; 
v_pre_1791_ = lean_ctor_get(v_declName_1790_, 0);
if (lean_obj_tag(v_pre_1791_) == 0)
{
lean_object* v_us_1792_; lean_object* v_str_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v_us_1792_ = lean_ctor_get(v___y_1788_, 1);
v_str_1793_ = lean_ctor_get(v_declName_1790_, 1);
v___x_1794_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType___closed__0));
v___x_1795_ = lean_string_dec_eq(v_str_1793_, v___x_1794_);
if (v___x_1795_ == 0)
{
lean_object* v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__0));
v___x_1797_ = lean_string_dec_eq(v_str_1793_, v___x_1796_);
if (v___x_1797_ == 0)
{
lean_object* v___x_1798_; uint8_t v___x_1799_; 
v___x_1798_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__10));
v___x_1799_ = lean_string_dec_eq(v_str_1793_, v___x_1798_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; uint8_t v___x_1801_; 
v___x_1800_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__1));
v___x_1801_ = lean_string_dec_eq(v_str_1793_, v___x_1800_);
if (v___x_1801_ == 0)
{
lean_object* v___x_1802_; uint8_t v___x_1803_; 
v___x_1802_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__4));
v___x_1803_ = lean_string_dec_eq(v_str_1793_, v___x_1802_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; uint8_t v___x_1805_; 
v___x_1804_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__6));
v___x_1805_ = lean_string_dec_eq(v_str_1793_, v___x_1804_);
if (v___x_1805_ == 0)
{
lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__9));
v___x_1807_ = lean_string_dec_eq(v_str_1793_, v___x_1806_);
if (v___x_1807_ == 0)
{
lean_object* v___x_1808_; uint8_t v___x_1809_; 
v___x_1808_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__6));
v___x_1809_ = lean_string_dec_eq(v_str_1793_, v___x_1808_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__3));
v___x_1811_ = lean_string_dec_eq(v_str_1793_, v___x_1810_);
if (v___x_1811_ == 0)
{
lean_object* v___x_1812_; uint8_t v___x_1813_; 
v___x_1812_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__0));
v___x_1813_ = lean_string_dec_eq(v_str_1793_, v___x_1812_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1814_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__3));
v___x_1815_ = lean_string_dec_eq(v_str_1793_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; uint8_t v___x_1817_; 
v___x_1816_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__2));
v___x_1817_ = lean_string_dec_eq(v_str_1793_, v___x_1816_);
if (v___x_1817_ == 0)
{
lean_object* v___x_1818_; 
lean_dec(v_fst_1763_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___y_1788_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1818_, 0, _res.v0);
}
lean_dec_ref_known(v___y_1788_, 2);
v___y_1775_ = v___x_1818_;
goto v___jp_1774_;
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; uint8_t v___x_1824_; uint8_t v___x_1825_; lean_object* v___x_1826_; 
lean_dec_ref(v___f_1785_);
lean_dec(v_snd_1768_);
v___x_1819_ = lean_unsigned_to_nat(8u);
v___x_1820_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__20));
v___x_1821_ = l_Lean_Expr_const___override(v___x_1820_, v_us_1792_);
v___x_1822_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1819_);
lean_ctor_set(v___x_1822_, 1, v___x_1769_);
lean_ctor_set(v___x_1822_, 2, v___x_1821_);
v___x_1823_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1824_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1825_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1822_, v_fst_1764_, v___x_1823_, v___x_1824_, v___x_1825_, v___x_1817_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1826_, 0, _res.v0);
}
v___y_1775_ = v___x_1826_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
lean_dec(v_fst_1763_);
v___x_1827_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1816_);
v___x_1828_ = l_Lean_Expr_const___override(v___x_1827_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1828_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1829_, 0, _res.v0);
}
lean_dec_ref(v___x_1828_);
v___y_1775_ = v___x_1829_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; uint8_t v___x_1834_; uint8_t v___x_1835_; uint8_t v___x_1836_; lean_object* v___x_1837_; 
lean_dec_ref(v___f_1785_);
lean_dec(v_fst_1767_);
v___x_1830_ = lean_unsigned_to_nat(4u);
v___x_1831_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__17));
v___x_1832_ = l_Lean_Expr_const___override(v___x_1831_, v_us_1792_);
v___x_1833_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1833_, 0, v___x_1830_);
lean_ctor_set(v___x_1833_, 1, v___x_1769_);
lean_ctor_set(v___x_1833_, 2, v___x_1832_);
v___x_1834_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1835_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1836_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1833_, v_fst_1764_, v___x_1834_, v___x_1835_, v___x_1815_, v___x_1836_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1837_, 0, _res.v0);
}
v___y_1775_ = v___x_1837_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; 
lean_dec(v_fst_1763_);
v___x_1838_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1814_);
v___x_1839_ = l_Lean_Expr_const___override(v___x_1838_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1839_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1840_, 0, _res.v0);
}
lean_dec_ref(v___x_1839_);
v___y_1775_ = v___x_1840_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; uint8_t v___x_1845_; uint8_t v___x_1846_; uint8_t v___x_1847_; lean_object* v___x_1848_; 
lean_dec_ref(v___f_1785_);
lean_dec(v_snd_1768_);
v___x_1841_ = lean_unsigned_to_nat(8u);
v___x_1842_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_builtinImpureType_x3f___closed__26));
v___x_1843_ = l_Lean_Expr_const___override(v___x_1842_, v_us_1792_);
v___x_1844_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1841_);
lean_ctor_set(v___x_1844_, 1, v___x_1769_);
lean_ctor_set(v___x_1844_, 2, v___x_1843_);
v___x_1845_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1846_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1847_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1844_, v_fst_1764_, v___x_1845_, v___x_1846_, v___x_1847_, v___x_1813_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1848_, 0, _res.v0);
}
v___y_1775_ = v___x_1848_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
lean_dec(v_fst_1763_);
v___x_1849_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1812_);
v___x_1850_ = l_Lean_Expr_const___override(v___x_1849_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1850_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1851_, 0, _res.v0);
}
lean_dec_ref(v___x_1850_);
v___y_1775_ = v___x_1851_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; uint8_t v___x_1857_; uint8_t v___x_1858_; lean_object* v___x_1859_; 
lean_dec_ref(v___f_1785_);
lean_dec(v_fst_1767_);
v___x_1852_ = lean_unsigned_to_nat(4u);
v___x_1853_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__4));
v___x_1854_ = l_Lean_Expr_const___override(v___x_1853_, v_us_1792_);
v___x_1855_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1852_);
lean_ctor_set(v___x_1855_, 1, v___x_1769_);
lean_ctor_set(v___x_1855_, 2, v___x_1854_);
v___x_1856_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1857_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1858_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1855_, v_fst_1764_, v___x_1856_, v___x_1857_, v___x_1811_, v___x_1858_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1859_, 0, _res.v0);
}
v___y_1775_ = v___x_1859_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
lean_dec(v_fst_1763_);
v___x_1860_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1810_);
v___x_1861_ = l_Lean_Expr_const___override(v___x_1860_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1861_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1862_, 0, _res.v0);
}
lean_dec_ref(v___x_1861_);
v___y_1775_ = v___x_1862_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; uint8_t v___x_1867_; uint8_t v___x_1868_; uint8_t v___x_1869_; lean_object* v___x_1870_; 
lean_dec_ref(v___f_1785_);
lean_dec(v_fst_1766_);
v___x_1863_ = lean_unsigned_to_nat(2u);
v___x_1864_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__7));
v___x_1865_ = l_Lean_Expr_const___override(v___x_1864_, v_us_1792_);
v___x_1866_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1863_);
lean_ctor_set(v___x_1866_, 1, v___x_1769_);
lean_ctor_set(v___x_1866_, 2, v___x_1865_);
v___x_1867_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1868_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
v___x_1869_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1866_, v_fst_1764_, v___x_1867_, v___x_1809_, v___x_1868_, v___x_1869_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1870_, 0, _res.v0);
}
v___y_1775_ = v___x_1870_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
lean_dec(v_fst_1763_);
v___x_1871_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1808_);
v___x_1872_ = l_Lean_Expr_const___override(v___x_1871_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1872_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1873_, 0, _res.v0);
}
lean_dec_ref(v___x_1872_);
v___y_1775_ = v___x_1873_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; uint8_t v___x_1877_; uint8_t v___x_1878_; uint8_t v___x_1879_; lean_object* v___x_1880_; 
lean_dec_ref(v___f_1785_);
lean_dec(v_fst_1765_);
v___x_1874_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeForEnum___closed__10));
v___x_1875_ = l_Lean_Expr_const___override(v___x_1874_, v_us_1792_);
v___x_1876_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1770_);
lean_ctor_set(v___x_1876_, 1, v___x_1769_);
lean_ctor_set(v___x_1876_, 2, v___x_1875_);
v___x_1877_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1878_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
v___x_1879_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1876_, v_fst_1764_, v___x_1807_, v___x_1877_, v___x_1878_, v___x_1879_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1880_, 0, _res.v0);
}
v___y_1775_ = v___x_1880_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; 
lean_dec(v_fst_1763_);
v___x_1881_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1806_);
v___x_1882_ = l_Lean_Expr_const___override(v___x_1881_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1882_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1883_, 0, _res.v0);
}
lean_dec_ref(v___x_1882_);
v___y_1775_ = v___x_1883_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1884_; uint8_t v___x_1885_; uint8_t v___x_1886_; uint8_t v___x_1887_; uint8_t v___x_1888_; lean_object* v___x_1889_; 
lean_dec_ref(v___f_1785_);
v___x_1884_ = lean_box(4);
v___x_1885_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1886_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1887_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
v___x_1888_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1884_, v_fst_1764_, v___x_1885_, v___x_1886_, v___x_1887_, v___x_1888_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1889_, 0, _res.v0);
}
v___y_1775_ = v___x_1889_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
lean_dec(v_fst_1763_);
v___x_1890_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1804_);
v___x_1891_ = l_Lean_Expr_const___override(v___x_1890_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1891_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1892_, 0, _res.v0);
}
lean_dec_ref(v___x_1891_);
v___y_1775_ = v___x_1892_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1893_; uint8_t v___x_1894_; uint8_t v___x_1895_; uint8_t v___x_1896_; uint8_t v___x_1897_; lean_object* v___x_1898_; 
lean_dec_ref(v___f_1785_);
v___x_1893_ = lean_box(0);
v___x_1894_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1895_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1896_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
v___x_1897_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1893_, v_fst_1764_, v___x_1894_, v___x_1895_, v___x_1896_, v___x_1897_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1898_, 0, _res.v0);
}
v___y_1775_ = v___x_1898_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
lean_dec(v_fst_1763_);
v___x_1899_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1802_);
v___x_1900_ = l_Lean_Expr_const___override(v___x_1899_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1900_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1901_, 0, _res.v0);
}
lean_dec_ref(v___x_1900_);
v___y_1775_ = v___x_1901_;
goto v___jp_1774_;
}
}
}
else
{
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1902_; uint8_t v___x_1903_; uint8_t v___x_1904_; uint8_t v___x_1905_; uint8_t v___x_1906_; lean_object* v___x_1907_; 
lean_dec_ref(v___f_1785_);
v___x_1902_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___closed__0));
v___x_1903_ = lean_unbox(v_fst_1765_);
lean_dec(v_fst_1765_);
v___x_1904_ = lean_unbox(v_fst_1766_);
lean_dec(v_fst_1766_);
v___x_1905_ = lean_unbox(v_fst_1767_);
lean_dec(v_fst_1767_);
v___x_1906_ = lean_unbox(v_snd_1768_);
lean_dec(v_snd_1768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__0(v_fst_1763_, v___x_1902_, v_fst_1764_, v___x_1903_, v___x_1904_, v___x_1905_, v___x_1906_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1907_, 0, _res.v0);
}
v___y_1775_ = v___x_1907_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
lean_dec(v_fst_1763_);
v___x_1908_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1800_);
v___x_1909_ = l_Lean_Expr_const___override(v___x_1908_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1909_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1910_, 0, _res.v0);
}
lean_dec_ref(v___x_1909_);
v___y_1775_ = v___x_1910_;
goto v___jp_1774_;
}
}
}
else
{
lean_dec(v_fst_1763_);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1911_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1764_, v___x_1770_, v___y_1788_, v___f_1785_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1911_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1912_, 0, _res.v0);
}
v___y_1775_ = v___x_1912_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
v___x_1913_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1798_);
v___x_1914_ = l_Lean_Expr_const___override(v___x_1913_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1914_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1915_, 0, _res.v0);
}
lean_dec_ref(v___x_1914_);
v___y_1775_ = v___x_1915_;
goto v___jp_1774_;
}
}
}
else
{
lean_dec(v_fst_1763_);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1916_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1764_, v___x_1770_, v___y_1788_, v___f_1785_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1916_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1917_, 0, _res.v0);
}
v___y_1775_ = v___x_1917_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
v___x_1918_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1796_);
v___x_1919_ = l_Lean_Expr_const___override(v___x_1918_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1919_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1920_, 0, _res.v0);
}
lean_dec_ref(v___x_1919_);
v___y_1775_ = v___x_1920_;
goto v___jp_1774_;
}
}
}
else
{
lean_dec(v_fst_1763_);
if (lean_obj_tag(v_us_1792_) == 0)
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__2(v_fst_1764_, v___x_1770_, v___y_1788_, v___f_1785_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1921_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1922_, 0, _res.v0);
}
v___y_1775_ = v___x_1922_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
lean_inc(v_pre_1791_);
lean_inc(v_us_1792_);
lean_dec_ref_known(v___y_1788_, 2);
v___x_1923_ = l_Lean_Name_str___override(v_pre_1791_, v___x_1794_);
v___x_1924_ = l_Lean_Expr_const___override(v___x_1923_, v_us_1792_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___x_1924_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1925_, 0, _res.v0);
}
lean_dec_ref(v___x_1924_);
v___y_1775_ = v___x_1925_;
goto v___jp_1774_;
}
}
}
else
{
lean_object* v___x_1926_; 
lean_dec(v_fst_1763_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___y_1788_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1926_, 0, _res.v0);
}
lean_dec_ref_known(v___y_1788_, 2);
v___y_1775_ = v___x_1926_;
goto v___jp_1774_;
}
}
else
{
lean_object* v___x_1927_; 
lean_dec(v_fst_1763_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___y_1788_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1927_, 0, _res.v0);
}
lean_dec_ref_known(v___y_1788_, 2);
v___y_1775_ = v___x_1927_;
goto v___jp_1774_;
}
}
else
{
lean_object* v___x_1928_; 
lean_dec(v_fst_1763_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1(v___f_1785_, v_fst_1764_, v_fst_1765_, v_fst_1766_, v_fst_1767_, v_snd_1768_, v___y_1788_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___x_1928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1928_, 0, _res.v0);
}
lean_dec(v___y_1788_);
v___y_1775_ = v___x_1928_;
goto v___jp_1774_;
}
}
else
{
uint8_t v_tag_1929_; 
lean_dec_ref(v___f_1785_);
lean_dec_ref(v___x_1773_);
lean_dec(v_snd_1768_);
lean_dec(v_fst_1767_);
lean_dec(v_fst_1766_);
lean_dec(v_fst_1765_);
lean_dec(v_fst_1764_);
lean_dec(v_fst_1763_);
v_tag_1929_ = 1;
struct lean_results_1 _res = {v___y_1788_, v_tag_1929_};
return _res;
}
}
else
{
uint8_t v_tag_1930_; 
lean_dec_ref(v___f_1785_);
lean_dec_ref(v___x_1773_);
lean_dec(v_snd_1768_);
lean_dec(v_fst_1767_);
lean_dec(v_fst_1766_);
lean_dec(v_fst_1765_);
lean_dec(v_fst_1764_);
lean_dec(v_fst_1763_);
v_tag_1930_ = 1;
struct lean_results_1 _res = {v___y_1786_, v_tag_1930_};
return _res;
}
v___jp_1774_:
{
if (lean_ptr_tag(v___y_1775_) == 0)
{
lean_object* v_a_1776_; 
v_a_1776_ = lean_ctor_get(v___y_1775_, 0);
lean_inc(v_a_1776_);
lean_dec_ref_known(v___y_1775_, 1);
if (lean_obj_tag(v_a_1776_) == 0)
{
lean_object* v_a_1777_; uint8_t v_tag_1778_; 
lean_dec_ref(v___x_1773_);
v_a_1777_ = lean_ctor_get(v_a_1776_, 0);
lean_inc(v_a_1777_);
lean_dec_ref_known(v_a_1776_, 1);
v_tag_1778_ = 0;
struct lean_results_1 _res = {v_a_1777_, v_tag_1778_};
return _res;
}
else
{
lean_object* v_a_1779_; 
v_a_1779_ = lean_ctor_get(v_a_1776_, 0);
lean_inc(v_a_1779_);
lean_dec_ref_known(v_a_1776_, 1);
v_a_1744_ = v___x_1773_;
v_b_1745_ = v_a_1779_;
goto _start;
}
}
else
{
lean_object* v_a_1782_; uint8_t v_tag_1783_; 
lean_dec_ref(v___x_1773_);
v_a_1782_ = lean_ctor_get(v___y_1775_, 0);
lean_inc(v_a_1782_);
lean_dec_ref_known(v___y_1775_, 1);
v_tag_1783_ = 1;
struct lean_results_1 _res = {v_a_1782_, v_tag_1783_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___boxed(lean_object* v_a_1933_, lean_object* v_b_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_){
_start:
{
lean_object* v_res_1940_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(v_a_1933_, v_b_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_);
v_res_1940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1940_, 0, _res.v0);
}
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
return v_res_1940_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1941_ = lean_unsigned_to_nat(1u);
v___x_1942_ = l_Lean_Compiler_LCNF_spillLinkIdx;
v___x_1943_ = lean_nat_add(v___x_1942_, v___x_1941_);
return v___x_1943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1(lean_object* v_ctorName_1944_, lean_object* v_cidx_1945_, lean_object* v_numFields_1946_, lean_object* v_numParams_1947_, uint8_t v___x_1948_, lean_object* v___f_1949_, lean_object* v_params_1950_, lean_object* v_x_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v_fields_1960_; lean_object* v_nextOffset_1961_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___y_1978_; uint8_t v___y_1979_; 
v___x_1965_ = lean_mk_empty_array_with_capacity(v_numFields_1946_);
v___x_1966_ = lean_unsigned_to_nat(0u);
v___x_1967_ = lean_nat_add(v_numParams_1947_, v_numFields_1946_);
v___x_1968_ = l_Array_toSubarray___redArg(v_params_1950_, v_numParams_1947_, v___x_1967_);
v___x_1969_ = lean_box(v___x_1948_);
v___x_1970_ = lean_box(v___x_1948_);
v___x_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1969_);
lean_ctor_set(v___x_1971_, 1, v___x_1970_);
v___x_1972_ = lean_box(v___x_1948_);
v___x_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v___x_1971_);
v___x_1974_ = lean_box(v___x_1948_);
v___x_1975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
lean_ctor_set(v___x_1975_, 1, v___x_1973_);
v___x_1976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1966_);
lean_ctor_set(v___x_1976_, 1, v___x_1975_);
v___x_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1965_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(v___x_1968_, v___x_1977_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
if (v___y_1979_ == 0)
{
lean_object* v_snd_1980_; lean_object* v_snd_1981_; lean_object* v_fst_1982_; lean_object* v_fst_1983_; lean_object* v_fst_1984_; lean_object* v_snd_1985_; lean_object* v___y_1987_; lean_object* v___y_1988_; lean_object* v_fields_1989_; lean_object* v_nextOffset_1990_; lean_object* v_fst_1996_; lean_object* v_snd_1997_; lean_object* v___y_1999_; lean_object* v___y_2000_; lean_object* v_fields_2001_; lean_object* v_nextOffset_2002_; lean_object* v_fst_2008_; lean_object* v_snd_2009_; lean_object* v___y_2011_; lean_object* v___y_2012_; lean_object* v_fields_2013_; lean_object* v_nextOffset_2014_; lean_object* v_fields_2021_; lean_object* v_nextIdx_2022_; lean_object* v___x_2034_; uint8_t v___x_2035_; 
v_snd_1980_ = lean_ctor_get(v___y_1978_, 1);
lean_inc(v_snd_1980_);
v_snd_1981_ = lean_ctor_get(v_snd_1980_, 1);
lean_inc(v_snd_1981_);
v_fst_1982_ = lean_ctor_get(v___y_1978_, 0);
lean_inc(v_fst_1982_);
lean_dec(v___y_1978_);
v_fst_1983_ = lean_ctor_get(v_snd_1980_, 0);
lean_inc(v_fst_1983_);
lean_dec(v_snd_1980_);
v_fst_1984_ = lean_ctor_get(v_snd_1981_, 0);
lean_inc(v_fst_1984_);
v_snd_1985_ = lean_ctor_get(v_snd_1981_, 1);
lean_inc(v_snd_1985_);
lean_dec(v_snd_1981_);
v_fst_1996_ = lean_ctor_get(v_snd_1985_, 0);
lean_inc(v_fst_1996_);
v_snd_1997_ = lean_ctor_get(v_snd_1985_, 1);
lean_inc(v_snd_1997_);
lean_dec(v_snd_1985_);
v_fst_2008_ = lean_ctor_get(v_snd_1997_, 0);
lean_inc(v_fst_2008_);
v_snd_2009_ = lean_ctor_get(v_snd_1997_, 1);
lean_inc(v_snd_2009_);
lean_dec(v_snd_1997_);
v___x_2034_ = l_Lean_Compiler_LCNF_numSpillObjs(v_fst_1983_);
v___x_2035_ = lean_nat_dec_lt(v___x_1966_, v___x_2034_);
lean_dec(v___x_2034_);
if (v___x_2035_ == 0)
{
v_fields_2021_ = v_fst_1982_;
v_nextIdx_2022_ = v_fst_1983_;
goto v___jp_2020_;
}
else
{
size_t v_sz_2036_; size_t v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
lean_dec(v_fst_1983_);
v_sz_2036_ = lean_array_size(v_fst_1982_);
v___x_2037_ = ((size_t)0ULL);
v___x_2038_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__5(v_sz_2036_, v___x_2037_, v_fst_1982_);
v___x_2039_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___closed__0);
v_fields_2021_ = v___x_2038_;
v_nextIdx_2022_ = v___x_2039_;
goto v___jp_2020_;
}
v___jp_1986_:
{
uint8_t v___x_1991_; 
v___x_1991_ = lean_unbox(v_fst_1984_);
lean_dec(v_fst_1984_);
if (v___x_1991_ == 0)
{
lean_dec_ref(v___f_1949_);
v___y_1958_ = v___y_1987_;
v___y_1959_ = v___y_1988_;
v_fields_1960_ = v_fields_1989_;
v_nextOffset_1961_ = v_nextOffset_1990_;
goto v___jp_1957_;
}
else
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v_fst_1994_; lean_object* v_snd_1995_; 
v___x_1992_ = lean_unsigned_to_nat(1u);
v___x_1993_ = lean_apply_3(v___f_1949_, v_fields_1989_, v___x_1992_, v_nextOffset_1990_);
v_fst_1994_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_fst_1994_);
v_snd_1995_ = lean_ctor_get(v___x_1993_, 1);
lean_inc(v_snd_1995_);
lean_dec_ref(v___x_1993_);
v___y_1958_ = v___y_1987_;
v___y_1959_ = v___y_1988_;
v_fields_1960_ = v_fst_1994_;
v_nextOffset_1961_ = v_snd_1995_;
goto v___jp_1957_;
}
}
v___jp_1998_:
{
uint8_t v___x_2003_; 
v___x_2003_ = lean_unbox(v_fst_1996_);
lean_dec(v_fst_1996_);
if (v___x_2003_ == 0)
{
v___y_1987_ = v___y_1999_;
v___y_1988_ = v___y_2000_;
v_fields_1989_ = v_fields_2001_;
v_nextOffset_1990_ = v_nextOffset_2002_;
goto v___jp_1986_;
}
else
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v_fst_2006_; lean_object* v_snd_2007_; 
v___x_2004_ = lean_unsigned_to_nat(2u);
lean_inc_ref(v___f_1949_);
v___x_2005_ = lean_apply_3(v___f_1949_, v_fields_2001_, v___x_2004_, v_nextOffset_2002_);
v_fst_2006_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_fst_2006_);
v_snd_2007_ = lean_ctor_get(v___x_2005_, 1);
lean_inc(v_snd_2007_);
lean_dec_ref(v___x_2005_);
v___y_1987_ = v___y_1999_;
v___y_1988_ = v___y_2000_;
v_fields_1989_ = v_fst_2006_;
v_nextOffset_1990_ = v_snd_2007_;
goto v___jp_1986_;
}
}
v___jp_2010_:
{
uint8_t v___x_2015_; 
v___x_2015_ = lean_unbox(v_fst_2008_);
lean_dec(v_fst_2008_);
if (v___x_2015_ == 0)
{
v___y_1999_ = v___y_2011_;
v___y_2000_ = v___y_2012_;
v_fields_2001_ = v_fields_2013_;
v_nextOffset_2002_ = v_nextOffset_2014_;
goto v___jp_1998_;
}
else
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v_fst_2018_; lean_object* v_snd_2019_; 
v___x_2016_ = lean_unsigned_to_nat(4u);
lean_inc_ref(v___f_1949_);
v___x_2017_ = lean_apply_3(v___f_1949_, v_fields_2013_, v___x_2016_, v_nextOffset_2014_);
v_fst_2018_ = lean_ctor_get(v___x_2017_, 0);
lean_inc(v_fst_2018_);
v_snd_2019_ = lean_ctor_get(v___x_2017_, 1);
lean_inc(v_snd_2019_);
lean_dec_ref(v___x_2017_);
v___y_1999_ = v___y_2011_;
v___y_2000_ = v___y_2012_;
v_fields_2001_ = v_fst_2018_;
v_nextOffset_2002_ = v_snd_2019_;
goto v___jp_1998_;
}
}
v___jp_2020_:
{
size_t v_sz_2023_; size_t v___x_2024_; lean_object* v___x_2025_; lean_object* v_fst_2026_; lean_object* v_snd_2027_; lean_object* v___x_2028_; uint8_t v___x_2029_; 
v_sz_2023_ = lean_array_size(v_fields_2021_);
v___x_2024_ = ((size_t)0ULL);
lean_inc(v_nextIdx_2022_);
v___x_2025_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__4(v_sz_2023_, v___x_2024_, v_fields_2021_, v_nextIdx_2022_);
v_fst_2026_ = lean_ctor_get(v___x_2025_, 0);
lean_inc(v_fst_2026_);
v_snd_2027_ = lean_ctor_get(v___x_2025_, 1);
lean_inc(v_snd_2027_);
lean_dec_ref(v___x_2025_);
v___x_2028_ = lean_nat_sub(v_snd_2027_, v_nextIdx_2022_);
lean_dec(v_snd_2027_);
v___x_2029_ = lean_unbox(v_snd_2009_);
lean_dec(v_snd_2009_);
if (v___x_2029_ == 0)
{
v___y_2011_ = v_nextIdx_2022_;
v___y_2012_ = v___x_2028_;
v_fields_2013_ = v_fst_2026_;
v_nextOffset_2014_ = v___x_1966_;
goto v___jp_2010_;
}
else
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v_fst_2032_; lean_object* v_snd_2033_; 
v___x_2030_ = lean_unsigned_to_nat(8u);
lean_inc_ref(v___f_1949_);
v___x_2031_ = lean_apply_3(v___f_1949_, v_fst_2026_, v___x_2030_, v___x_1966_);
v_fst_2032_ = lean_ctor_get(v___x_2031_, 0);
lean_inc(v_fst_2032_);
v_snd_2033_ = lean_ctor_get(v___x_2031_, 1);
lean_inc(v_snd_2033_);
lean_dec_ref(v___x_2031_);
v___y_2011_ = v_nextIdx_2022_;
v___y_2012_ = v___x_2028_;
v_fields_2013_ = v_fst_2032_;
v_nextOffset_2014_ = v_snd_2033_;
goto v___jp_2010_;
}
}
}
else
{
uint8_t v_tag_2040_; 
lean_dec_ref(v___f_1949_);
lean_dec(v_cidx_1945_);
lean_dec(v_ctorName_1944_);
v_tag_2040_ = 1;
struct lean_results_1 _res = {v___y_1978_, v_tag_2040_};
return _res;
}
v___jp_1957_:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; uint8_t v_tag_1964_; 
v___x_1962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1962_, 0, v_ctorName_1944_);
lean_ctor_set(v___x_1962_, 1, v_cidx_1945_);
lean_ctor_set(v___x_1962_, 2, v___y_1958_);
lean_ctor_set(v___x_1962_, 3, v___y_1959_);
lean_ctor_set(v___x_1962_, 4, v_nextOffset_1961_);
v___x_1963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1962_);
lean_ctor_set(v___x_1963_, 1, v_fields_1960_);
v_tag_1964_ = 0;
struct lean_results_1 _res = {v___x_1963_, v_tag_1964_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___boxed(lean_object* v_ctorName_2041_, lean_object* v_cidx_2042_, lean_object* v_numFields_2043_, lean_object* v_numParams_2044_, lean_object* v___x_2045_, lean_object* v___f_2046_, lean_object* v_params_2047_, lean_object* v_x_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
uint8_t v___x_10091__boxed_2054_; lean_object* v_res_2055_; 
v___x_10091__boxed_2054_ = lean_unbox(v___x_2045_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1(v_ctorName_2041_, v_cidx_2042_, v_numFields_2043_, v_numParams_2044_, v___x_10091__boxed_2054_, v___f_2046_, v_params_2047_, v_x_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec(v___y_2050_);
lean_dec_ref(v___y_2049_);
lean_dec_ref(v_x_2048_);
lean_dec(v_numFields_2043_);
return v_res_2055_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0(void){
_start:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2056_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_2057_ = lean_unsigned_to_nat(66u);
v___x_2058_ = lean_unsigned_to_nat(256u);
v___x_2059_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg___lam__1___closed__0));
v___x_2060_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_2061_ = l_mkPanicMessageWithDecl(v___x_2060_, v___x_2059_, v___x_2058_, v___x_2057_, v___x_2056_);
return v___x_2061_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(lean_object* v_ctorName_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___f_2073_; uint32_t v_idx_2074_; lean_object* v_env_2075_; uint8_t v___x_2076_; lean_object* v___x_2077_; 
v___f_2073_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__1));
v_idx_2074_ = 0;
v_env_2075_ = lean_st_ref_get_field(v_a_2065_, v_idx_2074_);
v___x_2076_ = 0;
v___x_2077_ = l_Lean_Environment_find_x3f(v_env_2075_, v_ctorName_2063_, v___x_2076_);
lean_dec_ref(v_env_2075_);
if (lean_obj_tag(v___x_2077_) == 1)
{
lean_object* v_val_2078_; 
v_val_2078_ = lean_ctor_get(v___x_2077_, 0);
lean_inc(v_val_2078_);
lean_dec_ref_known(v___x_2077_, 1);
if (lean_obj_tag(v_val_2078_) == 6)
{
lean_object* v_val_2079_; lean_object* v_toConstantVal_2080_; lean_object* v_cidx_2081_; lean_object* v_numParams_2082_; lean_object* v_numFields_2083_; lean_object* v_type_2084_; lean_object* v___x_2085_; lean_object* v___f_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___y_2090_; uint8_t v___y_2091_; 
v_val_2079_ = lean_ctor_get(v_val_2078_, 0);
lean_inc_ref(v_val_2079_);
lean_dec_ref_known(v_val_2078_, 1);
v_toConstantVal_2080_ = lean_ctor_get(v_val_2079_, 0);
lean_inc_ref(v_toConstantVal_2080_);
v_cidx_2081_ = lean_ctor_get(v_val_2079_, 2);
lean_inc(v_cidx_2081_);
v_numParams_2082_ = lean_ctor_get(v_val_2079_, 3);
lean_inc(v_numParams_2082_);
v_numFields_2083_ = lean_ctor_get(v_val_2079_, 4);
lean_inc(v_numFields_2083_);
lean_dec_ref(v_val_2079_);
v_type_2084_ = lean_ctor_get(v_toConstantVal_2080_, 2);
lean_inc_ref(v_type_2084_);
lean_dec_ref(v_toConstantVal_2080_);
v___x_2085_ = lean_box(v___x_2076_);
v___f_2086_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___lam__1___boxed), 13, 6);
lean_closure_set(v___f_2086_, 0, v_ctorName_2063_);
lean_closure_set(v___f_2086_, 1, v_cidx_2081_);
lean_closure_set(v___f_2086_, 2, v_numFields_2083_);
lean_closure_set(v___f_2086_, 3, v_numParams_2082_);
lean_closure_set(v___f_2086_, 4, v___x_2085_);
lean_closure_set(v___f_2086_, 5, v___f_2073_);
v___x_2087_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__8);
v___x_2088_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16);
v___x_2089_ = lean_st_mk_ref(v___x_2088_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Compiler_LCNF_ctorHasRelevantField_spec__3___redArg(v_type_2084_, v___f_2086_, v___x_2076_, v___x_2076_, v___x_2087_, v___x_2089_, v_a_2064_, v_a_2065_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
if (v___y_2091_ == 0)
{
lean_object* v___x_2092_; uint8_t v_tag_2093_; 
v___x_2092_ = lean_st_ref_get(v___x_2089_);
lean_dec(v___x_2089_);
lean_dec(v___x_2092_);
v_tag_2093_ = 0;
struct lean_results_1 _res = {v___y_2090_, v_tag_2093_};
return _res;
}
else
{
lean_dec(v___x_2089_);
struct lean_results_1 _res = {v___y_2090_, v___y_2091_};
return _res;
}
}
else
{
lean_dec(v_val_2078_);
lean_dec(v_ctorName_2063_);
v___y_2068_ = v_a_2064_;
v___y_2069_ = v_a_2065_;
goto v___jp_2067_;
}
}
else
{
lean_dec(v___x_2077_);
lean_dec(v_ctorName_2063_);
v___y_2068_ = v_a_2064_;
v___y_2069_ = v_a_2065_;
goto v___jp_2067_;
}
v___jp_2067_:
{
lean_object* v___x_2070_; 
v___x_2070_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0, &l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___closed__0);
return l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__1(v___x_2070_, v___y_2068_, v___y_2069_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache___boxed(lean_object* v_ctorName_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_){
_start:
{
lean_object* v_res_2098_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(v_ctorName_2094_, v_a_2095_, v_a_2096_);
v_res_2098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2098_, 0, _res.v0);
}
lean_dec(v_a_2096_);
lean_dec_ref(v_a_2095_);
return v_res_2098_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3(lean_object* v_inst_2099_, lean_object* v_R_2100_, lean_object* v_a_2101_, lean_object* v_b_2102_, lean_object* v_c_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___redArg(v_a_2101_, v_b_2102_, v___y_2104_, v___y_2105_, v___y_2106_, v___y_2107_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3___boxed(lean_object* v_inst_2111_, lean_object* v_R_2112_, lean_object* v_a_2113_, lean_object* v_b_2114_, lean_object* v_c_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_){
_start:
{
lean_object* v_res_2121_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache_spec__3(v_inst_2111_, v_R_2112_, v_a_2113_, v_b_2114_, v_c_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_);
v_res_2121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2121_, 0, _res.v0);
}
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
return v_res_2121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_setCtorLayout(lean_object* v_ctorName_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_){
_start:
{
uint32_t v_idx_2126_; lean_object* v_env_2127_; lean_object* v___x_2128_; lean_object* v_toEnvExtension_2129_; lean_object* v_asyncMode_2130_; uint8_t v___x_2131_; lean_object* v___x_2132_; 
v_idx_2126_ = 0;
v_env_2127_ = lean_st_ref_get_field(v_a_2124_, v_idx_2126_);
v___x_2128_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt;
v_toEnvExtension_2129_ = lean_ctor_get(v___x_2128_, 0);
v_asyncMode_2130_ = lean_ctor_get(v_toEnvExtension_2129_, 2);
v___x_2131_ = 0;
lean_inc(v_ctorName_2122_);
v___x_2132_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_2128_, v_env_2127_, v_ctorName_2122_, v_asyncMode_2130_, v___x_2131_);
lean_dec_ref(v_env_2127_);
if (!lean_is_scalar(v___x_2132_))
{
lean_object* v___x_2162_; uint8_t v_tag_2163_; 
lean_dec_ref_known(v___x_2132_, 1);
lean_dec(v_ctorName_2122_);
v___x_2162_ = lean_box(0);
v_tag_2163_ = 0;
struct lean_results_1 _res = {v___x_2162_, v_tag_2163_};
return _res;
}
else
{
uint8_t v___x_2133_; lean_object* v___y_2134_; uint8_t v___y_2135_; 
v___x_2133_ = 0;
lean_inc(v_ctorName_2122_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_fillCache(v_ctorName_2122_, v_a_2123_, v_a_2124_);
v___y_2134_ = _res.v0;
v___y_2135_ = _res.v1;
}
if (v___y_2135_ == 0)
{
lean_object* v___y_2136_; uint8_t v___y_2137_; 
lean_inc(v___y_2134_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_setCtorLayout_checkCtorLayout(v___y_2134_, v_a_2123_, v_a_2124_);
v___y_2136_ = _res.v0;
v___y_2137_ = _res.v1;
}
if (v___y_2137_ == 0)
{
lean_object* v___x_2138_; lean_object* v_env_2139_; lean_object* v_nextMacroScope_2140_; lean_object* v_ngen_2141_; lean_object* v_auxDeclNGen_2142_; lean_object* v_traceState_2143_; lean_object* v_recordedDeps_2144_; lean_object* v_messages_2145_; lean_object* v_infoState_2146_; lean_object* v_snapshotTasks_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2159_; 
lean_dec(v___y_2136_);
v___x_2138_ = lean_st_ref_take(v_a_2124_);
v_env_2139_ = lean_ctor_get(v___x_2138_, 0);
v_nextMacroScope_2140_ = lean_ctor_get(v___x_2138_, 1);
v_ngen_2141_ = lean_ctor_get(v___x_2138_, 2);
v_auxDeclNGen_2142_ = lean_ctor_get(v___x_2138_, 3);
v_traceState_2143_ = lean_ctor_get(v___x_2138_, 4);
v_recordedDeps_2144_ = lean_ctor_get(v___x_2138_, 6);
v_messages_2145_ = lean_ctor_get(v___x_2138_, 7);
v_infoState_2146_ = lean_ctor_get(v___x_2138_, 8);
v_snapshotTasks_2147_ = lean_ctor_get(v___x_2138_, 9);
v_isSharedCheck_2159_ = !lean_is_exclusive(v___x_2138_);
if (v_isSharedCheck_2159_ == 0)
{
lean_object* v_unused_2160_; 
v_unused_2160_ = lean_ctor_get(v___x_2138_, 5);
lean_dec(v_unused_2160_);
v___x_2149_ = v___x_2138_;
v_isShared_2150_ = v_isSharedCheck_2159_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_snapshotTasks_2147_);
lean_inc(v_infoState_2146_);
lean_inc(v_messages_2145_);
lean_inc(v_recordedDeps_2144_);
lean_inc(v_traceState_2143_);
lean_inc(v_auxDeclNGen_2142_);
lean_inc(v_ngen_2141_);
lean_inc(v_nextMacroScope_2140_);
lean_inc(v_env_2139_);
lean_dec(v___x_2138_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2159_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2155_; 
v___x_2151_ = lean_box(0);
v___x_2152_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2128_, v_env_2139_, v_ctorName_2122_, v___y_2134_, v___x_2133_);
v___x_2153_ = lean_obj_once(&l_Lean_Compiler_LCNF_setImpureType___closed__1, &l_Lean_Compiler_LCNF_setImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_setImpureType___closed__1);
if (v_isShared_2150_ == 0)
{
lean_ctor_set(v___x_2149_, 5, v___x_2153_);
lean_ctor_set(v___x_2149_, 0, v___x_2152_);
v___x_2155_ = v___x_2149_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_nextMacroScope_2140_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v_ngen_2141_);
lean_ctor_set(v_reuseFailAlloc_2158_, 3, v_auxDeclNGen_2142_);
lean_ctor_set(v_reuseFailAlloc_2158_, 4, v_traceState_2143_);
lean_ctor_set(v_reuseFailAlloc_2158_, 5, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2158_, 6, v_recordedDeps_2144_);
lean_ctor_set(v_reuseFailAlloc_2158_, 7, v_messages_2145_);
lean_ctor_set(v_reuseFailAlloc_2158_, 8, v_infoState_2146_);
lean_ctor_set(v_reuseFailAlloc_2158_, 9, v_snapshotTasks_2147_);
v___x_2155_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2156_; uint8_t v_tag_2157_; 
v___x_2156_ = lean_st_ref_put(v_a_2124_, v___x_2155_);
v_tag_2157_ = 0;
struct lean_results_1 _res = {v___x_2151_, v_tag_2157_};
return _res;
}
}
}
else
{
lean_dec(v___y_2134_);
lean_dec(v_ctorName_2122_);
struct lean_results_1 _res = {v___y_2136_, v___y_2137_};
return _res;
}
}
else
{
uint8_t v_tag_2161_; 
lean_dec(v_ctorName_2122_);
v_tag_2161_ = 1;
struct lean_results_1 _res = {v___y_2134_, v_tag_2161_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_setCtorLayout___boxed(lean_object* v_ctorName_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_){
_start:
{
lean_object* v_res_2168_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setCtorLayout(v_ctorName_2164_, v_a_2165_, v_a_2166_);
v_res_2168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2168_, 0, _res.v0);
}
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
return v_res_2168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getCtorLayout(lean_object* v_ctorName_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
uint32_t v_idx_2173_; lean_object* v_env_2174_; lean_object* v___x_2175_; lean_object* v_toEnvExtension_2176_; lean_object* v_asyncMode_2177_; uint8_t v___x_2178_; lean_object* v___x_2179_; 
v_idx_2173_ = 0;
v_env_2174_ = lean_st_ref_get_field(v_a_2171_, v_idx_2173_);
v___x_2175_ = l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt;
v_toEnvExtension_2176_ = lean_ctor_get(v___x_2175_, 0);
v_asyncMode_2177_ = lean_ctor_get(v_toEnvExtension_2176_, 2);
v___x_2178_ = 0;
lean_inc(v_ctorName_2169_);
v___x_2179_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_2175_, v_env_2174_, v_ctorName_2169_, v_asyncMode_2177_, v___x_2178_);
lean_dec_ref(v_env_2174_);
if (lean_obj_tag(v___x_2179_) == 1)
{
lean_object* v_val_2180_; uint8_t v_tag_2181_; 
lean_dec(v_ctorName_2169_);
v_val_2180_ = lean_ctor_get(v___x_2179_, 0);
lean_inc(v_val_2180_);
lean_dec_ref_known(v___x_2179_, 1);
v_tag_2181_ = 0;
struct lean_results_1 _res = {v_val_2180_, v_tag_2181_};
return _res;
}
else
{
lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
lean_dec(v___x_2179_);
v___x_2182_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__1, &l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1);
v___x_2183_ = l_Lean_MessageData_ofName(v_ctorName_2169_);
v___x_2184_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2182_);
lean_ctor_set(v___x_2184_, 1, v___x_2183_);
v___x_2185_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__3, &l_Lean_Compiler_LCNF_nameToImpureType___closed__3_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__3);
v___x_2186_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2184_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v___x_2186_, v_a_2170_, v_a_2171_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getCtorLayout___boxed(lean_object* v_ctorName_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_){
_start:
{
lean_object* v_res_2193_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getCtorLayout(v_ctorName_2189_, v_a_2190_, v_a_2191_);
v_res_2193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2193_, 0, _res.v0);
}
lean_dec(v_a_2191_);
lean_dec_ref(v_a_2190_);
return v_res_2193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(lean_object* v_as_2194_, size_t v_sz_2195_, size_t v_i_2196_, lean_object* v_b_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
uint8_t v___x_2201_; 
v___x_2201_ = lean_usize_dec_lt(v_i_2196_, v_sz_2195_);
if (v___x_2201_ == 0)
{
uint8_t v_tag_2202_; 
v_tag_2202_ = 0;
struct lean_results_1 _res = {v_b_2197_, v_tag_2202_};
return _res;
}
else
{
lean_object* v___x_2203_; lean_object* v_a_2204_; lean_object* v___y_2205_; uint8_t v___y_2206_; 
v___x_2203_ = lean_box(0);
v_a_2204_ = lean_array_uget_borrowed(v_as_2194_, v_i_2196_);
lean_inc(v_a_2204_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setHasTrivialStructure_x3f(v_a_2204_, v___y_2198_, v___y_2199_);
v___y_2205_ = _res.v0;
v___y_2206_ = _res.v1;
}
if (v___y_2206_ == 0)
{
lean_object* v___y_2207_; uint8_t v___y_2208_; 
lean_dec(v___y_2205_);
lean_inc(v_a_2204_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setHasTrivialImpureStructure_x3f(v_a_2204_, v___y_2198_, v___y_2199_);
v___y_2207_ = _res.v0;
v___y_2208_ = _res.v1;
}
if (v___y_2208_ == 0)
{
size_t v___x_2209_; size_t v___x_2210_; 
lean_dec(v___y_2207_);
v___x_2209_ = ((size_t)1ULL);
v___x_2210_ = lean_usize_add(v_i_2196_, v___x_2209_);
v_i_2196_ = v___x_2210_;
v_b_2197_ = v___x_2203_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2207_, v___y_2208_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2205_, v___y_2206_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2___boxed(lean_object* v_as_2213_, lean_object* v_sz_2214_, lean_object* v_i_2215_, lean_object* v_b_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
size_t v_sz_boxed_2220_; size_t v_i_boxed_2221_; lean_object* v_res_2222_; 
v_sz_boxed_2220_ = lean_unbox_usize(v_sz_2214_);
lean_dec(v_sz_2214_);
v_i_boxed_2221_ = lean_unbox_usize(v_i_2215_);
lean_dec(v_i_2215_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(v_as_2213_, v_sz_boxed_2220_, v_i_boxed_2221_, v_b_2216_, v___y_2217_, v___y_2218_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec_ref(v_as_2213_);
return v_res_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(uint8_t v_a_2223_, lean_object* v_as_x27_2224_, lean_object* v_b_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
if (!lean_is_scalar(v_as_x27_2224_))
{
lean_object* v_head_2230_; lean_object* v_tail_2231_; lean_object* v___x_2232_; lean_object* v___y_2233_; uint8_t v___y_2234_; 
v_head_2230_ = lean_ctor_get(v_as_x27_2224_, 0);
v_tail_2231_ = lean_ctor_get(v_as_x27_2224_, 1);
v___x_2232_ = lean_box(0);
lean_inc(v_head_2230_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setOtherDeclMonoType(v_head_2230_, v___y_2226_, v___y_2227_);
v___y_2233_ = _res.v0;
v___y_2234_ = _res.v1;
}
if (v___y_2234_ == 0)
{
lean_dec(v___y_2233_);
if (v_a_2223_ == 0)
{
lean_object* v___y_2235_; uint8_t v___y_2236_; 
lean_inc(v_head_2230_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setCtorLayout(v_head_2230_, v___y_2226_, v___y_2227_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
if (v___y_2236_ == 0)
{
lean_dec(v___y_2235_);
v_as_x27_2224_ = v_tail_2231_;
v_b_2225_ = v___x_2232_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2235_, v___y_2236_};
return _res;
}
}
else
{
v_as_x27_2224_ = v_tail_2231_;
v_b_2225_ = v___x_2232_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
}
else
{
uint8_t v_tag_2229_; 
v_tag_2229_ = 0;
struct lean_results_1 _res = {v_b_2225_, v_tag_2229_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg___boxed(lean_object* v_a_2241_, lean_object* v_as_x27_2242_, lean_object* v_b_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
uint8_t v_a_6234__boxed_2247_; lean_object* v_res_2248_; 
v_a_6234__boxed_2247_ = lean_unbox(v_a_2241_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(v_a_6234__boxed_2247_, v_as_x27_2242_, v_b_2243_, v___y_2244_, v___y_2245_);
v_res_2248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2248_, 0, _res.v0);
}
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v_as_x27_2242_);
return v_res_2248_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2250_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__0));
v___x_2251_ = l_Lean_stringToMessageData(v___x_2250_);
return v___x_2251_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2253_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__2));
v___x_2254_ = l_Lean_stringToMessageData(v___x_2253_);
return v___x_2254_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5(void){
_start:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; 
v___x_2256_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__4));
v___x_2257_ = l_Lean_stringToMessageData(v___x_2256_);
return v___x_2257_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2259_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__6));
v___x_2260_ = l_Lean_stringToMessageData(v___x_2259_);
return v___x_2260_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9(void){
_start:
{
lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2262_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__8));
v___x_2263_ = l_Lean_stringToMessageData(v___x_2262_);
return v___x_2263_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11(void){
_start:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; 
v___x_2265_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__10));
v___x_2266_ = l_Lean_stringToMessageData(v___x_2265_);
return v___x_2266_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13(void){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2268_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__12));
v___x_2269_ = l_Lean_stringToMessageData(v___x_2268_);
return v___x_2269_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15(void){
_start:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2271_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__14));
v___x_2272_ = l_Lean_stringToMessageData(v___x_2271_);
return v___x_2272_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17(void){
_start:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2274_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__16));
v___x_2275_ = l_Lean_stringToMessageData(v___x_2274_);
return v___x_2275_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19(void){
_start:
{
lean_object* v___x_2277_; lean_object* v___x_2278_; 
v___x_2277_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__18));
v___x_2278_ = l_Lean_stringToMessageData(v___x_2277_);
return v___x_2278_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21(void){
_start:
{
lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2280_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__20));
v___x_2281_ = l_Lean_stringToMessageData(v___x_2280_);
return v___x_2281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(lean_object* v_msg_2282_, lean_object* v_declHint_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v___x_2286_; uint32_t v_idx_2287_; lean_object* v_env_2288_; uint8_t v___x_2289_; 
v___x_2286_ = lean_box(0);
v_idx_2287_ = 0;
v_env_2288_ = lean_st_ref_get_field(v___y_2284_, v_idx_2287_);
v___x_2289_ = l_Lean_Name_isAnonymous(v_declHint_2283_);
if (v___x_2289_ == 0)
{
uint8_t v_isExporting_2290_; 
v_isExporting_2290_ = lean_ctor_get_uint8(v_env_2288_, sizeof(void*)*13);
if (v_isExporting_2290_ == 0)
{
uint8_t v_tag_2291_; 
lean_dec_ref(v_env_2288_);
lean_dec(v_declHint_2283_);
v_tag_2291_ = 0;
struct lean_results_1 _res = {v_msg_2282_, v_tag_2291_};
return _res;
}
else
{
lean_object* v___x_2292_; uint8_t v___x_2293_; 
lean_inc_ref(v_env_2288_);
v___x_2292_ = l_Lean_Environment_setExporting(v_env_2288_, v___x_2289_);
v___x_2293_ = l_Lean_Environment_contains(v___x_2292_, v_declHint_2283_, v_isExporting_2290_);
if (v___x_2293_ == 0)
{
uint8_t v_tag_2294_; 
lean_dec_ref(v___x_2292_);
lean_dec_ref(v_env_2288_);
lean_dec(v_declHint_2283_);
v_tag_2294_ = 0;
struct lean_results_1 _res = {v_msg_2282_, v_tag_2294_};
return _res;
}
else
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v_c_2300_; lean_object* v___x_2301_; 
v___x_2295_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__1);
v___x_2296_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0_spec__0___closed__2);
v___x_2297_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2292_);
v___x_2298_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2292_);
lean_ctor_set(v___x_2298_, 1, v___x_2295_);
lean_ctor_set(v___x_2298_, 2, v___x_2296_);
lean_ctor_set(v___x_2298_, 3, v___x_2297_);
lean_inc(v_declHint_2283_);
v___x_2299_ = l_Lean_MessageData_ofConstName(v_declHint_2283_, v___x_2289_);
v_c_2300_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2300_, 0, v___x_2298_);
lean_ctor_set(v_c_2300_, 1, v___x_2299_);
v___x_2301_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2292_, v_declHint_2283_);
lean_dec_ref(v___x_2292_);
if (!lean_is_scalar(v___x_2301_))
{
lean_object* v_val_2309_; lean_object* v___x_2310_; lean_object* v_modules_2311_; lean_object* v_moduleNames_2312_; lean_object* v_mod_2313_; uint8_t v___x_2326_; 
v_val_2309_ = lean_ctor_get(v___x_2301_, 0);
lean_inc(v_val_2309_);
lean_dec_ref_known(v___x_2301_, 1);
v___x_2310_ = l_Lean_Environment_header(v_env_2288_);
lean_dec_ref(v_env_2288_);
v_modules_2311_ = lean_ctor_get(v___x_2310_, 3);
lean_inc_ref(v_modules_2311_);
v_moduleNames_2312_ = lean_ctor_get(v___x_2310_, 4);
lean_inc_ref(v_moduleNames_2312_);
lean_dec_ref(v___x_2310_);
v_mod_2313_ = lean_array_get(v___x_2286_, v_moduleNames_2312_, v_val_2309_);
lean_dec_ref(v_moduleNames_2312_);
v___x_2326_ = l_Lean_isPrivateName(v_declHint_2283_);
lean_dec(v_declHint_2283_);
if (v___x_2326_ == 0)
{
lean_object* v___x_2327_; uint8_t v___x_2328_; 
v___x_2327_ = lean_array_get_size(v_modules_2311_);
v___x_2328_ = lean_nat_dec_lt(v_val_2309_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_dec_ref(v_modules_2311_);
lean_dec(v_val_2309_);
goto v___jp_2314_;
}
else
{
lean_object* v___x_2329_; lean_object* v_toImport_2330_; uint8_t v_isExported_2331_; 
v___x_2329_ = lean_array_fget(v_modules_2311_, v_val_2309_);
lean_dec(v_val_2309_);
lean_dec_ref(v_modules_2311_);
v_toImport_2330_ = lean_ctor_get(v___x_2329_, 0);
lean_inc_ref(v_toImport_2330_);
lean_dec(v___x_2329_);
v_isExported_2331_ = lean_ctor_get_uint8(v_toImport_2330_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2330_);
if (v_isExported_2331_ == 0)
{
goto v___jp_2314_;
}
else
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; uint8_t v_tag_2345_; 
v___x_2332_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__11);
v___x_2333_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2333_, 0, v___x_2332_);
lean_ctor_set(v___x_2333_, 1, v_c_2300_);
v___x_2334_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__13);
v___x_2335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2333_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
v___x_2336_ = l_Lean_MessageData_ofName(v_mod_2313_);
lean_inc_ref(v___x_2336_);
v___x_2337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2335_);
lean_ctor_set(v___x_2337_, 1, v___x_2336_);
v___x_2338_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__15);
v___x_2339_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2337_);
lean_ctor_set(v___x_2339_, 1, v___x_2338_);
v___x_2340_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
lean_ctor_set(v___x_2340_, 1, v___x_2336_);
v___x_2341_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__17);
v___x_2342_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2340_);
lean_ctor_set(v___x_2342_, 1, v___x_2341_);
v___x_2343_ = l_Lean_MessageData_note(v___x_2342_);
v___x_2344_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2344_, 0, v_msg_2282_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
v_tag_2345_ = 0;
struct lean_results_1 _res = {v___x_2344_, v_tag_2345_};
return _res;
}
}
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; uint8_t v_tag_2356_; 
lean_dec_ref(v_modules_2311_);
lean_dec(v_val_2309_);
v___x_2346_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_2347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
lean_ctor_set(v___x_2347_, 1, v_c_2300_);
v___x_2348_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__19);
v___x_2349_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2349_, 0, v___x_2347_);
lean_ctor_set(v___x_2349_, 1, v___x_2348_);
v___x_2350_ = l_Lean_MessageData_ofName(v_mod_2313_);
v___x_2351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2349_);
lean_ctor_set(v___x_2351_, 1, v___x_2350_);
v___x_2352_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__21);
v___x_2353_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2351_);
lean_ctor_set(v___x_2353_, 1, v___x_2352_);
v___x_2354_ = l_Lean_MessageData_note(v___x_2353_);
v___x_2355_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2355_, 0, v_msg_2282_);
lean_ctor_set(v___x_2355_, 1, v___x_2354_);
v_tag_2356_ = 0;
struct lean_results_1 _res = {v___x_2355_, v_tag_2356_};
return _res;
}
v___jp_2314_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; uint8_t v_tag_2325_; 
v___x_2315_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__5);
v___x_2316_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2315_);
lean_ctor_set(v___x_2316_, 1, v_c_2300_);
v___x_2317_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__7);
v___x_2318_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2316_);
lean_ctor_set(v___x_2318_, 1, v___x_2317_);
v___x_2319_ = l_Lean_MessageData_ofName(v_mod_2313_);
v___x_2320_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2320_, 0, v___x_2318_);
lean_ctor_set(v___x_2320_, 1, v___x_2319_);
v___x_2321_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__9);
v___x_2322_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2320_);
lean_ctor_set(v___x_2322_, 1, v___x_2321_);
v___x_2323_ = l_Lean_MessageData_note(v___x_2322_);
v___x_2324_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2324_, 0, v_msg_2282_);
lean_ctor_set(v___x_2324_, 1, v___x_2323_);
v_tag_2325_ = 0;
struct lean_results_1 _res = {v___x_2324_, v_tag_2325_};
return _res;
}
}
else
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; uint8_t v_tag_2308_; 
lean_dec_ref(v_env_2288_);
lean_dec(v_declHint_2283_);
v___x_2302_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_2303_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2303_, 0, v___x_2302_);
lean_ctor_set(v___x_2303_, 1, v_c_2300_);
v___x_2304_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_2305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2305_, 0, v___x_2303_);
lean_ctor_set(v___x_2305_, 1, v___x_2304_);
v___x_2306_ = l_Lean_MessageData_note(v___x_2305_);
v___x_2307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2307_, 0, v_msg_2282_);
lean_ctor_set(v___x_2307_, 1, v___x_2306_);
v_tag_2308_ = 0;
struct lean_results_1 _res = {v___x_2307_, v_tag_2308_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2357_; 
lean_dec_ref(v_env_2288_);
lean_dec(v_declHint_2283_);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v_msg_2282_, v_tag_2357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_msg_2358_, lean_object* v_declHint_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
lean_object* v_res_2362_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(v_msg_2358_, v_declHint_2359_, v___y_2360_);
v_res_2362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2362_, 0, _res.v0);
}
lean_dec(v___y_2360_);
return v_res_2362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(lean_object* v_msg_2363_, lean_object* v_declHint_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_){
_start:
{
lean_object* v___y_2368_; uint8_t v___y_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; uint8_t v_tag_2372_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(v_msg_2363_, v_declHint_2364_, v___y_2366_);
v___y_2368_ = _res.v0;
v___y_2369_ = _res.v1;
}
v___x_2370_ = l_Lean_unknownIdentifierMessageTag;
v___x_2371_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2370_);
lean_ctor_set(v___x_2371_, 1, v___y_2368_);
v_tag_2372_ = 0;
struct lean_results_1 _res = {v___x_2371_, v_tag_2372_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8___boxed(lean_object* v_msg_2373_, lean_object* v_declHint_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v_res_2378_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(v_msg_2373_, v_declHint_2374_, v___y_2375_, v___y_2376_);
v_res_2378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2378_, 0, _res.v0);
}
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
return v_res_2378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(lean_object* v_ref_2379_, lean_object* v_msg_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_){
_start:
{
lean_object* v_toCold_2384_; lean_object* v_currRecDepth_2385_; lean_object* v_ref_2386_; uint16_t v_optionFlags_2387_; uint8_t v_suppressElabErrors_2388_; uint8_t v_checkDeprecated_2389_; uint8_t v_isRecordingDeps_2390_; lean_object* v_ref_2391_; lean_object* v___x_2392_; lean_object* v___y_2393_; uint8_t v___y_2394_; 
v_toCold_2384_ = lean_ctor_get(v___y_2381_, 0);
v_currRecDepth_2385_ = lean_ctor_get(v___y_2381_, 1);
v_ref_2386_ = lean_ctor_get(v___y_2381_, 2);
v_optionFlags_2387_ = lean_ctor_get_uint16(v___y_2381_, sizeof(void*)*3);
v_suppressElabErrors_2388_ = lean_ctor_get_uint8(v___y_2381_, sizeof(void*)*3 + 2);
v_checkDeprecated_2389_ = lean_ctor_get_uint8(v___y_2381_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2390_ = lean_ctor_get_uint8(v___y_2381_, sizeof(void*)*3 + 4);
v_ref_2391_ = l_Lean_replaceRef(v_ref_2379_, v_ref_2386_);
lean_inc(v_currRecDepth_2385_);
lean_inc_ref(v_toCold_2384_);
v___x_2392_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2392_, 0, v_toCold_2384_);
lean_ctor_set(v___x_2392_, 1, v_currRecDepth_2385_);
lean_ctor_set(v___x_2392_, 2, v_ref_2391_);
lean_ctor_set_uint16(v___x_2392_, sizeof(void*)*3, v_optionFlags_2387_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*3 + 2, v_suppressElabErrors_2388_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*3 + 3, v_checkDeprecated_2389_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*3 + 4, v_isRecordingDeps_2390_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_nameToImpureType_spec__0___redArg(v_msg_2380_, v___x_2392_, v___y_2382_);
v___y_2393_ = _res.v0;
v___y_2394_ = _res.v1;
}
lean_dec_ref_known(v___x_2392_, 3);
struct lean_results_1 _res = {v___y_2393_, v___y_2394_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg___boxed(lean_object* v_ref_2395_, lean_object* v_msg_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_){
_start:
{
lean_object* v_res_2400_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(v_ref_2395_, v_msg_2396_, v___y_2397_, v___y_2398_);
v_res_2400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2400_, 0, _res.v0);
}
lean_dec(v___y_2398_);
lean_dec_ref(v___y_2397_);
lean_dec(v_ref_2395_);
return v_res_2400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(lean_object* v_ref_2401_, lean_object* v_msg_2402_, lean_object* v_declHint_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_){
_start:
{
lean_object* v___y_2407_; uint8_t v___y_2408_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8(v_msg_2402_, v_declHint_2403_, v___y_2404_, v___y_2405_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(v_ref_2401_, v___y_2407_, v___y_2404_, v___y_2405_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object* v_ref_2411_, lean_object* v_msg_2412_, lean_object* v_declHint_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_){
_start:
{
lean_object* v_res_2417_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(v_ref_2411_, v_msg_2412_, v_declHint_2413_, v___y_2414_, v___y_2415_);
v_res_2417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2417_, 0, _res.v0);
}
lean_dec(v___y_2415_);
lean_dec_ref(v___y_2414_);
lean_dec(v_ref_2411_);
return v_res_2417_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2419_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_2420_ = l_Lean_stringToMessageData(v___x_2419_);
return v___x_2420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_2421_, lean_object* v_constName_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
lean_object* v___x_2426_; uint8_t v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___x_2426_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_2427_ = 0;
lean_inc(v_constName_2422_);
v___x_2428_ = l_Lean_MessageData_ofConstName(v_constName_2422_, v___x_2427_);
v___x_2429_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2426_);
lean_ctor_set(v___x_2429_, 1, v___x_2428_);
v___x_2430_ = lean_obj_once(&l_Lean_Compiler_LCNF_nameToImpureType___closed__1, &l_Lean_Compiler_LCNF_nameToImpureType___closed__1_once, _init_l_Lean_Compiler_LCNF_nameToImpureType___closed__1);
v___x_2431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2431_, 0, v___x_2429_);
lean_ctor_set(v___x_2431_, 1, v___x_2430_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(v_ref_2421_, v___x_2431_, v_constName_2422_, v___y_2423_, v___y_2424_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_2434_, lean_object* v_constName_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v_res_2439_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(v_ref_2434_, v_constName_2435_, v___y_2436_, v___y_2437_);
v_res_2439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2439_, 0, _res.v0);
}
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v_ref_2434_);
return v_res_2439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(lean_object* v_constName_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_){
_start:
{
lean_object* v_ref_2444_; 
v_ref_2444_ = lean_ctor_get(v___y_2441_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(v_ref_2444_, v_constName_2440_, v___y_2441_, v___y_2442_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg___boxed(lean_object* v_constName_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_){
_start:
{
lean_object* v_res_2451_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(v_constName_2447_, v___y_2448_, v___y_2449_);
v_res_2451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2451_, 0, _res.v0);
}
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
return v_res_2451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(lean_object* v_constName_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_){
_start:
{
uint32_t v_idx_2456_; lean_object* v_env_2457_; uint8_t v___x_2458_; lean_object* v___x_2459_; 
v_idx_2456_ = 0;
v_env_2457_ = lean_st_ref_get_field(v___y_2454_, v_idx_2456_);
v___x_2458_ = 0;
v___x_2459_ = l_Lean_Environment_find_x3f(v_env_2457_, v_constName_2452_, v___x_2458_);
lean_dec_ref(v_env_2457_);
if (!lean_is_scalar(v___x_2459_))
{
lean_object* v_val_2462_; uint8_t v_tag_2463_; 
lean_dec(v_constName_2452_);
v_val_2462_ = lean_ctor_get(v___x_2459_, 0);
lean_inc(v_val_2462_);
lean_dec_ref_known(v___x_2459_, 1);
v_tag_2463_ = 0;
struct lean_results_1 _res = {v_val_2462_, v_tag_2463_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(v_constName_2452_, v___y_2453_, v___y_2454_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0___boxed(lean_object* v_constName_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_){
_start:
{
lean_object* v_res_2468_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(v_constName_2464_, v___y_2465_, v___y_2466_);
v_res_2468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2468_, 0, _res.v0);
}
lean_dec(v___y_2466_);
lean_dec_ref(v___y_2465_);
return v_res_2468_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1(void){
_start:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2470_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__2));
v___x_2471_ = lean_unsigned_to_nat(49u);
v___x_2472_ = lean_unsigned_to_nat(364u);
v___x_2473_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__0));
v___x_2474_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__1___redArg___closed__0));
v___x_2475_ = l_mkPanicMessageWithDecl(v___x_2474_, v___x_2473_, v___x_2472_, v___x_2471_, v___x_2470_);
return v___x_2475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(lean_object* v_as_2476_, size_t v_sz_2477_, size_t v_i_2478_, lean_object* v_b_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v_a_2484_; uint8_t v___x_2489_; 
v___x_2489_ = lean_usize_dec_lt(v_i_2478_, v_sz_2477_);
if (v___x_2489_ == 0)
{
uint8_t v_tag_2490_; 
v_tag_2490_ = 0;
struct lean_results_1 _res = {v_b_2479_, v_tag_2490_};
return _res;
}
else
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v_a_2494_; lean_object* v___y_2495_; uint8_t v___y_2496_; 
v___x_2491_ = lean_box(1);
v___x_2492_ = lean_unsigned_to_nat(0u);
v___x_2493_ = lean_box(0);
v_a_2494_ = lean_array_uget_borrowed(v_as_2476_, v_i_2478_);
lean_inc(v_a_2494_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0(v_a_2494_, v___y_2480_, v___y_2481_);
v___y_2495_ = _res.v0;
v___y_2496_ = _res.v1;
}
if (v___y_2496_ == 0)
{
if (lean_obj_tag(v___y_2495_) == 5)
{
lean_object* v_val_2497_; lean_object* v_toConstantVal_2498_; lean_object* v_ctors_2499_; lean_object* v_type_2500_; uint8_t v___x_2501_; uint8_t v___x_2502_; uint8_t v___x_2503_; uint8_t v___x_2504_; lean_object* v___x_2505_; uint64_t v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___y_2514_; uint8_t v___y_2515_; 
v_val_2497_ = lean_ctor_get(v___y_2495_, 0);
lean_inc_ref(v_val_2497_);
lean_dec_ref_known(v___y_2495_, 1);
v_toConstantVal_2498_ = lean_ctor_get(v_val_2497_, 0);
lean_inc_ref(v_toConstantVal_2498_);
v_ctors_2499_ = lean_ctor_get(v_val_2497_, 4);
lean_inc(v_ctors_2499_);
lean_dec_ref(v_val_2497_);
v_type_2500_ = lean_ctor_get(v_toConstantVal_2498_, 2);
lean_inc_ref(v_type_2500_);
lean_dec_ref(v_toConstantVal_2498_);
v___x_2501_ = 0;
v___x_2502_ = 1;
v___x_2503_ = 0;
v___x_2504_ = 2;
v___x_2505_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2505_, 0, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 1, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 2, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 3, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 4, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 5, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 6, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 7, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 8, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 9, v___x_2502_);
lean_ctor_set_uint8(v___x_2505_, 10, v___x_2503_);
lean_ctor_set_uint8(v___x_2505_, 11, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 12, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 13, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 14, v___x_2504_);
lean_ctor_set_uint8(v___x_2505_, 15, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 16, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 17, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 18, v___x_2489_);
lean_ctor_set_uint8(v___x_2505_, 19, v___x_2501_);
lean_ctor_set_uint8(v___x_2505_, 20, v___x_2489_);
v___x_2506_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2505_);
v___x_2507_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2507_, 0, v___x_2505_);
lean_ctor_set_uint64(v___x_2507_, sizeof(void*)*1, v___x_2506_);
v___x_2508_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__6);
v___x_2509_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__7));
v___x_2510_ = lean_box(0);
v___x_2511_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2511_, 0, v___x_2507_);
lean_ctor_set(v___x_2511_, 1, v___x_2491_);
lean_ctor_set(v___x_2511_, 2, v___x_2508_);
lean_ctor_set(v___x_2511_, 3, v___x_2509_);
lean_ctor_set(v___x_2511_, 4, v___x_2510_);
lean_ctor_set(v___x_2511_, 5, v___x_2492_);
lean_ctor_set(v___x_2511_, 6, v___x_2510_);
lean_ctor_set_uint8(v___x_2511_, sizeof(void*)*7, v___x_2501_);
lean_ctor_set_uint8(v___x_2511_, sizeof(void*)*7 + 1, v___x_2501_);
lean_ctor_set_uint8(v___x_2511_, sizeof(void*)*7 + 2, v___x_2501_);
lean_ctor_set_uint8(v___x_2511_, sizeof(void*)*7 + 3, v___x_2489_);
v___x_2512_ = lean_obj_once(&l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16, &l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16_once, _init_l_Lean_Compiler_LCNF_ctorHasRelevantField___closed__16);
v___x_2513_ = lean_st_mk_ref(v___x_2512_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_2500_, v___x_2511_, v___x_2513_, v___y_2480_, v___y_2481_);
v___y_2514_ = _res.v0;
v___y_2515_ = _res.v1;
}
lean_dec_ref_known(v___x_2511_, 7);
if (v___y_2515_ == 0)
{
lean_object* v___x_2516_; uint8_t v___x_2517_; lean_object* v___y_2518_; uint8_t v___y_2519_; 
v___x_2516_ = lean_st_ref_get(v___x_2513_);
lean_dec(v___x_2513_);
lean_dec(v___x_2516_);
v___x_2517_ = lean_unbox(v___y_2514_);
lean_dec(v___y_2514_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(v___x_2517_, v_ctors_2499_, v___x_2493_, v___y_2480_, v___y_2481_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
lean_dec(v_ctors_2499_);
if (v___y_2519_ == 0)
{
lean_dec(v___y_2518_);
v_a_2484_ = v___x_2493_;
goto v___jp_2483_;
}
else
{
struct lean_results_1 _res = {v___y_2518_, v___y_2519_};
return _res;
}
}
else
{
uint8_t v_tag_2520_; 
lean_dec(v___x_2513_);
lean_dec(v_ctors_2499_);
v_tag_2520_ = 1;
struct lean_results_1 _res = {v___y_2514_, v_tag_2520_};
return _res;
}
}
else
{
lean_object* v___x_2521_; lean_object* v___y_2522_; uint8_t v___y_2523_; 
lean_dec(v___y_2495_);
v___x_2521_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_computeImpureType_spec__0(v___x_2521_, v___y_2480_, v___y_2481_);
v___y_2522_ = _res.v0;
v___y_2523_ = _res.v1;
}
if (v___y_2523_ == 0)
{
lean_dec(v___y_2522_);
v_a_2484_ = v___x_2493_;
goto v___jp_2483_;
}
else
{
struct lean_results_1 _res = {v___y_2522_, v___y_2523_};
return _res;
}
}
}
else
{
uint8_t v_tag_2524_; 
v_tag_2524_ = 1;
struct lean_results_1 _res = {v___y_2495_, v_tag_2524_};
return _res;
}
}
v___jp_2483_:
{
size_t v___x_2485_; size_t v___x_2486_; 
v___x_2485_ = ((size_t)1ULL);
v___x_2486_ = lean_usize_add(v_i_2478_, v___x_2485_);
v_i_2478_ = v___x_2486_;
v_b_2479_ = v_a_2484_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4___boxed(lean_object* v_as_2525_, lean_object* v_sz_2526_, lean_object* v_i_2527_, lean_object* v_b_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_){
_start:
{
size_t v_sz_boxed_2532_; size_t v_i_boxed_2533_; lean_object* v_res_2534_; 
v_sz_boxed_2532_ = lean_unbox_usize(v_sz_2526_);
lean_dec(v_sz_2526_);
v_i_boxed_2533_ = lean_unbox_usize(v_i_2527_);
lean_dec(v_i_2527_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(v_as_2525_, v_sz_boxed_2532_, v_i_boxed_2533_, v_b_2528_, v___y_2529_, v___y_2530_);
v_res_2534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2534_, 0, _res.v0);
}
lean_dec(v___y_2530_);
lean_dec_ref(v___y_2529_);
lean_dec_ref(v_as_2525_);
return v_res_2534_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(lean_object* v_as_2535_, size_t v_sz_2536_, size_t v_i_2537_, lean_object* v_b_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
uint8_t v___x_2542_; 
v___x_2542_ = lean_usize_dec_lt(v_i_2537_, v_sz_2536_);
if (v___x_2542_ == 0)
{
uint8_t v_tag_2543_; 
v_tag_2543_ = 0;
struct lean_results_1 _res = {v_b_2538_, v_tag_2543_};
return _res;
}
else
{
lean_object* v___x_2544_; lean_object* v_a_2545_; lean_object* v___y_2546_; uint8_t v___y_2547_; 
v___x_2544_ = lean_box(0);
v_a_2545_ = lean_array_uget_borrowed(v_as_2535_, v_i_2537_);
lean_inc(v_a_2545_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setOtherDeclMonoType(v_a_2545_, v___y_2539_, v___y_2540_);
v___y_2546_ = _res.v0;
v___y_2547_ = _res.v1;
}
if (v___y_2547_ == 0)
{
lean_object* v___y_2548_; uint8_t v___y_2549_; 
lean_dec(v___y_2546_);
lean_inc(v_a_2545_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_setImpureType(v_a_2545_, v___y_2539_, v___y_2540_);
v___y_2548_ = _res.v0;
v___y_2549_ = _res.v1;
}
if (v___y_2549_ == 0)
{
size_t v___x_2550_; size_t v___x_2551_; 
lean_dec(v___y_2548_);
v___x_2550_ = ((size_t)1ULL);
v___x_2551_ = lean_usize_add(v_i_2537_, v___x_2550_);
v_i_2537_ = v___x_2551_;
v_b_2538_ = v___x_2544_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2548_, v___y_2549_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2546_, v___y_2547_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3___boxed(lean_object* v_as_2554_, lean_object* v_sz_2555_, lean_object* v_i_2556_, lean_object* v_b_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
size_t v_sz_boxed_2561_; size_t v_i_boxed_2562_; lean_object* v_res_2563_; 
v_sz_boxed_2561_ = lean_unbox_usize(v_sz_2555_);
lean_dec(v_sz_2555_);
v_i_boxed_2562_ = lean_unbox_usize(v_i_2556_);
lean_dec(v_i_2556_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(v_as_2554_, v_sz_boxed_2561_, v_i_boxed_2562_, v_b_2557_, v___y_2558_, v___y_2559_);
v_res_2563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2563_, 0, _res.v0);
}
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec_ref(v_as_2554_);
return v_res_2563_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(lean_object* v_as_2564_, size_t v_i_2565_, size_t v_stop_2566_, lean_object* v_b_2567_, lean_object* v___y_2568_){
_start:
{
lean_object* v_a_2571_; uint8_t v___x_2576_; 
v___x_2576_ = lean_usize_dec_eq(v_i_2565_, v_stop_2566_);
if (v___x_2576_ == 0)
{
lean_object* v___x_2577_; uint32_t v_idx_2578_; lean_object* v_env_2579_; lean_object* v___x_2580_; 
v___x_2577_ = lean_array_uget_borrowed(v_as_2564_, v_i_2565_);
v_idx_2578_ = 0;
v_env_2579_ = lean_st_ref_get_field(v___y_2568_, v_idx_2578_);
v___x_2580_ = l_Lean_Environment_find_x3f(v_env_2579_, v___x_2577_, v___x_2576_);
lean_dec_ref(v_env_2579_);
if (lean_obj_tag(v___x_2580_) == 1)
{
lean_object* v_val_2581_; 
v_val_2581_ = lean_ctor_get(v___x_2580_, 0);
lean_inc(v_val_2581_);
lean_dec_ref_known(v___x_2580_, 1);
if (lean_obj_tag(v_val_2581_) == 5)
{
lean_object* v___x_2582_; 
lean_dec_ref_known(v_val_2581_, 1);
lean_inc(v___x_2577_);
v___x_2582_ = lean_array_push(v_b_2567_, v___x_2577_);
v_a_2571_ = v___x_2582_;
goto v___jp_2570_;
}
else
{
lean_dec(v_val_2581_);
v_a_2571_ = v_b_2567_;
goto v___jp_2570_;
}
}
else
{
lean_dec(v___x_2580_);
v_a_2571_ = v_b_2567_;
goto v___jp_2570_;
}
}
else
{
uint8_t v_tag_2583_; 
v_tag_2583_ = 0;
struct lean_results_1 _res = {v_b_2567_, v_tag_2583_};
return _res;
}
v___jp_2570_:
{
size_t v___x_2572_; size_t v___x_2573_; 
v___x_2572_ = ((size_t)1ULL);
v___x_2573_ = lean_usize_add(v_i_2565_, v___x_2572_);
v_i_2565_ = v___x_2573_;
v_b_2567_ = v_a_2571_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg___boxed(lean_object* v_as_2584_, lean_object* v_i_2585_, lean_object* v_stop_2586_, lean_object* v_b_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_){
_start:
{
size_t v_i_boxed_2590_; size_t v_stop_boxed_2591_; lean_object* v_res_2592_; 
v_i_boxed_2590_ = lean_unbox_usize(v_i_2585_);
lean_dec(v_i_2585_);
v_stop_boxed_2591_ = lean_unbox_usize(v_stop_2586_);
lean_dec(v_stop_2586_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(v_as_2584_, v_i_boxed_2590_, v_stop_boxed_2591_, v_b_2587_, v___y_2588_);
v_res_2592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2592_, 0, _res.v0);
}
lean_dec(v___y_2588_);
lean_dec_ref(v_as_2584_);
return v_res_2592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_compileInductives(lean_object* v_typeNames_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_){
_start:
{
lean_object* v_a_2600_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; uint8_t v___x_2614_; 
v___x_2611_ = lean_unsigned_to_nat(0u);
v___x_2612_ = lean_array_get_size(v_typeNames_2595_);
v___x_2613_ = ((lean_object*)(l_Lean_Compiler_LCNF_compileInductives___closed__0));
v___x_2614_ = lean_nat_dec_lt(v___x_2611_, v___x_2612_);
if (v___x_2614_ == 0)
{
v_a_2600_ = v___x_2613_;
goto v___jp_2599_;
}
else
{
size_t v___x_2615_; size_t v___x_2616_; lean_object* v___y_2617_; uint8_t v___y_2618_; 
v___x_2615_ = ((size_t)0ULL);
v___x_2616_ = lean_usize_of_nat(v___x_2612_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(v_typeNames_2595_, v___x_2615_, v___x_2616_, v___x_2613_, v_a_2597_);
v___y_2617_ = _res.v0;
v___y_2618_ = _res.v1;
}
if (v___y_2618_ == 0)
{
v_a_2600_ = v___y_2617_;
goto v___jp_2599_;
}
else
{
uint8_t v_tag_2619_; 
v_tag_2619_ = 1;
struct lean_results_1 _res = {v___y_2617_, v_tag_2619_};
return _res;
}
}
v___jp_2599_:
{
lean_object* v___x_2601_; size_t v_sz_2602_; size_t v___x_2603_; lean_object* v___y_2604_; uint8_t v___y_2605_; 
v___x_2601_ = lean_box(0);
v_sz_2602_ = lean_array_size(v_a_2600_);
v___x_2603_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__2(v_a_2600_, v_sz_2602_, v___x_2603_, v___x_2601_, v_a_2596_, v_a_2597_);
v___y_2604_ = _res.v0;
v___y_2605_ = _res.v1;
}
if (v___y_2605_ == 0)
{
lean_object* v___y_2606_; uint8_t v___y_2607_; 
lean_dec(v___y_2604_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__3(v_a_2600_, v_sz_2602_, v___x_2603_, v___x_2601_, v_a_2596_, v_a_2597_);
v___y_2606_ = _res.v0;
v___y_2607_ = _res.v1;
}
if (v___y_2607_ == 0)
{
lean_object* v___y_2608_; uint8_t v___y_2609_; 
lean_dec(v___y_2606_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__4(v_a_2600_, v_sz_2602_, v___x_2603_, v___x_2601_, v_a_2596_, v_a_2597_);
v___y_2608_ = _res.v0;
v___y_2609_ = _res.v1;
}
lean_dec_ref(v_a_2600_);
if (v___y_2609_ == 0)
{
uint8_t v_tag_2610_; 
lean_dec(v___y_2608_);
v_tag_2610_ = 0;
struct lean_results_1 _res = {v___x_2601_, v_tag_2610_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2608_, v___y_2609_};
return _res;
}
}
else
{
lean_dec_ref(v_a_2600_);
struct lean_results_1 _res = {v___y_2606_, v___y_2607_};
return _res;
}
}
else
{
lean_dec_ref(v_a_2600_);
struct lean_results_1 _res = {v___y_2604_, v___y_2605_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_compileInductives___boxed(lean_object* v_typeNames_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_){
_start:
{
lean_object* v_res_2624_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_compileInductives(v_typeNames_2620_, v_a_2621_, v_a_2622_);
v_res_2624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2624_, 0, _res.v0);
}
lean_dec(v_a_2622_);
lean_dec_ref(v_a_2621_);
lean_dec_ref(v_typeNames_2620_);
return v_res_2624_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1(uint8_t v_a_2625_, lean_object* v_as_2626_, lean_object* v_as_x27_2627_, lean_object* v_b_2628_, lean_object* v_a_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___redArg(v_a_2625_, v_as_x27_2627_, v_b_2628_, v___y_2630_, v___y_2631_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1___boxed(lean_object* v_a_2635_, lean_object* v_as_2636_, lean_object* v_as_x27_2637_, lean_object* v_b_2638_, lean_object* v_a_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
uint8_t v_a_7006__boxed_2643_; lean_object* v_res_2644_; 
v_a_7006__boxed_2643_ = lean_unbox(v_a_2635_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_compileInductives_spec__1(v_a_7006__boxed_2643_, v_as_2636_, v_as_x27_2637_, v_b_2638_, v_a_2639_, v___y_2640_, v___y_2641_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v_as_x27_2637_);
lean_dec(v_as_2636_);
return v_res_2644_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5(lean_object* v_as_2645_, size_t v_i_2646_, size_t v_stop_2647_, lean_object* v_b_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___redArg(v_as_2645_, v_i_2646_, v_stop_2647_, v_b_2648_, v___y_2650_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5___boxed(lean_object* v_as_2654_, lean_object* v_i_2655_, lean_object* v_stop_2656_, lean_object* v_b_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_){
_start:
{
size_t v_i_boxed_2661_; size_t v_stop_boxed_2662_; lean_object* v_res_2663_; 
v_i_boxed_2661_ = lean_unbox_usize(v_i_2655_);
lean_dec(v_i_2655_);
v_stop_boxed_2662_ = lean_unbox_usize(v_stop_2656_);
lean_dec(v_stop_2656_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_compileInductives_spec__5(v_as_2654_, v_i_boxed_2661_, v_stop_boxed_2662_, v_b_2657_, v___y_2658_, v___y_2659_);
v_res_2663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2663_, 0, _res.v0);
}
lean_dec(v___y_2659_);
lean_dec_ref(v___y_2658_);
lean_dec_ref(v_as_2654_);
return v_res_2663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0(lean_object* v_00_u03b1_2664_, lean_object* v_constName_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___redArg(v_constName_2665_, v___y_2666_, v___y_2667_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2671_, lean_object* v_constName_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_){
_start:
{
lean_object* v_res_2676_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0(v_00_u03b1_2671_, v_constName_2672_, v___y_2673_, v___y_2674_);
v_res_2676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2676_, 0, _res.v0);
}
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2673_);
return v_res_2676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2677_, lean_object* v_ref_2678_, lean_object* v_constName_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___redArg(v_ref_2678_, v_constName_2679_, v___y_2680_, v___y_2681_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2685_, lean_object* v_ref_2686_, lean_object* v_constName_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_){
_start:
{
lean_object* v_res_2691_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1(v_00_u03b1_2685_, v_ref_2686_, v_constName_2687_, v___y_2688_, v___y_2689_);
v_res_2691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2691_, 0, _res.v0);
}
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
lean_dec(v_ref_2686_);
return v_res_2691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7(lean_object* v_00_u03b1_2692_, lean_object* v_ref_2693_, lean_object* v_msg_2694_, lean_object* v_declHint_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___redArg(v_ref_2693_, v_msg_2694_, v_declHint_2695_, v___y_2696_, v___y_2697_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7___boxed(lean_object* v_00_u03b1_2701_, lean_object* v_ref_2702_, lean_object* v_msg_2703_, lean_object* v_declHint_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_){
_start:
{
lean_object* v_res_2708_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7(v_00_u03b1_2701_, v_ref_2702_, v_msg_2703_, v_declHint_2704_, v___y_2705_, v___y_2706_);
v_res_2708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2708_, 0, _res.v0);
}
lean_dec(v___y_2706_);
lean_dec_ref(v___y_2705_);
lean_dec(v_ref_2702_);
return v_res_2708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9(lean_object* v_msg_2709_, lean_object* v_declHint_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___redArg(v_msg_2709_, v_declHint_2710_, v___y_2712_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9___boxed(lean_object* v_msg_2716_, lean_object* v_declHint_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_){
_start:
{
lean_object* v_res_2721_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__8_spec__9(v_msg_2716_, v_declHint_2717_, v___y_2718_, v___y_2719_);
v_res_2721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2721_, 0, _res.v0);
}
lean_dec(v___y_2719_);
lean_dec_ref(v___y_2718_);
return v_res_2721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9(lean_object* v_00_u03b1_2722_, lean_object* v_ref_2723_, lean_object* v_msg_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___redArg(v_ref_2723_, v_msg_2724_, v___y_2725_, v___y_2726_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2730_, lean_object* v_ref_2731_, lean_object* v_msg_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_){
_start:
{
lean_object* v_res_2736_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_compileInductives_spec__0_spec__0_spec__1_spec__7_spec__9(v_00_u03b1_2730_, v_ref_2731_, v_msg_2732_, v___y_2733_, v___y_2734_);
v_res_2736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2736_, 0, _res.v0);
}
lean_dec(v___y_2734_);
lean_dec_ref(v___y_2733_);
lean_dec(v_ref_2731_);
return v_res_2736_;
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
