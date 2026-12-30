// Lean compiler output
// Module: Lean.Meta.FunInfo
// Imports: public import Lean.Meta.InferType import Init.Data.Range.Polymorphic.Iterators import Lean.Util.CollectFVars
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_level_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_Level_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_of_nat(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
uint8_t l_Lean_Meta_instBEqInfoCacheKey_beq(lean_object*, lean_object*);
uint8_t l_Lean_Level_hasMVar(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
extern lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_373817412____hygCtx___hyg_12_;
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_areRealizationsEnabledForConst(lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
extern lean_object* l_Lean_firstFrontendMacroScope;
lean_object* lean_mk_array(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_realizeValue_realizeAndReport___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_set_heartbeats(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint8_t l_Lean_Environment_isImportedConst(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_finished___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_logSnapshotTask___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_setAllDiagRanges(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFVarLocalDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
lean_object* l_Lean_getOutParamPositions_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
lean_object* lean_find_expr(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_23_;
struct lean_results_1 l_Lean_Meta_mkInfoCacheKey___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_hasMVar___boxed(lean_object*);
lean_object* l_Lean_Meta_instBEqInfoCacheKey_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instHashableInfoCacheKey___private__1___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_any___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_realizeValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0_value;
LEAN_EXPORT uint64_t l_List_foldl___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash_spec__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0_value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "FunInfo"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(112, 52, 23, 53, 37, 12, 118, 217)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(73, 147, 169, 8, 188, 234, 221, 232)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(140, 0, 92, 209, 70, 2, 10, 135)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(176, 237, 136, 34, 252, 176, 16, 86)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "FunInfoEnvCacheKey"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value),LEAN_SCALAR_PTR_LITERAL(77, 18, 248, 164, 207, 212, 124, 226)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instTypeNameFunInfoEnvCacheKey = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44__value;
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_hasMVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instBEqInfoCacheKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instHashableInfoCacheKey___private__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0_value;
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Meta.FunInfo"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0;
static lean_once_cell_t l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "trying to realize `"};
static const lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0 = (const lean_object*)&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0_value;
static const lean_string_object l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "` value but `enableRealizationsForConst` must be called for `"};
static const lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1 = (const lean_object*)&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1_value;
static const lean_string_object l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "` first"};
static const lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2 = (const lean_object*)&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2_value;
static const lean_string_object l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "Environment.realizeConst: `realizedImportedConsts` is empty"};
static const lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__3 = (const lean_object*)&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__3_value;
static const lean_ctor_object l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__3_value)}};
static const lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4 = (const lean_object*)&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3;
static const lean_string_object l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Meta.Basic"};
static const lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4_value;
static const lean_string_object l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.realizeValue"};
static const lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6;
static lean_once_cell_t l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed, .m_arity = 8, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = lean_nat_dec_eq(v_val_6_, v_val_7_);
return v___x_8_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1(v_x_9_, v_x_10_);
lean_dec(v_x_10_);
lean_dec(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__0(lean_object* v_x_13_, lean_object* v_x_14_){
_start:
{
if (!lean_is_scalar(v_x_13_))
{
if (!lean_is_scalar(v_x_14_))
{
lean_object* v_head_18_; lean_object* v_tail_19_; lean_object* v_head_20_; lean_object* v_tail_21_; uint8_t v___x_22_; 
v_head_18_ = lean_ctor_get(v_x_13_, 0);
v_tail_19_ = lean_ctor_get(v_x_13_, 1);
v_head_20_ = lean_ctor_get(v_x_14_, 0);
v_tail_21_ = lean_ctor_get(v_x_14_, 1);
v___x_22_ = lean_level_eq(v_head_18_, v_head_20_);
if (v___x_22_ == 0)
{
return v___x_22_;
}
else
{
v_x_13_ = v_tail_19_;
v_x_14_ = v_tail_21_;
goto _start;
}
}
else
{
uint8_t v___x_17_; 
v___x_17_ = 0;
return v___x_17_;
}
}
else
{
if (!lean_is_scalar(v_x_14_))
{
uint8_t v___x_16_; 
v___x_16_ = 0;
return v___x_16_;
}
else
{
uint8_t v___x_15_; 
v___x_15_ = 1;
return v___x_15_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__0___boxed(lean_object* v_x_24_, lean_object* v_x_25_){
_start:
{
uint8_t v_res_26_; lean_object* v_r_27_; 
v_res_26_ = l_List_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__0(v_x_24_, v_x_25_);
lean_dec(v_x_25_);
lean_dec(v_x_24_);
v_r_27_ = lean_box(v_res_26_);
return v_r_27_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(lean_object* v_x_28_, lean_object* v_x_29_){
_start:
{
lean_object* v_c_30_; lean_object* v_ls_31_; lean_object* v_maxArgs_x3f_32_; lean_object* v_c_33_; lean_object* v_ls_34_; lean_object* v_maxArgs_x3f_35_; uint8_t v___x_36_; 
v_c_30_ = lean_ctor_get(v_x_28_, 0);
v_ls_31_ = lean_ctor_get(v_x_28_, 1);
v_maxArgs_x3f_32_ = lean_ctor_get(v_x_28_, 2);
v_c_33_ = lean_ctor_get(v_x_29_, 0);
v_ls_34_ = lean_ctor_get(v_x_29_, 1);
v_maxArgs_x3f_35_ = lean_ctor_get(v_x_29_, 2);
v___x_36_ = lean_name_eq(v_c_30_, v_c_33_);
if (v___x_36_ == 0)
{
return v___x_36_;
}
else
{
uint8_t v___x_37_; 
v___x_37_ = l_List_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__0(v_ls_31_, v_ls_34_);
if (v___x_37_ == 0)
{
return v___x_37_;
}
else
{
uint8_t v___x_38_; 
v___x_38_ = l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1(v_maxArgs_x3f_32_, v_maxArgs_x3f_35_);
return v___x_38_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq___boxed(lean_object* v_x_39_, lean_object* v_x_40_){
_start:
{
uint8_t v_res_41_; lean_object* v_r_42_; 
v_res_41_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_39_, v_x_40_);
lean_dec_ref(v_x_40_);
lean_dec_ref(v_x_39_);
v_r_42_ = lean_box(v_res_41_);
return v_r_42_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash_spec__0(uint64_t v_x_45_, lean_object* v_x_46_){
_start:
{
if (!lean_is_scalar(v_x_46_))
{
lean_object* v_head_47_; lean_object* v_tail_48_; uint64_t v___x_49_; uint64_t v___x_50_; 
v_head_47_ = lean_ctor_get(v_x_46_, 0);
v_tail_48_ = lean_ctor_get(v_x_46_, 1);
v___x_49_ = l_Lean_Level_hash(v_head_47_);
v___x_50_ = lean_uint64_mix_hash(v_x_45_, v___x_49_);
v_x_45_ = v___x_50_;
v_x_46_ = v_tail_48_;
goto _start;
}
else
{
return v_x_45_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash_spec__0___boxed(lean_object* v_x_52_, lean_object* v_x_53_){
_start:
{
uint64_t v_x_73__boxed_54_; uint64_t v_res_55_; lean_object* v_r_56_; 
v_x_73__boxed_54_ = lean_unbox_uint64(v_x_52_);
lean_dec_ref(v_x_52_);
v_res_55_ = l_List_foldl___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash_spec__0(v_x_73__boxed_54_, v_x_53_);
lean_dec(v_x_53_);
v_r_56_ = lean_box_uint64(v_res_55_);
return v_r_56_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(lean_object* v_t_57_){
_start:
{
lean_object* v_c_58_; lean_object* v_ls_59_; lean_object* v_maxArgs_x3f_60_; uint64_t v___y_62_; 
v_c_58_ = lean_ctor_get(v_t_57_, 0);
v_ls_59_ = lean_ctor_get(v_t_57_, 1);
v_maxArgs_x3f_60_ = lean_ctor_get(v_t_57_, 2);
if (lean_obj_tag(v_c_58_) == 0)
{
uint64_t v___x_73_; 
v___x_73_ = 1723ULL;
v___y_62_ = v___x_73_;
goto v___jp_61_;
}
else
{
uint64_t v_hash_74_; 
v_hash_74_ = lean_ctor_get_uint64(v_c_58_, sizeof(void*)*2);
v___y_62_ = v_hash_74_;
goto v___jp_61_;
}
v___jp_61_:
{
uint64_t v___x_63_; uint64_t v___x_64_; uint64_t v___x_65_; 
v___x_63_ = 7ULL;
v___x_64_ = l_List_foldl___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash_spec__0(v___x_63_, v_ls_59_);
v___x_65_ = lean_uint64_mix_hash(v___y_62_, v___x_64_);
if (!lean_is_scalar(v_maxArgs_x3f_60_))
{
lean_object* v_val_68_; uint64_t v___x_69_; uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; 
v_val_68_ = lean_ctor_get(v_maxArgs_x3f_60_, 0);
v___x_69_ = lean_uint64_of_nat(v_val_68_);
v___x_70_ = 13ULL;
v___x_71_ = lean_uint64_mix_hash(v___x_69_, v___x_70_);
v___x_72_ = lean_uint64_mix_hash(v___x_65_, v___x_71_);
return v___x_72_;
}
else
{
uint64_t v___x_66_; uint64_t v___x_67_; 
v___x_66_ = 11ULL;
v___x_67_ = lean_uint64_mix_hash(v___x_65_, v___x_66_);
return v___x_67_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash___boxed(lean_object* v_t_75_){
_start:
{
uint64_t v_res_76_; lean_object* v_r_77_; 
v_res_76_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_t_75_);
lean_dec_ref(v_t_75_);
v_r_77_ = lean_box_uint64(v_res_76_);
return v_r_77_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(lean_object* v_fn_114_, lean_object* v_maxArgs_x3f_115_, lean_object* v_k_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___f_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___y_129_; uint8_t v___y_130_; 
v___f_122_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0));
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1));
v___x_124_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2));
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0));
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0));
v___x_127_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_));
v___x_128_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_23_;
lean_inc(v_maxArgs_x3f_115_);
lean_inc_ref(v_fn_114_);
{
struct lean_results_1 _res = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_114_, v_maxArgs_x3f_115_, v_a_117_);
v___y_129_ = _res.v0;
v___y_130_ = _res.v1;
}
if (v___y_130_ == 0)
{
lean_object* v_finfo_132_; lean_object* v___y_133_; lean_object* v___x_166_; lean_object* v_cache_167_; lean_object* v_funInfo_168_; lean_object* v___x_169_; 
v___x_166_ = lean_st_ref_get(v_a_118_);
v_cache_167_ = lean_ctor_get(v___x_166_, 1);
lean_inc_ref(v_cache_167_);
lean_dec(v___x_166_);
v_funInfo_168_ = lean_ctor_get(v_cache_167_, 1);
lean_inc_ref(v_funInfo_168_);
lean_dec_ref(v_cache_167_);
lean_inc(v___y_129_);
v___x_169_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_123_, v___x_124_, v_funInfo_168_, v___y_129_);
lean_dec_ref(v_funInfo_168_);
if (!lean_is_scalar(v___x_169_))
{
lean_object* v_val_180_; uint8_t v_tag_181_; 
lean_dec(v___y_129_);
lean_dec_ref(v_k_116_);
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
v_val_180_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_val_180_);
lean_dec_ref_known(v___x_169_, 1);
v_tag_181_ = 0;
struct lean_results_1 _res = {v_val_180_, v_tag_181_};
return _res;
}
else
{
if (lean_ptr_tag(v_fn_114_) == 4)
{
lean_object* v_declName_170_; lean_object* v_us_171_; uint8_t v___x_172_; 
v_declName_170_ = lean_ctor_get(v_fn_114_, 0);
lean_inc(v_declName_170_);
v_us_171_ = lean_ctor_get(v_fn_114_, 1);
lean_inc_n(v_us_171_, 2);
lean_dec_ref_known(v_fn_114_, 2);
v___x_172_ = l_List_any___redArg(v_us_171_, v___f_122_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; lean_object* v___y_174_; uint8_t v___y_175_; 
lean_inc(v_declName_170_);
v___x_173_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_173_, 0, v_declName_170_);
lean_ctor_set(v___x_173_, 1, v_us_171_);
lean_ctor_set(v___x_173_, 2, v_maxArgs_x3f_115_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeValue___redArg(v___x_125_, v___x_126_, v___x_127_, v___x_128_, v_declName_170_, v___x_173_, v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v___y_174_ = _res.v0;
v___y_175_ = _res.v1;
}
if (v___y_175_ == 0)
{
v_finfo_132_ = v___y_174_;
v___y_133_ = v_a_118_;
goto v___jp_131_;
}
else
{
lean_dec(v___y_129_);
struct lean_results_1 _res = {v___y_174_, v___y_175_};
return _res;
}
}
else
{
lean_object* v___x_176_; 
lean_dec(v_us_171_);
lean_dec(v_declName_170_);
lean_dec(v_maxArgs_x3f_115_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_176_ = lean_apply_5(v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
if (lean_ptr_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_176_, 1);
v_finfo_132_ = v_a_177_;
v___y_133_ = v_a_118_;
goto v___jp_131_;
}
else
{
lean_dec(v___y_129_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_176_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_176_);
lean_dec_ref(v___x_176_);
return _res;
}
}
}
else
{
lean_object* v___x_178_; 
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_178_ = lean_apply_5(v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
if (lean_ptr_tag(v___x_178_) == 0)
{
lean_object* v_a_179_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_178_, 1);
v_finfo_132_ = v_a_179_;
v___y_133_ = v_a_118_;
goto v___jp_131_;
}
else
{
lean_dec(v___y_129_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_178_);
lean_dec_ref(v___x_178_);
return _res;
}
}
}
v___jp_131_:
{
lean_object* v___x_134_; lean_object* v_cache_135_; lean_object* v_mctx_136_; lean_object* v_zetaDeltaFVarIds_137_; lean_object* v_postponed_138_; lean_object* v_diag_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_165_; 
v___x_134_ = lean_st_ref_take(v___y_133_);
v_cache_135_ = lean_ctor_get(v___x_134_, 1);
v_mctx_136_ = lean_ctor_get(v___x_134_, 0);
v_zetaDeltaFVarIds_137_ = lean_ctor_get(v___x_134_, 2);
v_postponed_138_ = lean_ctor_get(v___x_134_, 3);
v_diag_139_ = lean_ctor_get(v___x_134_, 4);
v_isSharedCheck_165_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_165_ == 0)
{
v___x_141_ = v___x_134_;
v_isShared_142_ = v_isSharedCheck_165_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_diag_139_);
lean_inc(v_postponed_138_);
lean_inc(v_zetaDeltaFVarIds_137_);
lean_inc(v_cache_135_);
lean_inc(v_mctx_136_);
lean_dec(v___x_134_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_165_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v_inferType_143_; lean_object* v_funInfo_144_; lean_object* v_synthInstance_145_; lean_object* v_whnf_146_; lean_object* v_defEqTrans_147_; lean_object* v_defEqPerm_148_; lean_object* v_unfold_149_; lean_object* v_noIota_150_; lean_object* v_noSmartUnfolding_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_164_; 
v_inferType_143_ = lean_ctor_get(v_cache_135_, 0);
v_funInfo_144_ = lean_ctor_get(v_cache_135_, 1);
v_synthInstance_145_ = lean_ctor_get(v_cache_135_, 2);
v_whnf_146_ = lean_ctor_get(v_cache_135_, 3);
v_defEqTrans_147_ = lean_ctor_get(v_cache_135_, 4);
v_defEqPerm_148_ = lean_ctor_get(v_cache_135_, 5);
v_unfold_149_ = lean_ctor_get(v_cache_135_, 6);
v_noIota_150_ = lean_ctor_get(v_cache_135_, 7);
v_noSmartUnfolding_151_ = lean_ctor_get(v_cache_135_, 8);
v_isSharedCheck_164_ = !lean_is_exclusive(v_cache_135_);
if (v_isSharedCheck_164_ == 0)
{
v___x_153_ = v_cache_135_;
v_isShared_154_ = v_isSharedCheck_164_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_noSmartUnfolding_151_);
lean_inc(v_noIota_150_);
lean_inc(v_unfold_149_);
lean_inc(v_defEqPerm_148_);
lean_inc(v_defEqTrans_147_);
lean_inc(v_whnf_146_);
lean_inc(v_synthInstance_145_);
lean_inc(v_funInfo_144_);
lean_inc(v_inferType_143_);
lean_dec(v_cache_135_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_164_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; lean_object* v___x_157_; 
lean_inc_ref(v_finfo_132_);
v___x_155_ = l_Lean_PersistentHashMap_insert___redArg(v___x_123_, v___x_124_, v_funInfo_144_, v___y_129_, v_finfo_132_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 1, v___x_155_);
v___x_157_ = v___x_153_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_inferType_143_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_163_, 2, v_synthInstance_145_);
lean_ctor_set(v_reuseFailAlloc_163_, 3, v_whnf_146_);
lean_ctor_set(v_reuseFailAlloc_163_, 4, v_defEqTrans_147_);
lean_ctor_set(v_reuseFailAlloc_163_, 5, v_defEqPerm_148_);
lean_ctor_set(v_reuseFailAlloc_163_, 6, v_unfold_149_);
lean_ctor_set(v_reuseFailAlloc_163_, 7, v_noIota_150_);
lean_ctor_set(v_reuseFailAlloc_163_, 8, v_noSmartUnfolding_151_);
v___x_157_ = v_reuseFailAlloc_163_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
lean_object* v___x_159_; 
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 1, v___x_157_);
v___x_159_ = v___x_141_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_mctx_136_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_zetaDeltaFVarIds_137_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_postponed_138_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_diag_139_);
v___x_159_ = v_reuseFailAlloc_162_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
lean_object* v___x_160_; uint8_t v_tag_161_; 
v___x_160_ = lean_st_ref_put(v___y_133_, v___x_159_);
v_tag_161_ = 0;
struct lean_results_1 _res = {v_finfo_132_, v_tag_161_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_182_; 
lean_dec_ref(v_k_116_);
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
v_tag_182_ = 1;
struct lean_results_1 _res = {v___y_129_, v_tag_182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___boxed(lean_object* v_fn_183_, lean_object* v_maxArgs_x3f_184_, lean_object* v_k_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(v_fn_183_, v_maxArgs_x3f_184_, v_k_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
return v_res_191_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(lean_object* v_k_192_, lean_object* v_t_193_){
_start:
{
if (!lean_is_scalar(v_t_193_))
{
lean_object* v_k_194_; lean_object* v_l_195_; lean_object* v_r_196_; uint8_t v___x_197_; 
v_k_194_ = lean_ctor_get(v_t_193_, 1);
v_l_195_ = lean_ctor_get(v_t_193_, 3);
v_r_196_ = lean_ctor_get(v_t_193_, 4);
v___x_197_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_192_, v_k_194_);
switch(v___x_197_)
{
case 0:
{
v_t_193_ = v_l_195_;
goto _start;
}
case 1:
{
uint8_t v___x_199_; 
v___x_199_ = 1;
return v___x_199_;
}
case 2:
{
v_t_193_ = v_r_196_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg___boxed(lean_object* v_k_202_, lean_object* v_t_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v_k_202_, v_t_203_);
lean_dec(v_t_203_);
lean_dec(v_k_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(lean_object* v_fvars_206_, lean_object* v_fvarSet_207_, lean_object* v_as_208_, size_t v_i_209_, size_t v_stop_210_, lean_object* v_b_211_){
_start:
{
lean_object* v___y_213_; uint8_t v___x_217_; 
v___x_217_ = lean_usize_dec_eq(v_i_209_, v_stop_210_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_218_ = l_Lean_instInhabitedExpr;
v___x_219_ = lean_array_uget_borrowed(v_as_208_, v_i_209_);
v___x_220_ = lean_array_get_borrowed(v___x_218_, v_fvars_206_, v___x_219_);
v___x_221_ = l_Lean_Expr_fvarId_x21(v___x_220_);
v___x_222_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v___x_221_, v_fvarSet_207_);
lean_dec(v___x_221_);
if (v___x_222_ == 0)
{
v___y_213_ = v_b_211_;
goto v___jp_212_;
}
else
{
lean_object* v___x_223_; 
lean_inc(v___x_219_);
v___x_223_ = lean_array_push(v_b_211_, v___x_219_);
v___y_213_ = v___x_223_;
goto v___jp_212_;
}
}
else
{
return v_b_211_;
}
v___jp_212_:
{
size_t v___x_214_; size_t v___x_215_; 
v___x_214_ = ((size_t)1ULL);
v___x_215_ = lean_usize_add(v_i_209_, v___x_214_);
v_i_209_ = v___x_215_;
v_b_211_ = v___y_213_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1___boxed(lean_object* v_fvars_224_, lean_object* v_fvarSet_225_, lean_object* v_as_226_, lean_object* v_i_227_, lean_object* v_stop_228_, lean_object* v_b_229_){
_start:
{
size_t v_i_boxed_230_; size_t v_stop_boxed_231_; lean_object* v_res_232_; 
v_i_boxed_230_ = lean_unbox_usize(v_i_227_);
lean_dec(v_i_227_);
v_stop_boxed_231_ = lean_unbox_usize(v_stop_228_);
lean_dec(v_stop_228_);
v_res_232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(v_fvars_224_, v_fvarSet_225_, v_as_226_, v_i_boxed_230_, v_stop_boxed_231_, v_b_229_);
lean_dec_ref(v_as_226_);
lean_dec(v_fvarSet_225_);
lean_dec_ref(v_fvars_224_);
return v_res_232_;
}
}
static lean_object* _init_l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_235_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0));
v___x_236_ = lean_box(1);
v___x_237_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_236_, v___x_235_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(lean_object* v_fvars_238_, lean_object* v_e_239_){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_240_ = lean_array_get_size(v_fvars_238_);
v___x_241_ = l_Array_range(v___x_240_);
v___x_242_ = lean_unsigned_to_nat(0u);
v___x_243_ = lean_array_get_size(v___x_241_);
v___x_244_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0));
v___x_245_ = lean_nat_dec_lt(v___x_242_, v___x_243_);
if (v___x_245_ == 0)
{
lean_dec_ref(v___x_241_);
lean_dec_ref(v_e_239_);
return v___x_244_;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v_fvarSet_248_; size_t v___x_249_; size_t v___x_250_; lean_object* v___x_251_; 
v___x_246_ = lean_obj_once(&l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1, &l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1_once, _init_l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1);
v___x_247_ = l_Lean_collectFVars(v___x_246_, v_e_239_);
v_fvarSet_248_ = lean_ctor_get(v___x_247_, 1);
lean_inc(v_fvarSet_248_);
lean_dec_ref(v___x_247_);
v___x_249_ = ((size_t)0ULL);
v___x_250_ = lean_usize_of_nat(v___x_243_);
v___x_251_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(v_fvars_238_, v_fvarSet_248_, v___x_241_, v___x_249_, v___x_250_, v___x_244_);
lean_dec_ref(v___x_241_);
lean_dec(v_fvarSet_248_);
return v___x_251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___boxed(lean_object* v_fvars_252_, lean_object* v_e_253_){
_start:
{
lean_object* v_res_254_; 
v_res_254_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_252_, v_e_253_);
lean_dec_ref(v_fvars_252_);
return v_res_254_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(lean_object* v_00_u03b2_255_, lean_object* v_k_256_, lean_object* v_t_257_){
_start:
{
uint8_t v___x_258_; 
v___x_258_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v_k_256_, v_t_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___boxed(lean_object* v_00_u03b2_259_, lean_object* v_k_260_, lean_object* v_t_261_){
_start:
{
uint8_t v_res_262_; lean_object* v_r_263_; 
v_res_262_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(v_00_u03b2_259_, v_k_260_, v_t_261_);
lean_dec(v_t_261_);
lean_dec(v_k_260_);
v_r_263_ = lean_box(v_res_262_);
return v_r_263_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(lean_object* v_a_264_, lean_object* v_as_265_, size_t v_i_266_, size_t v_stop_267_){
_start:
{
uint8_t v___x_268_; 
v___x_268_ = lean_usize_dec_eq(v_i_266_, v_stop_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_269_ = lean_array_uget_borrowed(v_as_265_, v_i_266_);
v___x_270_ = lean_nat_dec_eq(v_a_264_, v___x_269_);
if (v___x_270_ == 0)
{
size_t v___x_271_; size_t v___x_272_; 
v___x_271_ = ((size_t)1ULL);
v___x_272_ = lean_usize_add(v_i_266_, v___x_271_);
v_i_266_ = v___x_272_;
goto _start;
}
else
{
return v___x_270_;
}
}
else
{
uint8_t v___x_274_; 
v___x_274_ = 0;
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0___boxed(lean_object* v_a_275_, lean_object* v_as_276_, lean_object* v_i_277_, lean_object* v_stop_278_){
_start:
{
size_t v_i_boxed_279_; size_t v_stop_boxed_280_; uint8_t v_res_281_; lean_object* v_r_282_; 
v_i_boxed_279_ = lean_unbox_usize(v_i_277_);
lean_dec(v_i_277_);
v_stop_boxed_280_ = lean_unbox_usize(v_stop_278_);
lean_dec(v_stop_278_);
v_res_281_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(v_a_275_, v_as_276_, v_i_boxed_279_, v_stop_boxed_280_);
lean_dec_ref(v_as_276_);
lean_dec(v_a_275_);
v_r_282_ = lean_box(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(lean_object* v_as_283_, lean_object* v_a_284_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = lean_unsigned_to_nat(0u);
v___x_286_ = lean_array_get_size(v_as_283_);
v___x_287_ = lean_nat_dec_lt(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
return v___x_287_;
}
else
{
size_t v___x_288_; size_t v___x_289_; uint8_t v___x_290_; 
v___x_288_ = ((size_t)0ULL);
v___x_289_ = lean_usize_of_nat(v___x_286_);
v___x_290_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(v_a_284_, v_as_283_, v___x_288_, v___x_289_);
return v___x_290_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0___boxed(lean_object* v_as_291_, lean_object* v_a_292_){
_start:
{
uint8_t v_res_293_; lean_object* v_r_294_; 
v_res_293_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_as_291_, v_a_292_);
lean_dec(v_a_292_);
lean_dec_ref(v_as_291_);
v_r_294_ = lean_box(v_res_293_);
return v_r_294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(lean_object* v_backDeps_295_, size_t v_sz_296_, size_t v_i_297_, lean_object* v_bs_298_){
_start:
{
uint8_t v___x_299_; 
v___x_299_ = lean_usize_dec_lt(v_i_297_, v_sz_296_);
if (v___x_299_ == 0)
{
return v_bs_298_;
}
else
{
lean_object* v_v_300_; uint8_t v_binderInfo_301_; uint8_t v_hasFwdDeps_302_; lean_object* v_backDeps_303_; uint8_t v_isProp_304_; uint8_t v_isDecInst_305_; uint8_t v_isInstance_306_; uint8_t v_higherOrderOutParam_307_; uint8_t v_dependsOnHigherOrderOutParam_308_; lean_object* v___x_309_; lean_object* v_bs_x27_310_; lean_object* v___y_312_; 
v_v_300_ = lean_array_uget(v_bs_298_, v_i_297_);
v_binderInfo_301_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1);
v_hasFwdDeps_302_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1 + 1);
v_backDeps_303_ = lean_ctor_get(v_v_300_, 0);
v_isProp_304_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1 + 2);
v_isDecInst_305_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1 + 3);
v_isInstance_306_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1 + 4);
v_higherOrderOutParam_307_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1 + 5);
v_dependsOnHigherOrderOutParam_308_ = lean_ctor_get_uint8(v_v_300_, sizeof(void*)*1 + 6);
v___x_309_ = lean_unsigned_to_nat(0u);
v_bs_x27_310_ = lean_array_uset(v_bs_298_, v_i_297_, v___x_309_);
if (v_hasFwdDeps_302_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = lean_usize_to_nat(v_i_297_);
v___x_318_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_backDeps_295_, v___x_317_);
lean_dec(v___x_317_);
if (v___x_318_ == 0)
{
v___y_312_ = v_v_300_;
goto v___jp_311_;
}
else
{
lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_325_; 
lean_inc_ref(v_backDeps_303_);
v_isSharedCheck_325_ = !lean_is_exclusive(v_v_300_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; 
v_unused_326_ = lean_ctor_get(v_v_300_, 0);
lean_dec(v_unused_326_);
v___x_320_ = v_v_300_;
v_isShared_321_ = v_isSharedCheck_325_;
goto v_resetjp_319_;
}
else
{
lean_dec(v_v_300_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_325_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_323_; 
if (v_isShared_321_ == 0)
{
v___x_323_ = v___x_320_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_backDeps_303_);
lean_ctor_set_uint8(v_reuseFailAlloc_324_, sizeof(void*)*1, v_binderInfo_301_);
lean_ctor_set_uint8(v_reuseFailAlloc_324_, sizeof(void*)*1 + 2, v_isProp_304_);
lean_ctor_set_uint8(v_reuseFailAlloc_324_, sizeof(void*)*1 + 3, v_isDecInst_305_);
lean_ctor_set_uint8(v_reuseFailAlloc_324_, sizeof(void*)*1 + 4, v_isInstance_306_);
lean_ctor_set_uint8(v_reuseFailAlloc_324_, sizeof(void*)*1 + 5, v_higherOrderOutParam_307_);
lean_ctor_set_uint8(v_reuseFailAlloc_324_, sizeof(void*)*1 + 6, v_dependsOnHigherOrderOutParam_308_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
lean_ctor_set_uint8(v___x_323_, sizeof(void*)*1 + 1, v___x_318_);
v___y_312_ = v___x_323_;
goto v___jp_311_;
}
}
}
}
else
{
v___y_312_ = v_v_300_;
goto v___jp_311_;
}
v___jp_311_:
{
size_t v___x_313_; size_t v___x_314_; lean_object* v___x_315_; 
v___x_313_ = ((size_t)1ULL);
v___x_314_ = lean_usize_add(v_i_297_, v___x_313_);
v___x_315_ = lean_array_uset(v_bs_x27_310_, v_i_297_, v___y_312_);
v_i_297_ = v___x_314_;
v_bs_298_ = v___x_315_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg___boxed(lean_object* v_backDeps_327_, lean_object* v_sz_328_, lean_object* v_i_329_, lean_object* v_bs_330_){
_start:
{
size_t v_sz_boxed_331_; size_t v_i_boxed_332_; lean_object* v_res_333_; 
v_sz_boxed_331_ = lean_unbox_usize(v_sz_328_);
lean_dec(v_sz_328_);
v_i_boxed_332_ = lean_unbox_usize(v_i_329_);
lean_dec(v_i_329_);
v_res_333_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_327_, v_sz_boxed_331_, v_i_boxed_332_, v_bs_330_);
lean_dec_ref(v_backDeps_327_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(lean_object* v_pinfo_334_, lean_object* v_backDeps_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_336_ = lean_array_get_size(v_backDeps_335_);
v___x_337_ = lean_unsigned_to_nat(0u);
v___x_338_ = lean_nat_dec_eq(v___x_336_, v___x_337_);
if (v___x_338_ == 0)
{
size_t v_sz_339_; size_t v___x_340_; lean_object* v___x_341_; 
v_sz_339_ = lean_array_size(v_pinfo_334_);
v___x_340_ = ((size_t)0ULL);
v___x_341_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_335_, v_sz_339_, v___x_340_, v_pinfo_334_);
return v___x_341_;
}
else
{
return v_pinfo_334_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps___boxed(lean_object* v_pinfo_342_, lean_object* v_backDeps_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_pinfo_342_, v_backDeps_343_);
lean_dec_ref(v_backDeps_343_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(lean_object* v_backDeps_345_, lean_object* v_as_346_, size_t v_sz_347_, size_t v_i_348_, lean_object* v_bs_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_345_, v_sz_347_, v_i_348_, v_bs_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___boxed(lean_object* v_backDeps_351_, lean_object* v_as_352_, lean_object* v_sz_353_, lean_object* v_i_354_, lean_object* v_bs_355_){
_start:
{
size_t v_sz_boxed_356_; size_t v_i_boxed_357_; lean_object* v_res_358_; 
v_sz_boxed_356_ = lean_unbox_usize(v_sz_353_);
lean_dec(v_sz_353_);
v_i_boxed_357_ = lean_unbox_usize(v_i_354_);
lean_dec(v_i_354_);
v_res_358_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(v_backDeps_351_, v_as_352_, v_sz_boxed_356_, v_i_boxed_357_, v_bs_355_);
lean_dec_ref(v_as_352_);
lean_dec_ref(v_backDeps_351_);
return v_res_358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(lean_object* v_k_359_, lean_object* v_b_360_, lean_object* v_c_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v___x_367_; 
lean_inc(v___y_365_);
lean_inc_ref(v___y_364_);
lean_inc(v___y_363_);
lean_inc_ref(v___y_362_);
v___x_367_ = lean_apply_7(v_k_359_, v_b_360_, v_c_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_367_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_367_);
lean_dec_ref(v___x_367_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed(lean_object* v_k_368_, lean_object* v_b_369_, lean_object* v_c_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v_res_376_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(v_k_368_, v_b_369_, v_c_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v_res_376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_376_, 0, _res.v0);
}
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
return v_res_376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(lean_object* v_type_377_, lean_object* v_k_378_, uint8_t v_cleanupAnnotations_379_, uint8_t v_whnfType_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___f_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v___f_386_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_386_, 0, v_k_378_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_377_, v___f_386_, v_cleanupAnnotations_379_, v_whnfType_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
uint8_t v_tag_389_; 
v_tag_389_ = 0;
struct lean_results_1 _res = {v___y_387_, v_tag_389_};
return _res;
}
else
{
uint8_t v_tag_390_; 
v_tag_390_ = 1;
struct lean_results_1 _res = {v___y_387_, v_tag_390_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___boxed(lean_object* v_type_391_, lean_object* v_k_392_, lean_object* v_cleanupAnnotations_393_, lean_object* v_whnfType_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_400_; uint8_t v_whnfType_boxed_401_; lean_object* v_res_402_; 
v_cleanupAnnotations_boxed_400_ = lean_unbox(v_cleanupAnnotations_393_);
v_whnfType_boxed_401_ = lean_unbox(v_whnfType_394_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v_type_391_, v_k_392_, v_cleanupAnnotations_boxed_400_, v_whnfType_boxed_401_, v___y_395_, v___y_396_, v___y_397_, v___y_398_);
v_res_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_402_, 0, _res.v0);
}
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
return v_res_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(lean_object* v_00_u03b1_403_, lean_object* v_type_404_, lean_object* v_k_405_, uint8_t v_cleanupAnnotations_406_, uint8_t v_whnfType_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v_type_404_, v_k_405_, v_cleanupAnnotations_406_, v_whnfType_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___boxed(lean_object* v_00_u03b1_415_, lean_object* v_type_416_, lean_object* v_k_417_, lean_object* v_cleanupAnnotations_418_, lean_object* v_whnfType_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_425_; uint8_t v_whnfType_boxed_426_; lean_object* v_res_427_; 
v_cleanupAnnotations_boxed_425_ = lean_unbox(v_cleanupAnnotations_418_);
v_whnfType_boxed_426_ = lean_unbox(v_whnfType_419_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(v_00_u03b1_415_, v_type_416_, v_k_417_, v_cleanupAnnotations_boxed_425_, v_whnfType_boxed_426_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(lean_object* v_msg_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v___f_435_; lean_object* v___x_7206__overap_436_; lean_object* v___x_437_; 
v___f_435_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_7206__overap_436_ = lean_panic_fn_borrowed(v___f_435_, v_msg_429_);
lean_inc(v___y_433_);
lean_inc_ref(v___y_432_);
lean_inc(v___y_431_);
lean_inc_ref(v___y_430_);
v___x_437_ = lean_apply_5(v___x_7206__overap_436_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_437_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_437_);
lean_dec_ref(v___x_437_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___boxed(lean_object* v_msg_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v_msg_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(lean_object* v_type_445_, lean_object* v_maxFVars_x3f_446_, lean_object* v_k_447_, uint8_t v_cleanupAnnotations_448_, uint8_t v_whnfType_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v___f_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v___f_455_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_455_, 0, v_k_447_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_445_, v_maxFVars_x3f_446_, v___f_455_, v_cleanupAnnotations_448_, v_whnfType_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
uint8_t v_tag_458_; 
v_tag_458_ = 0;
struct lean_results_1 _res = {v___y_456_, v_tag_458_};
return _res;
}
else
{
uint8_t v_tag_459_; 
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_459_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg___boxed(lean_object* v_type_460_, lean_object* v_maxFVars_x3f_461_, lean_object* v_k_462_, lean_object* v_cleanupAnnotations_463_, lean_object* v_whnfType_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_470_; uint8_t v_whnfType_boxed_471_; lean_object* v_res_472_; 
v_cleanupAnnotations_boxed_470_ = lean_unbox(v_cleanupAnnotations_463_);
v_whnfType_boxed_471_ = lean_unbox(v_whnfType_464_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_type_460_, v_maxFVars_x3f_461_, v_k_462_, v_cleanupAnnotations_boxed_470_, v_whnfType_boxed_471_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
v_res_472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_472_, 0, _res.v0);
}
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
return v_res_472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(lean_object* v_00_u03b1_473_, lean_object* v_type_474_, lean_object* v_maxFVars_x3f_475_, lean_object* v_k_476_, uint8_t v_cleanupAnnotations_477_, uint8_t v_whnfType_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_type_474_, v_maxFVars_x3f_475_, v_k_476_, v_cleanupAnnotations_477_, v_whnfType_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___boxed(lean_object* v_00_u03b1_486_, lean_object* v_type_487_, lean_object* v_maxFVars_x3f_488_, lean_object* v_k_489_, lean_object* v_cleanupAnnotations_490_, lean_object* v_whnfType_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_497_; uint8_t v_whnfType_boxed_498_; lean_object* v_res_499_; 
v_cleanupAnnotations_boxed_497_ = lean_unbox(v_cleanupAnnotations_490_);
v_whnfType_boxed_498_ = lean_unbox(v_whnfType_491_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(v_00_u03b1_486_, v_type_487_, v_maxFVars_x3f_488_, v_k_489_, v_cleanupAnnotations_boxed_497_, v_whnfType_boxed_498_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(lean_object* v_xs_500_, lean_object* v_v_501_, lean_object* v_i_502_){
_start:
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = lean_array_get_size(v_xs_500_);
v___x_504_ = lean_nat_dec_lt(v_i_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
lean_dec(v_i_502_);
v___x_505_ = lean_box(0);
return v___x_505_;
}
else
{
lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_506_ = lean_array_fget_borrowed(v_xs_500_, v_i_502_);
v___x_507_ = lean_expr_eqv(v___x_506_, v_v_501_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = lean_unsigned_to_nat(1u);
v___x_509_ = lean_nat_add(v_i_502_, v___x_508_);
lean_dec(v_i_502_);
v_i_502_ = v___x_509_;
goto _start;
}
else
{
lean_object* v___x_511_; 
v___x_511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_511_, 0, v_i_502_);
return v___x_511_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4___boxed(lean_object* v_xs_512_, lean_object* v_v_513_, lean_object* v_i_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(v_xs_512_, v_v_513_, v_i_514_);
lean_dec_ref(v_v_513_);
lean_dec_ref(v_xs_512_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(lean_object* v_xs_516_, lean_object* v_v_517_){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_unsigned_to_nat(0u);
v___x_519_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(v_xs_516_, v_v_517_, v___x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1___boxed(lean_object* v_xs_520_, lean_object* v_v_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(v_xs_520_, v_v_521_);
lean_dec_ref(v_v_521_);
lean_dec_ref(v_xs_520_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(lean_object* v_xs_523_, lean_object* v_v_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(v_xs_523_, v_v_524_);
if (!lean_is_scalar(v___x_525_))
{
lean_object* v_val_527_; lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_534_; 
v_val_527_ = lean_ctor_get(v___x_525_, 0);
v_isSharedCheck_534_ = !lean_is_exclusive(v___x_525_);
if (v_isSharedCheck_534_ == 0)
{
v___x_529_ = v___x_525_;
v_isShared_530_ = v_isSharedCheck_534_;
goto v_resetjp_528_;
}
else
{
lean_inc(v_val_527_);
lean_dec(v___x_525_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_534_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v___x_532_; 
if (v_isShared_530_ == 0)
{
v___x_532_ = v___x_529_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_val_527_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
}
else
{
lean_object* v___x_526_; 
v___x_526_ = lean_box(0);
return v___x_526_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1___boxed(lean_object* v_xs_535_, lean_object* v_v_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(v_xs_535_, v_v_536_);
lean_dec_ref(v_v_536_);
lean_dec_ref(v_xs_535_);
return v_res_537_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(lean_object* v_upperBound_538_, lean_object* v_val_539_, lean_object* v___y_540_, lean_object* v_fvars_541_, lean_object* v_next_542_, lean_object* v_upperBound_543_, lean_object* v_a_544_, lean_object* v_b_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
lean_object* v_a_552_; uint8_t v___x_557_; 
v___x_557_ = lean_nat_dec_lt(v_a_544_, v_upperBound_538_);
if (v___x_557_ == 0)
{
uint8_t v_tag_558_; 
lean_dec(v_a_544_);
v_tag_558_ = 0;
struct lean_results_1 _res = {v_b_545_, v_tag_558_};
return _res;
}
else
{
lean_object* v_fst_559_; lean_object* v_snd_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_612_; 
v_fst_559_ = lean_ctor_get(v_b_545_, 0);
v_snd_560_ = lean_ctor_get(v_b_545_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v_b_545_);
if (v_isSharedCheck_612_ == 0)
{
v___x_562_ = v_b_545_;
v_isShared_563_ = v_isSharedCheck_612_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_snd_560_);
lean_inc(v_fst_559_);
lean_dec(v_b_545_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_612_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
uint8_t v___x_564_; 
v___x_564_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_val_539_, v_a_544_);
if (v___x_564_ == 0)
{
lean_object* v___x_566_; 
if (v_isShared_563_ == 0)
{
v___x_566_ = v___x_562_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_fst_559_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_snd_560_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
v_a_552_ = v___x_566_;
goto v___jp_551_;
}
}
else
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_array_fget_borrowed(v___y_540_, v_a_544_);
v___x_569_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(v_fvars_541_, v___x_568_);
if (lean_obj_tag(v___x_569_) == 1)
{
lean_object* v_val_570_; uint8_t v___x_571_; lean_object* v___x_572_; 
v_val_570_ = lean_ctor_get(v___x_569_, 0);
lean_inc(v_val_570_);
lean_dec_ref_known(v___x_569_, 1);
v___x_571_ = lean_nat_dec_lt(v_next_542_, v_upperBound_543_);
lean_inc(v___x_568_);
v___x_572_ = lean_infer_type(v___x_568_, v___y_546_, v___y_547_, v___y_548_, v___y_549_);
if (lean_ptr_tag(v___x_572_) == 0)
{
lean_object* v_a_573_; lean_object* v___x_574_; 
v_a_573_ = lean_ctor_get(v___x_572_, 0);
lean_inc(v_a_573_);
lean_dec_ref_known(v___x_572_, 1);
v___x_574_ = lean_whnf(v_a_573_, v___y_546_, v___y_547_, v___y_548_, v___y_549_);
if (lean_ptr_tag(v___x_574_) == 0)
{
lean_object* v_a_575_; lean_object* v___y_577_; uint8_t v___x_583_; 
v_a_575_ = lean_ctor_get(v___x_574_, 0);
lean_inc(v_a_575_);
lean_dec_ref_known(v___x_574_, 1);
v___x_583_ = l_Lean_Expr_isForall(v_a_575_);
lean_dec(v_a_575_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; 
lean_dec(v_val_570_);
lean_del_object(v___x_562_);
v___x_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_584_, 0, v_fst_559_);
lean_ctor_set(v___x_584_, 1, v_snd_560_);
v_a_552_ = v___x_584_;
goto v___jp_551_;
}
else
{
lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_585_ = lean_array_get_size(v_fst_559_);
v___x_586_ = lean_nat_dec_lt(v_val_570_, v___x_585_);
if (v___x_586_ == 0)
{
lean_dec(v_val_570_);
v___y_577_ = v_fst_559_;
goto v___jp_576_;
}
else
{
lean_object* v_v_587_; uint8_t v_binderInfo_588_; uint8_t v_hasFwdDeps_589_; lean_object* v_backDeps_590_; uint8_t v_isProp_591_; uint8_t v_isDecInst_592_; uint8_t v_isInstance_593_; uint8_t v_dependsOnHigherOrderOutParam_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_604_; 
v_v_587_ = lean_array_fget(v_fst_559_, v_val_570_);
v_binderInfo_588_ = lean_ctor_get_uint8(v_v_587_, sizeof(void*)*1);
v_hasFwdDeps_589_ = lean_ctor_get_uint8(v_v_587_, sizeof(void*)*1 + 1);
v_backDeps_590_ = lean_ctor_get(v_v_587_, 0);
v_isProp_591_ = lean_ctor_get_uint8(v_v_587_, sizeof(void*)*1 + 2);
v_isDecInst_592_ = lean_ctor_get_uint8(v_v_587_, sizeof(void*)*1 + 3);
v_isInstance_593_ = lean_ctor_get_uint8(v_v_587_, sizeof(void*)*1 + 4);
v_dependsOnHigherOrderOutParam_594_ = lean_ctor_get_uint8(v_v_587_, sizeof(void*)*1 + 6);
v_isSharedCheck_604_ = !lean_is_exclusive(v_v_587_);
if (v_isSharedCheck_604_ == 0)
{
v___x_596_ = v_v_587_;
v_isShared_597_ = v_isSharedCheck_604_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_backDeps_590_);
lean_dec(v_v_587_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_604_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v_xs_x27_599_; lean_object* v___x_601_; 
v___x_598_ = lean_box(0);
v_xs_x27_599_ = lean_array_fset(v_fst_559_, v_val_570_, v___x_598_);
if (v_isShared_597_ == 0)
{
v___x_601_ = v___x_596_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_backDeps_590_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*1, v_binderInfo_588_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*1 + 1, v_hasFwdDeps_589_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*1 + 2, v_isProp_591_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*1 + 3, v_isDecInst_592_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*1 + 4, v_isInstance_593_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*1 + 6, v_dependsOnHigherOrderOutParam_594_);
v___x_601_ = v_reuseFailAlloc_603_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_object* v___x_602_; 
lean_ctor_set_uint8(v___x_601_, sizeof(void*)*1 + 5, v___x_571_);
v___x_602_ = lean_array_fset(v_xs_x27_599_, v_val_570_, v___x_601_);
lean_dec(v_val_570_);
v___y_577_ = v___x_602_;
goto v___jp_576_;
}
}
}
}
v___jp_576_:
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_578_ = l_Lean_Expr_fvarId_x21(v___x_568_);
v___x_579_ = l_Lean_FVarIdSet_insert(v_snd_560_, v___x_578_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 1, v___x_579_);
lean_ctor_set(v___x_562_, 0, v___y_577_);
v___x_581_ = v___x_562_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___y_577_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
v_a_552_ = v___x_581_;
goto v___jp_551_;
}
}
}
else
{
lean_object* v_a_605_; uint8_t v_tag_606_; 
lean_dec(v_val_570_);
lean_del_object(v___x_562_);
lean_dec(v_snd_560_);
lean_dec(v_fst_559_);
lean_dec(v_a_544_);
v_a_605_ = lean_ctor_get(v___x_574_, 0);
lean_inc(v_a_605_);
lean_dec_ref_known(v___x_574_, 1);
v_tag_606_ = 1;
struct lean_results_1 _res = {v_a_605_, v_tag_606_};
return _res;
}
}
else
{
lean_object* v_a_607_; uint8_t v_tag_608_; 
lean_dec(v_val_570_);
lean_del_object(v___x_562_);
lean_dec(v_snd_560_);
lean_dec(v_fst_559_);
lean_dec(v_a_544_);
v_a_607_ = lean_ctor_get(v___x_572_, 0);
lean_inc(v_a_607_);
lean_dec_ref_known(v___x_572_, 1);
v_tag_608_ = 1;
struct lean_results_1 _res = {v_a_607_, v_tag_608_};
return _res;
}
}
else
{
lean_object* v___x_610_; 
lean_dec(v___x_569_);
if (v_isShared_563_ == 0)
{
v___x_610_ = v___x_562_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_fst_559_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_snd_560_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
v_a_552_ = v___x_610_;
goto v___jp_551_;
}
}
}
}
}
v___jp_551_:
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = lean_unsigned_to_nat(1u);
v___x_554_ = lean_nat_add(v_a_544_, v___x_553_);
lean_dec(v_a_544_);
v_a_544_ = v___x_554_;
v_b_545_ = v_a_552_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg___boxed(lean_object* v_upperBound_613_, lean_object* v_val_614_, lean_object* v___y_615_, lean_object* v_fvars_616_, lean_object* v_next_617_, lean_object* v_upperBound_618_, lean_object* v_a_619_, lean_object* v_b_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_613_, v_val_614_, v___y_615_, v_fvars_616_, v_next_617_, v_upperBound_618_, v_a_619_, v_b_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v_upperBound_618_);
lean_dec(v_next_617_);
lean_dec_ref(v_fvars_616_);
lean_dec_ref(v___y_615_);
lean_dec_ref(v_val_614_);
lean_dec(v_upperBound_613_);
return v_res_626_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(lean_object* v_x_630_, lean_object* v_type_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
lean_object* v___x_637_; uint8_t v___x_638_; uint8_t v_tag_639_; lean_object* v___x_640_; 
v___x_637_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1));
v___x_638_ = l_Lean_Expr_isAppOf(v_type_631_, v___x_637_);
v_tag_639_ = 0;
v___x_640_ = lean_box(v___x_638_);
struct lean_results_1 _res = {v___x_640_, v_tag_639_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed(lean_object* v_x_641_, lean_object* v_type_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(v_x_641_, v_type_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec_ref(v_type_642_);
lean_dec_ref(v_x_641_);
return v_res_648_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(lean_object* v_snd_649_, lean_object* v_e_650_){
_start:
{
uint8_t v___x_651_; 
v___x_651_ = l_Lean_Expr_isFVar(v_e_650_);
if (v___x_651_ == 0)
{
return v___x_651_;
}
else
{
lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_652_ = l_Lean_Expr_fvarId_x21(v_e_650_);
v___x_653_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v___x_652_, v_snd_649_);
lean_dec(v___x_652_);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed(lean_object* v_snd_654_, lean_object* v_e_655_){
_start:
{
uint8_t v_res_656_; lean_object* v_r_657_; 
v_res_656_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(v_snd_654_, v_e_655_);
lean_dec_ref(v_e_655_);
lean_dec(v_snd_654_);
v_r_657_ = lean_box(v_res_656_);
return v_r_657_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_664_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_665_ = lean_unsigned_to_nat(47u);
v___x_666_ = lean_unsigned_to_nat(107u);
v___x_667_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3));
v___x_668_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2));
v___x_669_ = l_mkPanicMessageWithDecl(v___x_668_, v___x_667_, v___x_666_, v___x_665_, v___x_664_);
return v___x_669_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(lean_object* v_upperBound_670_, lean_object* v_fvars_671_, lean_object* v_a_672_, lean_object* v_b_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_a_680_; uint8_t v___x_685_; 
v___x_685_ = lean_nat_dec_lt(v_a_672_, v_upperBound_670_);
if (v___x_685_ == 0)
{
uint8_t v_tag_686_; 
lean_dec(v_a_672_);
v_tag_686_ = 0;
struct lean_results_1 _res = {v_b_673_, v_tag_686_};
return _res;
}
else
{
lean_object* v_fst_687_; lean_object* v_snd_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_769_; 
v_fst_687_ = lean_ctor_get(v_b_673_, 0);
v_snd_688_ = lean_ctor_get(v_b_673_, 1);
v_isSharedCheck_769_ = !lean_is_exclusive(v_b_673_);
if (v_isSharedCheck_769_ == 0)
{
v___x_690_ = v_b_673_;
v_isShared_691_ = v_isSharedCheck_769_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_snd_688_);
lean_inc(v_fst_687_);
lean_dec(v_b_673_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_769_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___y_693_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v___f_712_; lean_object* v___f_713_; lean_object* v___x_714_; lean_object* v___y_715_; uint8_t v___y_716_; 
v___f_712_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0));
lean_inc(v_snd_688_);
v___f_713_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_713_, 0, v_snd_688_);
v___x_714_ = lean_array_fget_borrowed(v_fvars_671_, v_a_672_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarLocalDecl___redArg(v___x_714_, v___y_674_, v___y_676_, v___y_677_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
if (v___y_716_ == 0)
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___y_720_; uint8_t v___y_721_; uint8_t v___y_722_; uint8_t v___y_757_; 
v___x_717_ = l_Lean_LocalDecl_type(v___y_715_);
lean_inc_ref(v___x_717_);
v___x_718_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_671_, v___x_717_);
if (!lean_is_scalar(v_snd_688_))
{
lean_object* v___x_765_; 
v___x_765_ = lean_find_expr(v___f_713_, v___x_717_);
lean_dec_ref(v___f_713_);
if (!lean_is_scalar(v___x_765_))
{
lean_dec_ref_known(v___x_765_, 1);
v___y_757_ = v___x_685_;
goto v___jp_756_;
}
else
{
uint8_t v___x_766_; 
v___x_766_ = 0;
v___y_757_ = v___x_766_;
goto v___jp_756_;
}
}
else
{
uint8_t v___x_767_; 
lean_dec_ref(v___f_713_);
v___x_767_ = 0;
v___y_757_ = v___x_767_;
goto v___jp_756_;
}
v___jp_719_:
{
lean_object* v___x_723_; lean_object* v___y_724_; uint8_t v___y_725_; 
v___x_723_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_687_, v___x_718_);
lean_inc_ref(v___x_717_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_717_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
if (v___y_725_ == 0)
{
uint8_t v___x_726_; lean_object* v___y_727_; uint8_t v___y_728_; 
v___x_726_ = 0;
lean_inc_ref(v___x_717_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v___x_717_, v___f_712_, v___x_726_, v___x_726_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_727_ = _res.v0;
v___y_728_ = _res.v1;
}
if (v___y_728_ == 0)
{
uint8_t v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; uint8_t v___x_732_; lean_object* v___x_733_; 
v___x_729_ = l_Lean_LocalDecl_binderInfo(v___y_715_);
lean_dec(v___y_715_);
v___x_730_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v___x_730_, 0, v___x_718_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1, v___x_729_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1 + 1, v___x_726_);
v___x_731_ = lean_unbox(v___y_724_);
lean_dec(v___y_724_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1 + 2, v___x_731_);
v___x_732_ = lean_unbox(v___y_727_);
lean_dec(v___y_727_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1 + 3, v___x_732_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1 + 4, v___y_722_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1 + 5, v___x_726_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*1 + 6, v___y_721_);
v___x_733_ = lean_array_push(v___x_723_, v___x_730_);
if (v___y_722_ == 0)
{
lean_object* v___x_734_; 
lean_dec(v___y_720_);
lean_dec_ref(v___x_717_);
lean_del_object(v___x_690_);
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v_snd_688_);
v_a_680_ = v___x_734_;
goto v___jp_679_;
}
else
{
if (lean_obj_tag(v___y_720_) == 1)
{
lean_object* v_val_735_; lean_object* v___x_736_; lean_object* v_env_737_; lean_object* v___x_738_; 
v_val_735_ = lean_ctor_get(v___y_720_, 0);
lean_inc(v_val_735_);
lean_dec_ref_known(v___y_720_, 1);
v___x_736_ = lean_st_ref_get(v___y_677_);
v_env_737_ = lean_ctor_get(v___x_736_, 0);
lean_inc_ref(v_env_737_);
lean_dec(v___x_736_);
v___x_738_ = l_Lean_getOutParamPositions_x3f(v_env_737_, v_val_735_);
lean_dec(v_val_735_);
lean_dec_ref(v_env_737_);
if (lean_obj_tag(v___x_738_) == 1)
{
lean_object* v_val_739_; lean_object* v___x_740_; lean_object* v___x_741_; uint8_t v___x_742_; 
v_val_739_ = lean_ctor_get(v___x_738_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v___x_738_, 1);
v___x_740_ = lean_array_get_size(v_val_739_);
v___x_741_ = lean_unsigned_to_nat(0u);
v___x_742_ = lean_nat_dec_eq(v___x_740_, v___x_741_);
if (v___x_742_ == 0)
{
uint8_t v___x_743_; 
v___x_743_ = l_Lean_Expr_isApp(v___x_717_);
if (v___x_743_ == 0)
{
lean_object* v___x_744_; 
lean_dec_ref(v___x_717_);
v___x_744_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1));
v___y_693_ = v___x_733_;
v___y_694_ = v_val_739_;
v___y_695_ = v___x_744_;
goto v___jp_692_;
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_745_ = l_Lean_Expr_getAppNumArgs(v___x_717_);
v___x_746_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_745_, v___x_717_);
lean_dec_ref(v___x_717_);
lean_dec(v___x_745_);
v___y_693_ = v___x_733_;
v___y_694_ = v_val_739_;
v___y_695_ = v___x_746_;
goto v___jp_692_;
}
}
else
{
lean_object* v___x_747_; 
lean_dec(v_val_739_);
lean_dec_ref(v___x_717_);
lean_del_object(v___x_690_);
v___x_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_733_);
lean_ctor_set(v___x_747_, 1, v_snd_688_);
v_a_680_ = v___x_747_;
goto v___jp_679_;
}
}
else
{
lean_object* v___x_748_; 
lean_dec(v___x_738_);
lean_dec_ref(v___x_717_);
lean_del_object(v___x_690_);
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v___x_733_);
lean_ctor_set(v___x_748_, 1, v_snd_688_);
v_a_680_ = v___x_748_;
goto v___jp_679_;
}
}
else
{
lean_object* v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
lean_dec(v___y_720_);
lean_dec_ref(v___x_717_);
lean_del_object(v___x_690_);
v___x_749_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v___x_749_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_object* v___x_752_; 
lean_dec(v___y_750_);
v___x_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_752_, 0, v___x_733_);
lean_ctor_set(v___x_752_, 1, v_snd_688_);
v_a_680_ = v___x_752_;
goto v___jp_679_;
}
else
{
uint8_t v_tag_753_; 
lean_dec_ref(v___x_733_);
lean_dec(v_snd_688_);
lean_dec(v_a_672_);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_753_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_754_; 
lean_dec(v___y_724_);
lean_dec_ref(v___x_723_);
lean_dec(v___y_720_);
lean_dec_ref(v___x_718_);
lean_dec_ref(v___x_717_);
lean_dec(v___y_715_);
lean_del_object(v___x_690_);
lean_dec(v_snd_688_);
lean_dec(v_a_672_);
v_tag_754_ = 1;
struct lean_results_1 _res = {v___y_727_, v_tag_754_};
return _res;
}
}
else
{
uint8_t v_tag_755_; 
lean_dec_ref(v___x_723_);
lean_dec(v___y_720_);
lean_dec_ref(v___x_718_);
lean_dec_ref(v___x_717_);
lean_dec(v___y_715_);
lean_del_object(v___x_690_);
lean_dec(v_snd_688_);
lean_dec(v_a_672_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___y_724_, v_tag_755_};
return _res;
}
}
v___jp_756_:
{
lean_object* v___y_758_; uint8_t v___y_759_; 
lean_inc_ref(v___x_717_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v___x_717_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_758_ = _res.v0;
v___y_759_ = _res.v1;
}
if (v___y_759_ == 0)
{
if (!lean_is_scalar(v___y_758_))
{
uint8_t v___x_761_; uint8_t v___x_762_; 
v___x_761_ = l_Lean_LocalDecl_binderInfo(v___y_715_);
v___x_762_ = l_Lean_BinderInfo_isExplicit(v___x_761_);
if (v___x_762_ == 0)
{
v___y_720_ = v___y_758_;
v___y_721_ = v___y_757_;
v___y_722_ = v___x_685_;
goto v___jp_719_;
}
else
{
uint8_t v___x_763_; 
v___x_763_ = 0;
v___y_720_ = v___y_758_;
v___y_721_ = v___y_757_;
v___y_722_ = v___x_763_;
goto v___jp_719_;
}
}
else
{
uint8_t v___x_760_; 
v___x_760_ = 0;
v___y_720_ = v___y_758_;
v___y_721_ = v___y_757_;
v___y_722_ = v___x_760_;
goto v___jp_719_;
}
}
else
{
uint8_t v_tag_764_; 
lean_dec_ref(v___x_718_);
lean_dec_ref(v___x_717_);
lean_dec(v___y_715_);
lean_del_object(v___x_690_);
lean_dec(v_snd_688_);
lean_dec(v_fst_687_);
lean_dec(v_a_672_);
v_tag_764_ = 1;
struct lean_results_1 _res = {v___y_758_, v_tag_764_};
return _res;
}
}
}
else
{
uint8_t v_tag_768_; 
lean_dec_ref(v___f_713_);
lean_del_object(v___x_690_);
lean_dec(v_snd_688_);
lean_dec(v_fst_687_);
lean_dec(v_a_672_);
v_tag_768_ = 1;
struct lean_results_1 _res = {v___y_715_, v_tag_768_};
return _res;
}
v___jp_692_:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_699_; 
v___x_696_ = lean_array_get_size(v___y_695_);
v___x_697_ = lean_unsigned_to_nat(0u);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 0, v___y_693_);
v___x_699_ = v___x_690_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___y_693_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v_snd_688_);
v___x_699_ = v_reuseFailAlloc_711_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___y_700_; uint8_t v___y_701_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v___x_696_, v___y_694_, v___y_695_, v_fvars_671_, v_a_672_, v_upperBound_670_, v___x_697_, v___x_699_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
lean_dec_ref(v___y_695_);
lean_dec_ref(v___y_694_);
if (v___y_701_ == 0)
{
lean_object* v_fst_702_; lean_object* v_snd_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_710_; 
v_fst_702_ = lean_ctor_get(v___y_700_, 0);
v_snd_703_ = lean_ctor_get(v___y_700_, 1);
v_isSharedCheck_710_ = !lean_is_exclusive(v___y_700_);
if (v_isSharedCheck_710_ == 0)
{
v___x_705_ = v___y_700_;
v_isShared_706_ = v_isSharedCheck_710_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_snd_703_);
lean_inc(v_fst_702_);
lean_dec(v___y_700_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_710_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_708_; 
if (v_isShared_706_ == 0)
{
v___x_708_ = v___x_705_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_fst_702_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_snd_703_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
v_a_680_ = v___x_708_;
goto v___jp_679_;
}
}
}
else
{
lean_dec(v_a_672_);
struct lean_results_1 _res = {v___y_700_, v___y_701_};
return _res;
}
}
}
}
}
v___jp_679_:
{
lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_681_ = lean_unsigned_to_nat(1u);
v___x_682_ = lean_nat_add(v_a_672_, v___x_681_);
lean_dec(v_a_672_);
v_a_672_ = v___x_682_;
v_b_673_ = v_a_680_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___boxed(lean_object* v_upperBound_770_, lean_object* v_fvars_771_, lean_object* v_a_772_, lean_object* v_b_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
lean_object* v_res_779_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_770_, v_fvars_771_, v_a_772_, v_b_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_);
v_res_779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_779_, 0, _res.v0);
}
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec_ref(v_fvars_771_);
lean_dec(v_upperBound_770_);
return v_res_779_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(lean_object* v___x_782_, lean_object* v_fvars_783_, lean_object* v_type_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
v___x_790_ = lean_array_get_size(v_fvars_783_);
v___x_791_ = lean_unsigned_to_nat(0u);
v___x_792_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0));
v___x_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
lean_ctor_set(v___x_793_, 1, v___x_782_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v___x_790_, v_fvars_783_, v___x_791_, v___x_793_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
lean_object* v_fst_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_806_; 
v_fst_796_ = lean_ctor_get(v___y_794_, 0);
v_isSharedCheck_806_ = !lean_is_exclusive(v___y_794_);
if (v_isSharedCheck_806_ == 0)
{
lean_object* v_unused_807_; 
v_unused_807_ = lean_ctor_get(v___y_794_, 1);
lean_dec(v_unused_807_);
v___x_798_ = v___y_794_;
v_isShared_799_ = v_isSharedCheck_806_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_fst_796_);
lean_dec(v___y_794_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_806_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_800_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_783_, v_type_784_);
v___x_801_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_796_, v___x_800_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 1, v___x_800_);
lean_ctor_set(v___x_798_, 0, v___x_801_);
v___x_803_ = v___x_798_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v___x_800_);
v___x_803_ = v_reuseFailAlloc_805_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
uint8_t v_tag_804_; 
v_tag_804_ = 0;
struct lean_results_1 _res = {v___x_803_, v_tag_804_};
return _res;
}
}
}
else
{
uint8_t v_tag_808_; 
lean_dec_ref(v_type_784_);
v_tag_808_ = 1;
struct lean_results_1 _res = {v___y_794_, v_tag_808_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed(lean_object* v___x_809_, lean_object* v_fvars_810_, lean_object* v_type_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(v___x_809_, v_fvars_810_, v_type_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec_ref(v_fvars_810_);
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(lean_object* v_fn_818_, lean_object* v_maxArgs_x3f_819_, lean_object* v___f_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
lean_object* v___y_827_; lean_object* v___x_832_; 
v___x_832_ = lean_infer_type(v_fn_818_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
if (lean_ptr_tag(v___x_832_) == 0)
{
lean_object* v_a_833_; lean_object* v___x_834_; uint8_t v_transparency_835_; uint8_t v___x_836_; uint8_t v___x_837_; uint8_t v___x_838_; 
v_a_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_a_833_);
lean_dec_ref_known(v___x_832_, 1);
v___x_834_ = l_Lean_Meta_Context_config(v___y_821_);
v_transparency_835_ = lean_ctor_get_uint8(v___x_834_, 9);
lean_dec_ref(v___x_834_);
v___x_836_ = 1;
v___x_837_ = 0;
v___x_838_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_835_, v___x_836_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_833_, v_maxArgs_x3f_819_, v___f_820_, v___x_837_, v___x_837_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
v___x_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_839_, 0, _res.v0);
}
lean_dec_ref(v___y_821_);
v___y_827_ = v___x_839_;
goto v___jp_826_;
}
else
{
lean_object* v_keyedConfig_840_; uint8_t v_trackZetaDelta_841_; lean_object* v_zetaDeltaSet_842_; lean_object* v_lctx_843_; lean_object* v_localInstances_844_; lean_object* v_defEqCtx_x3f_845_; lean_object* v_synthPendingDepth_846_; lean_object* v_customCanUnfoldPredicate_x3f_847_; uint8_t v_univApprox_848_; uint8_t v_inTypeClassResolution_849_; uint8_t v_cacheInferType_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_859_; 
v_keyedConfig_840_ = lean_ctor_get(v___y_821_, 0);
v_trackZetaDelta_841_ = lean_ctor_get_uint8(v___y_821_, sizeof(void*)*7);
v_zetaDeltaSet_842_ = lean_ctor_get(v___y_821_, 1);
v_lctx_843_ = lean_ctor_get(v___y_821_, 2);
v_localInstances_844_ = lean_ctor_get(v___y_821_, 3);
v_defEqCtx_x3f_845_ = lean_ctor_get(v___y_821_, 4);
v_synthPendingDepth_846_ = lean_ctor_get(v___y_821_, 5);
v_customCanUnfoldPredicate_x3f_847_ = lean_ctor_get(v___y_821_, 6);
v_univApprox_848_ = lean_ctor_get_uint8(v___y_821_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_849_ = lean_ctor_get_uint8(v___y_821_, sizeof(void*)*7 + 2);
v_cacheInferType_850_ = lean_ctor_get_uint8(v___y_821_, sizeof(void*)*7 + 3);
v_isSharedCheck_859_ = !lean_is_exclusive(v___y_821_);
if (v_isSharedCheck_859_ == 0)
{
v___x_852_ = v___y_821_;
v_isShared_853_ = v_isSharedCheck_859_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_847_);
lean_inc(v_synthPendingDepth_846_);
lean_inc(v_defEqCtx_x3f_845_);
lean_inc(v_localInstances_844_);
lean_inc(v_lctx_843_);
lean_inc(v_zetaDeltaSet_842_);
lean_inc(v_keyedConfig_840_);
lean_dec(v___y_821_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_859_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_854_; lean_object* v___x_856_; 
v___x_854_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_836_, v_keyedConfig_840_);
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 0, v___x_854_);
v___x_856_ = v___x_852_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v___x_854_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_zetaDeltaSet_842_);
lean_ctor_set(v_reuseFailAlloc_858_, 2, v_lctx_843_);
lean_ctor_set(v_reuseFailAlloc_858_, 3, v_localInstances_844_);
lean_ctor_set(v_reuseFailAlloc_858_, 4, v_defEqCtx_x3f_845_);
lean_ctor_set(v_reuseFailAlloc_858_, 5, v_synthPendingDepth_846_);
lean_ctor_set(v_reuseFailAlloc_858_, 6, v_customCanUnfoldPredicate_x3f_847_);
lean_ctor_set_uint8(v_reuseFailAlloc_858_, sizeof(void*)*7, v_trackZetaDelta_841_);
lean_ctor_set_uint8(v_reuseFailAlloc_858_, sizeof(void*)*7 + 1, v_univApprox_848_);
lean_ctor_set_uint8(v_reuseFailAlloc_858_, sizeof(void*)*7 + 2, v_inTypeClassResolution_849_);
lean_ctor_set_uint8(v_reuseFailAlloc_858_, sizeof(void*)*7 + 3, v_cacheInferType_850_);
v___x_856_ = v_reuseFailAlloc_858_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
lean_object* v___x_857_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_833_, v_maxArgs_x3f_819_, v___f_820_, v___x_837_, v___x_837_, v___x_856_, v___y_822_, v___y_823_, v___y_824_);
v___x_857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_857_, 0, _res.v0);
}
lean_dec_ref(v___x_856_);
v___y_827_ = v___x_857_;
goto v___jp_826_;
}
}
}
}
else
{
lean_object* v_a_860_; uint8_t v_tag_861_; 
lean_dec_ref(v___y_821_);
lean_dec_ref(v___f_820_);
lean_dec(v_maxArgs_x3f_819_);
v_a_860_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_a_860_);
lean_dec_ref_known(v___x_832_, 1);
v_tag_861_ = 1;
struct lean_results_1 _res = {v_a_860_, v_tag_861_};
return _res;
}
v___jp_826_:
{
if (lean_ptr_tag(v___y_827_) == 0)
{
lean_object* v_a_828_; uint8_t v_tag_829_; 
v_a_828_ = lean_ctor_get(v___y_827_, 0);
lean_inc(v_a_828_);
lean_dec_ref_known(v___y_827_, 1);
v_tag_829_ = 0;
struct lean_results_1 _res = {v_a_828_, v_tag_829_};
return _res;
}
else
{
lean_object* v_a_830_; uint8_t v_tag_831_; 
v_a_830_ = lean_ctor_get(v___y_827_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v___y_827_, 1);
v_tag_831_ = 1;
struct lean_results_1 _res = {v_a_830_, v_tag_831_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed(lean_object* v_fn_862_, lean_object* v_maxArgs_x3f_863_, lean_object* v___f_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_862_, v_maxArgs_x3f_863_, v___f_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(lean_object* v_x_871_, lean_object* v_x_872_, lean_object* v_x_873_, lean_object* v_x_874_){
_start:
{
lean_object* v_ks_875_; lean_object* v_vs_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_900_; 
v_ks_875_ = lean_ctor_get(v_x_871_, 0);
v_vs_876_ = lean_ctor_get(v_x_871_, 1);
v_isSharedCheck_900_ = !lean_is_exclusive(v_x_871_);
if (v_isSharedCheck_900_ == 0)
{
v___x_878_ = v_x_871_;
v_isShared_879_ = v_isSharedCheck_900_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_vs_876_);
lean_inc(v_ks_875_);
lean_dec(v_x_871_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_900_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_880_ = lean_array_get_size(v_ks_875_);
v___x_881_ = lean_nat_dec_lt(v_x_872_, v___x_880_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
lean_dec(v_x_872_);
v___x_882_ = lean_array_push(v_ks_875_, v_x_873_);
v___x_883_ = lean_array_push(v_vs_876_, v_x_874_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 1, v___x_883_);
lean_ctor_set(v___x_878_, 0, v___x_882_);
v___x_885_ = v___x_878_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v___x_883_);
v___x_885_ = v_reuseFailAlloc_886_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
return v___x_885_;
}
}
else
{
lean_object* v_k_x27_887_; uint8_t v___x_888_; 
v_k_x27_887_ = lean_array_fget_borrowed(v_ks_875_, v_x_872_);
v___x_888_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_873_, v_k_x27_887_);
if (v___x_888_ == 0)
{
lean_object* v___x_890_; 
if (v_isShared_879_ == 0)
{
v___x_890_ = v___x_878_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v_ks_875_);
lean_ctor_set(v_reuseFailAlloc_894_, 1, v_vs_876_);
v___x_890_ = v_reuseFailAlloc_894_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = lean_unsigned_to_nat(1u);
v___x_892_ = lean_nat_add(v_x_872_, v___x_891_);
lean_dec(v_x_872_);
v_x_871_ = v___x_890_;
v_x_872_ = v___x_892_;
goto _start;
}
}
else
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_898_; 
v___x_895_ = lean_array_fset(v_ks_875_, v_x_872_, v_x_873_);
v___x_896_ = lean_array_fset(v_vs_876_, v_x_872_, v_x_874_);
lean_dec(v_x_872_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 1, v___x_896_);
lean_ctor_set(v___x_878_, 0, v___x_895_);
v___x_898_ = v___x_878_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_895_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v___x_896_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(lean_object* v_n_901_, lean_object* v_k_902_, lean_object* v_v_903_){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_n_901_, v___x_904_, v_k_902_, v_v_903_);
return v___x_905_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0(void){
_start:
{
lean_object* v___x_906_; 
v___x_906_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(lean_object* v_x_907_, size_t v_x_908_, size_t v_x_909_, lean_object* v_x_910_, lean_object* v_x_911_){
_start:
{
if (lean_ptr_tag(v_x_907_) == 0)
{
lean_object* v_es_912_; size_t v___x_913_; size_t v___x_914_; lean_object* v_j_915_; lean_object* v___x_916_; uint8_t v___x_917_; 
v_es_912_ = lean_ctor_get(v_x_907_, 0);
v___x_913_ = ((size_t)31ULL);
v___x_914_ = lean_usize_land(v_x_908_, v___x_913_);
v_j_915_ = lean_usize_to_nat(v___x_914_);
v___x_916_ = lean_array_get_size(v_es_912_);
v___x_917_ = lean_nat_dec_lt(v_j_915_, v___x_916_);
if (v___x_917_ == 0)
{
lean_dec(v_j_915_);
lean_dec(v_x_911_);
lean_dec_ref(v_x_910_);
return v_x_907_;
}
else
{
lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_957_; 
lean_inc_ref(v_es_912_);
v_isSharedCheck_957_ = !lean_is_exclusive(v_x_907_);
if (v_isSharedCheck_957_ == 0)
{
lean_object* v_unused_958_; 
v_unused_958_ = lean_ctor_get(v_x_907_, 0);
lean_dec(v_unused_958_);
v___x_919_ = v_x_907_;
v_isShared_920_ = v_isSharedCheck_957_;
goto v_resetjp_918_;
}
else
{
lean_dec(v_x_907_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_957_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_xs_921_; lean_object* v_v_922_; lean_object* v___x_923_; lean_object* v_xs_x27_924_; lean_object* v___y_926_; 
v_xs_921_ = lean_ensure_exclusive_array(v_es_912_);
v_v_922_ = lean_array_fget_borrowed(v_xs_921_, v_j_915_);
v___x_923_ = lean_box(0);
v_xs_x27_924_ = lean_array_fset_exclusive_no_dec(v_xs_921_, v_j_915_, v___x_923_);
switch(lean_obj_tag(v_v_922_))
{
case 0:
{
lean_object* v_key_931_; lean_object* v_val_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_942_; 
v_key_931_ = lean_ctor_get(v_v_922_, 0);
v_val_932_ = lean_ctor_get(v_v_922_, 1);
v_isSharedCheck_942_ = !lean_is_exclusive(v_v_922_);
if (v_isSharedCheck_942_ == 0)
{
v___x_934_ = v_v_922_;
v_isShared_935_ = v_isSharedCheck_942_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_val_932_);
lean_inc(v_key_931_);
lean_dec(v_v_922_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_942_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
uint8_t v___x_936_; 
v___x_936_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_910_, v_key_931_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; 
lean_del_object(v___x_934_);
v___x_937_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_931_, v_val_932_, v_x_910_, v_x_911_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
v___y_926_ = v___x_938_;
goto v___jp_925_;
}
else
{
lean_object* v___x_940_; 
lean_dec(v_val_932_);
lean_dec(v_key_931_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v_x_911_);
lean_ctor_set(v___x_934_, 0, v_x_910_);
v___x_940_ = v___x_934_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_x_910_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_x_911_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
v___y_926_ = v___x_940_;
goto v___jp_925_;
}
}
}
}
case 1:
{
lean_object* v_node_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_955_; 
v_node_943_ = lean_ctor_get(v_v_922_, 0);
v_isSharedCheck_955_ = !lean_is_exclusive(v_v_922_);
if (v_isSharedCheck_955_ == 0)
{
v___x_945_ = v_v_922_;
v_isShared_946_ = v_isSharedCheck_955_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_node_943_);
lean_dec(v_v_922_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_955_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
size_t v___x_947_; size_t v___x_948_; size_t v___x_949_; size_t v___x_950_; lean_object* v___x_951_; lean_object* v___x_953_; 
v___x_947_ = ((size_t)5ULL);
v___x_948_ = lean_usize_shift_right(v_x_908_, v___x_947_);
v___x_949_ = ((size_t)1ULL);
v___x_950_ = lean_usize_add(v_x_909_, v___x_949_);
v___x_951_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_node_943_, v___x_948_, v___x_950_, v_x_910_, v_x_911_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 0, v___x_951_);
v___x_953_ = v___x_945_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v___x_951_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
v___y_926_ = v___x_953_;
goto v___jp_925_;
}
}
}
case 2:
{
lean_object* v___x_956_; 
v___x_956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_956_, 0, v_x_910_);
lean_ctor_set(v___x_956_, 1, v_x_911_);
v___y_926_ = v___x_956_;
goto v___jp_925_;
}
default: LEAN_UNREACHABLE();
}
v___jp_925_:
{
lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_927_ = lean_array_fset(v_xs_x27_924_, v_j_915_, v___y_926_);
lean_dec(v_j_915_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 0, v___x_927_);
v___x_929_ = v___x_919_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
}
}
}
else
{
lean_object* v_ks_959_; lean_object* v_vs_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_978_; 
v_ks_959_ = lean_ctor_get(v_x_907_, 0);
v_vs_960_ = lean_ctor_get(v_x_907_, 1);
v_isSharedCheck_978_ = !lean_is_exclusive(v_x_907_);
if (v_isSharedCheck_978_ == 0)
{
v___x_962_ = v_x_907_;
v_isShared_963_ = v_isSharedCheck_978_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_vs_960_);
lean_inc(v_ks_959_);
lean_dec(v_x_907_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_978_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_965_; 
if (v_isShared_963_ == 0)
{
v___x_965_ = v___x_962_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_ks_959_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_vs_960_);
v___x_965_ = v_reuseFailAlloc_977_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v_newNode_966_; size_t v___x_967_; uint8_t v___x_968_; 
v_newNode_966_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v___x_965_, v_x_910_, v_x_911_);
v___x_967_ = ((size_t)7ULL);
v___x_968_ = lean_usize_dec_le(v___x_967_, v_x_909_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_969_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_966_);
v___x_970_ = lean_unsigned_to_nat(4u);
v___x_971_ = lean_nat_dec_lt(v___x_969_, v___x_970_);
lean_dec(v___x_969_);
if (v___x_971_ == 0)
{
lean_object* v_ks_972_; lean_object* v_vs_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v_ks_972_ = lean_ctor_get(v_newNode_966_, 0);
lean_inc_ref(v_ks_972_);
v_vs_973_ = lean_ctor_get(v_newNode_966_, 1);
lean_inc_ref(v_vs_973_);
lean_dec_ref(v_newNode_966_);
v___x_974_ = lean_unsigned_to_nat(0u);
v___x_975_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_976_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_x_909_, v_ks_972_, v_vs_973_, v___x_974_, v___x_975_);
lean_dec_ref(v_vs_973_);
lean_dec_ref(v_ks_972_);
return v___x_976_;
}
else
{
return v_newNode_966_;
}
}
else
{
return v_newNode_966_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(size_t v_depth_979_, lean_object* v_keys_980_, lean_object* v_vals_981_, lean_object* v_i_982_, lean_object* v_entries_983_){
_start:
{
lean_object* v___x_984_; uint8_t v___x_985_; 
v___x_984_ = lean_array_get_size(v_keys_980_);
v___x_985_ = lean_nat_dec_lt(v_i_982_, v___x_984_);
if (v___x_985_ == 0)
{
lean_dec(v_i_982_);
return v_entries_983_;
}
else
{
lean_object* v_k_986_; lean_object* v_v_987_; uint64_t v___x_988_; size_t v_h_989_; size_t v___x_990_; lean_object* v___x_991_; size_t v___x_992_; size_t v___x_993_; size_t v___x_994_; size_t v_h_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v_k_986_ = lean_array_fget_borrowed(v_keys_980_, v_i_982_);
v_v_987_ = lean_array_fget_borrowed(v_vals_981_, v_i_982_);
v___x_988_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_k_986_);
v_h_989_ = lean_uint64_to_usize(v___x_988_);
v___x_990_ = ((size_t)5ULL);
v___x_991_ = lean_unsigned_to_nat(1u);
v___x_992_ = ((size_t)1ULL);
v___x_993_ = lean_usize_sub(v_depth_979_, v___x_992_);
v___x_994_ = lean_usize_mul(v___x_990_, v___x_993_);
v_h_995_ = lean_usize_shift_right(v_h_989_, v___x_994_);
v___x_996_ = lean_nat_add(v_i_982_, v___x_991_);
lean_dec(v_i_982_);
lean_inc(v_v_987_);
lean_inc(v_k_986_);
v___x_997_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_entries_983_, v_h_995_, v_depth_979_, v_k_986_, v_v_987_);
v_i_982_ = v___x_996_;
v_entries_983_ = v___x_997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg___boxed(lean_object* v_depth_999_, lean_object* v_keys_1000_, lean_object* v_vals_1001_, lean_object* v_i_1002_, lean_object* v_entries_1003_){
_start:
{
size_t v_depth_boxed_1004_; lean_object* v_res_1005_; 
v_depth_boxed_1004_ = lean_unbox_usize(v_depth_999_);
lean_dec(v_depth_999_);
v_res_1005_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_boxed_1004_, v_keys_1000_, v_vals_1001_, v_i_1002_, v_entries_1003_);
lean_dec_ref(v_vals_1001_);
lean_dec_ref(v_keys_1000_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___boxed(lean_object* v_x_1006_, lean_object* v_x_1007_, lean_object* v_x_1008_, lean_object* v_x_1009_, lean_object* v_x_1010_){
_start:
{
size_t v_x_10238__boxed_1011_; size_t v_x_10239__boxed_1012_; lean_object* v_res_1013_; 
v_x_10238__boxed_1011_ = lean_unbox_usize(v_x_1007_);
lean_dec(v_x_1007_);
v_x_10239__boxed_1012_ = lean_unbox_usize(v_x_1008_);
lean_dec(v_x_1008_);
v_res_1013_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1006_, v_x_10238__boxed_1011_, v_x_10239__boxed_1012_, v_x_1009_, v_x_1010_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(lean_object* v_x_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
uint64_t v___x_1017_; size_t v___x_1018_; size_t v___x_1019_; lean_object* v___x_1020_; 
v___x_1017_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1015_);
v___x_1018_ = lean_uint64_to_usize(v___x_1017_);
v___x_1019_ = ((size_t)1ULL);
v___x_1020_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1014_, v___x_1018_, v___x_1019_, v_x_1015_, v_x_1016_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(lean_object* v_keys_1021_, lean_object* v_vals_1022_, lean_object* v_k_1023_, lean_object* v_miss_1024_, size_t v_i_1025_){
_start:
{
size_t v___x_1026_; uint8_t v___x_1027_; 
v___x_1026_ = lean_array_size(v_keys_1021_);
v___x_1027_ = lean_usize_dec_lt(v_i_1025_, v___x_1026_);
if (v___x_1027_ == 0)
{
lean_inc(v_miss_1024_);
return v_miss_1024_;
}
else
{
lean_object* v_key_1028_; uint8_t v___x_1029_; 
v_key_1028_ = lean_array_uget_borrowed(v_keys_1021_, v_i_1025_);
v___x_1029_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_k_1023_, v_key_1028_);
if (v___x_1029_ == 0)
{
size_t v___x_1030_; size_t v___x_1031_; 
v___x_1030_ = ((size_t)1ULL);
v___x_1031_ = lean_usize_add(v_i_1025_, v___x_1030_);
v_i_1025_ = v___x_1031_;
goto _start;
}
else
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_array_uget_borrowed(v_vals_1022_, v_i_1025_);
lean_inc(v___x_1033_);
v___x_1034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
return v___x_1034_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg___boxed(lean_object* v_keys_1035_, lean_object* v_vals_1036_, lean_object* v_k_1037_, lean_object* v_miss_1038_, lean_object* v_i_1039_){
_start:
{
size_t v_i_boxed_1040_; lean_object* v_res_1041_; 
v_i_boxed_1040_ = lean_unbox_usize(v_i_1039_);
lean_dec(v_i_1039_);
v_res_1041_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_1035_, v_vals_1036_, v_k_1037_, v_miss_1038_, v_i_boxed_1040_);
lean_dec(v_miss_1038_);
lean_dec_ref(v_k_1037_);
lean_dec_ref(v_vals_1036_);
lean_dec_ref(v_keys_1035_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(lean_object* v_x_1042_, size_t v_x_1043_, lean_object* v_x_1044_){
_start:
{
if (lean_ptr_tag(v_x_1042_) == 0)
{
lean_object* v_es_1045_; lean_object* v___x_1046_; size_t v___x_1047_; size_t v___x_1048_; lean_object* v_j_1049_; lean_object* v___x_1050_; 
v_es_1045_ = lean_ctor_get(v_x_1042_, 0);
v___x_1046_ = lean_box(2);
v___x_1047_ = ((size_t)31ULL);
v___x_1048_ = lean_usize_land(v_x_1043_, v___x_1047_);
v_j_1049_ = lean_usize_to_nat(v___x_1048_);
v___x_1050_ = lean_array_get_borrowed(v___x_1046_, v_es_1045_, v_j_1049_);
lean_dec(v_j_1049_);
switch(lean_obj_tag(v___x_1050_))
{
case 0:
{
lean_object* v_key_1051_; lean_object* v_val_1052_; uint8_t v___x_1053_; 
v_key_1051_ = lean_ctor_get(v___x_1050_, 0);
v_val_1052_ = lean_ctor_get(v___x_1050_, 1);
v___x_1053_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_1044_, v_key_1051_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_box(0);
return v___x_1054_;
}
else
{
lean_object* v___x_1055_; 
lean_inc(v_val_1052_);
v___x_1055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1055_, 0, v_val_1052_);
return v___x_1055_;
}
}
case 1:
{
lean_object* v_node_1056_; size_t v___x_1057_; size_t v___x_1058_; 
v_node_1056_ = lean_ctor_get(v___x_1050_, 0);
v___x_1057_ = ((size_t)5ULL);
v___x_1058_ = lean_usize_shift_right(v_x_1043_, v___x_1057_);
v_x_1042_ = v_node_1056_;
v_x_1043_ = v___x_1058_;
goto _start;
}
case 2:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_box(0);
return v___x_1060_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1061_; lean_object* v_vs_1062_; lean_object* v___x_1063_; size_t v_i_1064_; lean_object* v___x_1065_; 
v_ks_1061_ = lean_ctor_get(v_x_1042_, 0);
v_vs_1062_ = lean_ctor_get(v_x_1042_, 1);
v___x_1063_ = lean_box(0);
v_i_1064_ = ((size_t)0ULL);
v___x_1065_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_ks_1061_, v_vs_1062_, v_x_1044_, v___x_1063_, v_i_1064_);
return v___x_1065_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg___boxed(lean_object* v_x_1066_, lean_object* v_x_1067_, lean_object* v_x_1068_){
_start:
{
size_t v_x_10422__boxed_1069_; lean_object* v_res_1070_; 
v_x_10422__boxed_1069_ = lean_unbox_usize(v_x_1067_);
lean_dec(v_x_1067_);
v_res_1070_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1066_, v_x_10422__boxed_1069_, v_x_1068_);
lean_dec_ref(v_x_1068_);
lean_dec_ref(v_x_1066_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(lean_object* v_x_1071_, lean_object* v_x_1072_){
_start:
{
uint64_t v___x_1073_; size_t v___x_1074_; lean_object* v___x_1075_; 
v___x_1073_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1072_);
v___x_1074_ = lean_uint64_to_usize(v___x_1073_);
v___x_1075_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1071_, v___x_1074_, v_x_1072_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg___boxed(lean_object* v_x_1076_, lean_object* v_x_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_1076_, v_x_1077_);
lean_dec_ref(v_x_1077_);
lean_dec_ref(v_x_1076_);
return v_res_1078_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1079_; 
v___x_1079_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1079_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0);
v___x_1081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
return v___x_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(lean_object* v_realizeMapRef_1082_, lean_object* v_env_1083_, lean_object* v_env_1084_, lean_object* v_forConst_1085_, lean_object* v_ctx_1086_, lean_object* v_realize_1087_, lean_object* v_opts_1088_, lean_object* v_key_1089_, lean_object* v_inst_1090_, lean_object* v_____r_1091_){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v_fst_1096_; lean_object* v_snd_1097_; lean_object* v___y_1141_; lean_object* v___x_1146_; 
v___x_1093_ = lean_io_promise_new();
v___x_1094_ = lean_st_ref_take(v_realizeMapRef_1082_);
v___x_1146_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1094_, v_inst_1090_);
if (!lean_is_scalar(v___x_1146_))
{
lean_object* v_val_1148_; 
v_val_1148_ = lean_ctor_get(v___x_1146_, 0);
lean_inc(v_val_1148_);
lean_dec_ref_known(v___x_1146_, 1);
v___y_1141_ = v_val_1148_;
goto v___jp_1140_;
}
else
{
lean_object* v___x_1147_; 
v___x_1147_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1);
v___y_1141_ = v___x_1147_;
goto v___jp_1140_;
}
v___jp_1095_:
{
lean_object* v___x_1098_; 
v___x_1098_ = lean_st_ref_put(v_realizeMapRef_1082_, v_snd_1097_);
if (lean_obj_tag(v_fst_1096_) == 1)
{
lean_object* v_val_1099_; lean_object* v___x_1100_; uint8_t v_tag_1101_; 
lean_dec(v___x_1093_);
lean_dec_ref(v_opts_1088_);
lean_dec_ref(v_realize_1087_);
lean_dec_ref(v_ctx_1086_);
lean_dec(v_forConst_1085_);
lean_dec_ref(v_env_1084_);
lean_dec(v_env_1083_);
v_val_1099_ = lean_ctor_get(v_fst_1096_, 0);
lean_inc(v_val_1099_);
lean_dec_ref_known(v_fst_1096_, 1);
v___x_1100_ = lean_task_get_own(v_val_1099_);
v_tag_1101_ = 0;
struct lean_results_1 _res = {v___x_1100_, v_tag_1101_};
return _res;
}
else
{
lean_object* v_base_1102_; lean_object* v_serverBaseExts_1103_; lean_object* v_checked_1104_; lean_object* v_asyncConstsMap_1105_; lean_object* v_asyncCtx_x3f_1106_; lean_object* v_localRealizationCtxMap_1107_; lean_object* v_allRealizations_1108_; uint8_t v_isExporting_1109_; uint8_t v_isRecordingDeps_1110_; lean_object* v_synthCacheRaw_x3f_1111_; lean_object* v_declChangeLog_1112_; lean_object* v_recordingConstGen_1113_; lean_object* v_constAddedGens_1114_; lean_object* v_constGen_1115_; lean_object* v_importRealizationCtx_x3f_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1127_; 
lean_dec(v_fst_1096_);
v_base_1102_ = lean_ctor_get(v_env_1083_, 0);
lean_inc_ref(v_base_1102_);
v_serverBaseExts_1103_ = lean_ctor_get(v_env_1083_, 1);
lean_inc_ref(v_serverBaseExts_1103_);
v_checked_1104_ = lean_ctor_get(v_env_1083_, 2);
lean_inc_ref(v_checked_1104_);
v_asyncConstsMap_1105_ = lean_ctor_get(v_env_1083_, 3);
lean_inc_ref(v_asyncConstsMap_1105_);
v_asyncCtx_x3f_1106_ = lean_ctor_get(v_env_1083_, 4);
lean_inc(v_asyncCtx_x3f_1106_);
v_localRealizationCtxMap_1107_ = lean_ctor_get(v_env_1083_, 6);
lean_inc(v_localRealizationCtxMap_1107_);
v_allRealizations_1108_ = lean_ctor_get(v_env_1083_, 7);
lean_inc_ref(v_allRealizations_1108_);
v_isExporting_1109_ = lean_ctor_get_uint8(v_env_1083_, sizeof(void*)*13);
v_isRecordingDeps_1110_ = lean_ctor_get_uint8(v_env_1083_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_1111_ = lean_ctor_get(v_env_1083_, 8);
lean_inc(v_synthCacheRaw_x3f_1111_);
v_declChangeLog_1112_ = lean_ctor_get(v_env_1083_, 9);
lean_inc_ref(v_declChangeLog_1112_);
v_recordingConstGen_1113_ = lean_ctor_get(v_env_1083_, 10);
lean_inc(v_recordingConstGen_1113_);
v_constAddedGens_1114_ = lean_ctor_get(v_env_1083_, 11);
lean_inc_ref(v_constAddedGens_1114_);
v_constGen_1115_ = lean_ctor_get(v_env_1083_, 12);
lean_inc(v_constGen_1115_);
lean_dec(v_env_1083_);
v_importRealizationCtx_x3f_1116_ = lean_ctor_get(v_env_1084_, 5);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_env_1084_);
if (v_isSharedCheck_1127_ == 0)
{
lean_object* v_unused_1128_; lean_object* v_unused_1129_; lean_object* v_unused_1130_; lean_object* v_unused_1131_; lean_object* v_unused_1132_; lean_object* v_unused_1133_; lean_object* v_unused_1134_; lean_object* v_unused_1135_; lean_object* v_unused_1136_; lean_object* v_unused_1137_; lean_object* v_unused_1138_; lean_object* v_unused_1139_; 
v_unused_1128_ = lean_ctor_get(v_env_1084_, 12);
lean_dec(v_unused_1128_);
v_unused_1129_ = lean_ctor_get(v_env_1084_, 11);
lean_dec(v_unused_1129_);
v_unused_1130_ = lean_ctor_get(v_env_1084_, 10);
lean_dec(v_unused_1130_);
v_unused_1131_ = lean_ctor_get(v_env_1084_, 9);
lean_dec(v_unused_1131_);
v_unused_1132_ = lean_ctor_get(v_env_1084_, 8);
lean_dec(v_unused_1132_);
v_unused_1133_ = lean_ctor_get(v_env_1084_, 7);
lean_dec(v_unused_1133_);
v_unused_1134_ = lean_ctor_get(v_env_1084_, 6);
lean_dec(v_unused_1134_);
v_unused_1135_ = lean_ctor_get(v_env_1084_, 4);
lean_dec(v_unused_1135_);
v_unused_1136_ = lean_ctor_get(v_env_1084_, 3);
lean_dec(v_unused_1136_);
v_unused_1137_ = lean_ctor_get(v_env_1084_, 2);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_env_1084_, 1);
lean_dec(v_unused_1138_);
v_unused_1139_ = lean_ctor_get(v_env_1084_, 0);
lean_dec(v_unused_1139_);
v___x_1118_ = v_env_1084_;
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_importRealizationCtx_x3f_1116_);
lean_dec(v_env_1084_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; lean_object* v___x_1122_; 
v___x_1120_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_forConst_1085_, v_ctx_1086_, v_localRealizationCtxMap_1107_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 12, v_constGen_1115_);
lean_ctor_set(v___x_1118_, 11, v_constAddedGens_1114_);
lean_ctor_set(v___x_1118_, 10, v_recordingConstGen_1113_);
lean_ctor_set(v___x_1118_, 9, v_declChangeLog_1112_);
lean_ctor_set(v___x_1118_, 8, v_synthCacheRaw_x3f_1111_);
lean_ctor_set(v___x_1118_, 7, v_allRealizations_1108_);
lean_ctor_set(v___x_1118_, 6, v___x_1120_);
lean_ctor_set(v___x_1118_, 4, v_asyncCtx_x3f_1106_);
lean_ctor_set(v___x_1118_, 3, v_asyncConstsMap_1105_);
lean_ctor_set(v___x_1118_, 2, v_checked_1104_);
lean_ctor_set(v___x_1118_, 1, v_serverBaseExts_1103_);
lean_ctor_set(v___x_1118_, 0, v_base_1102_);
v___x_1122_ = v___x_1118_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_base_1102_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_serverBaseExts_1103_);
lean_ctor_set(v_reuseFailAlloc_1126_, 2, v_checked_1104_);
lean_ctor_set(v_reuseFailAlloc_1126_, 3, v_asyncConstsMap_1105_);
lean_ctor_set(v_reuseFailAlloc_1126_, 4, v_asyncCtx_x3f_1106_);
lean_ctor_set(v_reuseFailAlloc_1126_, 5, v_importRealizationCtx_x3f_1116_);
lean_ctor_set(v_reuseFailAlloc_1126_, 6, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1126_, 7, v_allRealizations_1108_);
lean_ctor_set(v_reuseFailAlloc_1126_, 8, v_synthCacheRaw_x3f_1111_);
lean_ctor_set(v_reuseFailAlloc_1126_, 9, v_declChangeLog_1112_);
lean_ctor_set(v_reuseFailAlloc_1126_, 10, v_recordingConstGen_1113_);
lean_ctor_set(v_reuseFailAlloc_1126_, 11, v_constAddedGens_1114_);
lean_ctor_set(v_reuseFailAlloc_1126_, 12, v_constGen_1115_);
v___x_1122_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; uint8_t v_tag_1125_; 
lean_ctor_set_uint8(v___x_1122_, sizeof(void*)*13, v_isExporting_1109_);
lean_ctor_set_uint8(v___x_1122_, sizeof(void*)*13 + 1, v_isRecordingDeps_1110_);
v___x_1123_ = lean_apply_3(v_realize_1087_, v___x_1122_, v_opts_1088_, lean_box(0));
lean_inc(v___x_1123_);
v___x_1124_ = lean_io_promise_resolve(v___x_1123_, v___x_1093_);
lean_dec(v___x_1093_);
v_tag_1125_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1125_};
return _res;
}
}
}
}
v___jp_1140_:
{
lean_object* v___x_1142_; 
v___x_1142_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v___y_1141_, v_key_1089_);
if (!lean_is_scalar(v___x_1142_))
{
lean_dec_ref(v___y_1141_);
lean_dec(v_inst_1090_);
lean_dec_ref(v_key_1089_);
v_fst_1096_ = v___x_1142_;
v_snd_1097_ = v___x_1094_;
goto v___jp_1095_;
}
else
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1143_ = l_IO_Promise_result_x21___redArg(v___x_1093_);
v___x_1144_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v___y_1141_, v_key_1089_, v___x_1143_);
v___x_1145_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_inst_1090_, v___x_1144_, v___x_1094_);
v_fst_1096_ = v___x_1142_;
v_snd_1097_ = v___x_1145_;
goto v___jp_1095_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___boxed(lean_object* v_realizeMapRef_1149_, lean_object* v_env_1150_, lean_object* v_env_1151_, lean_object* v_forConst_1152_, lean_object* v_ctx_1153_, lean_object* v_realize_1154_, lean_object* v_opts_1155_, lean_object* v_key_1156_, lean_object* v_inst_1157_, lean_object* v_____r_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v_res_1160_; 
{
struct lean_results_1 _res = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1149_, v_env_1150_, v_env_1151_, v_forConst_1152_, v_ctx_1153_, v_realize_1154_, v_opts_1155_, v_key_1156_, v_inst_1157_, v_____r_1158_);
v_res_1160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1160_, 0, _res.v0);
}
lean_dec(v_realizeMapRef_1149_);
return v_res_1160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(lean_object* v_inst_1167_, lean_object* v_env_1168_, lean_object* v_forConst_1169_, lean_object* v_key_1170_, lean_object* v_realize_1171_){
_start:
{
lean_object* v___x_1173_; lean_object* v_a_1175_; lean_object* v___y_1179_; lean_object* v_ctx_1182_; uint8_t v___x_1196_; 
v___x_1173_ = lean_io_get_num_heartbeats();
v___x_1196_ = l_Lean_Environment_isImportedConst(v_env_1168_, v_forConst_1169_);
if (v___x_1196_ == 0)
{
lean_object* v_localRealizationCtxMap_1197_; lean_object* v___x_1198_; 
v_localRealizationCtxMap_1197_ = lean_ctor_get(v_env_1168_, 6);
v___x_1198_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localRealizationCtxMap_1197_, v_forConst_1169_);
if (!lean_is_scalar(v___x_1198_))
{
lean_object* v_val_1211_; 
v_val_1211_ = lean_ctor_get(v___x_1198_, 0);
lean_inc(v_val_1211_);
lean_dec_ref_known(v___x_1198_, 1);
v_ctx_1182_ = v_val_1211_;
goto v___jp_1181_;
}
else
{
lean_object* v___x_1199_; uint8_t v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; uint8_t v_tag_1210_; 
lean_dec(v___x_1173_);
lean_dec_ref(v_realize_1171_);
lean_dec_ref(v_key_1170_);
lean_dec_ref(v_env_1168_);
v___x_1199_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0));
v___x_1200_ = 1;
v___x_1201_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_inst_1167_, v___x_1200_);
v___x_1202_ = lean_string_append(v___x_1199_, v___x_1201_);
lean_dec_ref(v___x_1201_);
v___x_1203_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1));
v___x_1204_ = lean_string_append(v___x_1202_, v___x_1203_);
v___x_1205_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_forConst_1169_, v___x_1200_);
v___x_1206_ = lean_string_append(v___x_1204_, v___x_1205_);
lean_dec_ref(v___x_1205_);
v___x_1207_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2));
v___x_1208_ = lean_string_append(v___x_1206_, v___x_1207_);
v___x_1209_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1208_);
v_tag_1210_ = 1;
struct lean_results_1 _res = {v___x_1209_, v_tag_1210_};
return _res;
}
}
else
{
lean_object* v_importRealizationCtx_x3f_1212_; 
v_importRealizationCtx_x3f_1212_ = lean_ctor_get(v_env_1168_, 5);
if (!lean_is_scalar(v_importRealizationCtx_x3f_1212_))
{
lean_object* v_val_1215_; 
v_val_1215_ = lean_ctor_get(v_importRealizationCtx_x3f_1212_, 0);
lean_inc(v_val_1215_);
v_ctx_1182_ = v_val_1215_;
goto v___jp_1181_;
}
else
{
lean_object* v___x_1213_; uint8_t v_tag_1214_; 
lean_dec(v___x_1173_);
lean_dec_ref(v_realize_1171_);
lean_dec_ref(v_key_1170_);
lean_dec(v_forConst_1169_);
lean_dec_ref(v_env_1168_);
lean_dec(v_inst_1167_);
v___x_1213_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4));
v_tag_1214_ = 1;
struct lean_results_1 _res = {v___x_1213_, v_tag_1214_};
return _res;
}
}
v___jp_1174_:
{
lean_object* v___x_1176_; uint8_t v_tag_1177_; 
v___x_1176_ = lean_io_set_heartbeats(v___x_1173_);
v_tag_1177_ = 0;
struct lean_results_1 _res = {v_a_1175_, v_tag_1177_};
return _res;
}
v___jp_1178_:
{
lean_object* v_a_1180_; 
v_a_1180_ = lean_ctor_get(v___y_1179_, 0);
lean_inc(v_a_1180_);
lean_dec_ref(v___y_1179_);
v_a_1175_ = v_a_1180_;
goto v___jp_1174_;
}
v___jp_1181_:
{
lean_object* v_env_1183_; lean_object* v_opts_1184_; lean_object* v_realizeMapRef_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v_env_1183_ = lean_ctor_get(v_ctx_1182_, 0);
lean_inc(v_env_1183_);
v_opts_1184_ = lean_ctor_get(v_ctx_1182_, 1);
lean_inc_ref(v_opts_1184_);
v_realizeMapRef_1185_ = lean_ctor_get(v_ctx_1182_, 2);
lean_inc(v_realizeMapRef_1185_);
v___x_1186_ = lean_st_ref_get(v_realizeMapRef_1185_);
v___x_1187_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1186_, v_inst_1167_);
lean_dec(v___x_1186_);
if (lean_obj_tag(v___x_1187_) == 1)
{
lean_object* v_val_1188_; lean_object* v___x_1189_; 
v_val_1188_ = lean_ctor_get(v___x_1187_, 0);
lean_inc(v_val_1188_);
lean_dec_ref_known(v___x_1187_, 1);
v___x_1189_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_val_1188_, v_key_1170_);
lean_dec(v_val_1188_);
if (lean_obj_tag(v___x_1189_) == 1)
{
lean_object* v_val_1190_; lean_object* v___x_1191_; 
lean_dec(v_realizeMapRef_1185_);
lean_dec_ref(v_opts_1184_);
lean_dec(v_env_1183_);
lean_dec_ref(v_ctx_1182_);
lean_dec_ref(v_realize_1171_);
lean_dec_ref(v_key_1170_);
lean_dec(v_forConst_1169_);
lean_dec_ref(v_env_1168_);
lean_dec(v_inst_1167_);
v_val_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_val_1190_);
lean_dec_ref_known(v___x_1189_, 1);
v___x_1191_ = lean_task_get_own(v_val_1190_);
v_a_1175_ = v___x_1191_;
goto v___jp_1174_;
}
else
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1185_, v_env_1183_, v_env_1168_, v_forConst_1169_, v_ctx_1182_, v_realize_1171_, v_opts_1184_, v_key_1170_, v_inst_1167_, v___x_1192_);
v___x_1193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1193_, 0, _res.v0);
}
lean_dec(v_realizeMapRef_1185_);
v___y_1179_ = v___x_1193_;
goto v___jp_1178_;
}
}
else
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
lean_dec(v___x_1187_);
v___x_1194_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1185_, v_env_1183_, v_env_1168_, v_forConst_1169_, v_ctx_1182_, v_realize_1171_, v_opts_1184_, v_key_1170_, v_inst_1167_, v___x_1194_);
v___x_1195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1195_, 0, _res.v0);
}
lean_dec(v_realizeMapRef_1185_);
v___y_1179_ = v___x_1195_;
goto v___jp_1178_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___boxed(lean_object* v_inst_1216_, lean_object* v_env_1217_, lean_object* v_forConst_1218_, lean_object* v_key_1219_, lean_object* v_realize_1220_, lean_object* v_a_1221_){
_start:
{
lean_object* v_res_1222_; 
{
struct lean_results_1 _res = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1216_, v_env_1217_, v_forConst_1218_, v_key_1219_, v_realize_1220_);
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
return v_res_1222_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(lean_object* v_msg_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
lean_object* v___f_1229_; lean_object* v___x_8583__overap_1230_; lean_object* v___x_1231_; 
v___f_1229_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_8583__overap_1230_ = lean_panic_fn_borrowed(v___f_1229_, v_msg_1223_);
lean_inc(v___y_1227_);
lean_inc_ref(v___y_1226_);
lean_inc(v___y_1225_);
lean_inc_ref(v___y_1224_);
v___x_1231_ = lean_apply_5(v___x_8583__overap_1230_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1231_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1231_);
lean_dec_ref(v___x_1231_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg___boxed(lean_object* v_msg_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
lean_object* v_res_1238_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_);
v_res_1238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1238_, 0, _res.v0);
}
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
return v_res_1238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(lean_object* v_realize_1239_, lean_object* v_inst_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v___x_1246_; 
lean_inc(v___y_1244_);
lean_inc_ref(v___y_1243_);
lean_inc(v___y_1242_);
v___x_1246_ = lean_apply_5(v_realize_1239_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, lean_box(0));
if (lean_ptr_tag(v___x_1246_) == 0)
{
lean_object* v_a_1247_; lean_object* v___x_1248_; uint8_t v_tag_1249_; 
v_a_1247_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_a_1247_);
lean_dec_ref_known(v___x_1246_, 1);
v___x_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1248_, 0, v_inst_1240_);
lean_ctor_set(v___x_1248_, 1, v_a_1247_);
v_tag_1249_ = 0;
struct lean_results_1 _res = {v___x_1248_, v_tag_1249_};
return _res;
}
else
{
lean_object* v_a_1250_; uint8_t v_tag_1251_; 
lean_dec(v_inst_1240_);
v_a_1250_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_a_1250_);
lean_dec_ref_known(v___x_1246_, 1);
v_tag_1251_ = 1;
struct lean_results_1 _res = {v_a_1250_, v_tag_1251_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed(lean_object* v_realize_1252_, lean_object* v_inst_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(v_realize_1252_, v_inst_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v___y_1257_);
lean_dec_ref(v___y_1256_);
lean_dec(v___y_1255_);
return v_res_1259_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
v___x_1260_ = l_Lean_Options_empty;
v___x_1261_ = l_Lean_Core_getMaxHeartbeats(v___x_1260_);
return v___x_1261_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1262_ = lean_box(0);
v___x_1263_ = lean_unsigned_to_nat(16u);
v___x_1264_ = lean_mk_array(v___x_1263_, v___x_1262_);
return v___x_1264_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1265_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1);
v___x_1266_ = lean_unsigned_to_nat(0u);
v___x_1267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
lean_ctor_set(v___x_1267_, 1, v___x_1265_);
return v___x_1267_;
}
}
static uint16_t _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_1268_; uint16_t v___x_1269_; 
v___x_1268_ = l_Lean_Options_empty;
v___x_1269_ = l_Lean_OptionFlags_ofOptions(v___x_1268_);
return v___x_1269_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1272_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1273_ = lean_unsigned_to_nat(36u);
v___x_1274_ = lean_unsigned_to_nat(2943u);
v___x_1275_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1276_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1277_ = l_mkPanicMessageWithDecl(v___x_1276_, v___x_1275_, v___x_1274_, v___x_1273_, v___x_1272_);
return v___x_1277_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1278_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1279_ = lean_unsigned_to_nat(48u);
v___x_1280_ = lean_unsigned_to_nat(2934u);
v___x_1281_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1282_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1283_ = l_mkPanicMessageWithDecl(v___x_1282_, v___x_1281_, v___x_1280_, v___x_1279_, v___x_1278_);
return v___x_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(lean_object* v_inst_1284_, lean_object* v_inst_1285_, lean_object* v_forConst_1286_, lean_object* v_key_1287_, lean_object* v_realize_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v___f_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v_env_1297_; uint8_t v___x_1298_; 
lean_inc(v_inst_1285_);
lean_inc_ref(v_realize_1288_);
v___f_1294_ = lean_alloc_closure((void*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1294_, 0, v_realize_1288_);
lean_closure_set(v___f_1294_, 1, v_inst_1285_);
v___x_1295_ = l___private_Lean_Meta_Basic_0__Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_373817412____hygCtx___hyg_12_;
v___x_1296_ = lean_st_ref_get(v_a_1292_);
v_env_1297_ = lean_ctor_get(v___x_1296_, 0);
lean_inc_ref(v_env_1297_);
lean_dec(v___x_1296_);
v___x_1298_ = l_Lean_Environment_areRealizationsEnabledForConst(v_env_1297_, v_forConst_1286_);
if (v___x_1298_ == 0)
{
lean_object* v___x_1299_; 
lean_dec_ref(v_env_1297_);
lean_dec_ref(v___f_1294_);
lean_dec_ref(v_key_1287_);
lean_dec(v_forConst_1286_);
lean_dec(v_inst_1285_);
lean_dec(v_inst_1284_);
lean_inc(v_a_1292_);
lean_inc_ref(v_a_1291_);
lean_inc(v_a_1290_);
lean_inc_ref(v_a_1289_);
v___x_1299_ = lean_apply_5(v_realize_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1299_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1299_);
lean_dec_ref(v___x_1299_);
return _res;
}
else
{
uint8_t v___x_1300_; lean_object* v___x_1301_; lean_object* v_toCold_1302_; lean_object* v_ref_1303_; lean_object* v_fileName_1304_; lean_object* v_fileMap_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; uint16_t v___x_1317_; uint8_t v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___y_1321_; uint8_t v___y_1322_; 
lean_dec_ref(v_realize_1288_);
v___x_1300_ = 0;
v___x_1301_ = lean_io_get_num_heartbeats();
v_toCold_1302_ = lean_ctor_get(v_a_1291_, 0);
v_ref_1303_ = lean_ctor_get(v_a_1291_, 2);
v_fileName_1304_ = lean_ctor_get(v_toCold_1302_, 0);
v_fileMap_1305_ = lean_ctor_get(v_toCold_1302_, 1);
v___x_1306_ = l_Lean_Options_empty;
v___x_1307_ = lean_unsigned_to_nat(1000u);
v___x_1308_ = lean_box(0);
v___x_1309_ = lean_box(0);
v___x_1310_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0);
v___x_1311_ = l_Lean_firstFrontendMacroScope;
v___x_1312_ = lean_box(0);
v___x_1313_ = lean_unsigned_to_nat(0u);
v___x_1314_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2);
lean_inc_ref(v_fileMap_1305_);
lean_inc_ref(v_fileName_1304_);
v___x_1315_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1315_, 0, v_fileName_1304_);
lean_ctor_set(v___x_1315_, 1, v_fileMap_1305_);
lean_ctor_set(v___x_1315_, 2, v___x_1306_);
lean_ctor_set(v___x_1315_, 3, v___x_1307_);
lean_ctor_set(v___x_1315_, 4, v___x_1308_);
lean_ctor_set(v___x_1315_, 5, v___x_1309_);
lean_ctor_set(v___x_1315_, 6, v___x_1301_);
lean_ctor_set(v___x_1315_, 7, v___x_1310_);
lean_ctor_set(v___x_1315_, 8, v___x_1308_);
lean_ctor_set(v___x_1315_, 9, v___x_1311_);
lean_ctor_set(v___x_1315_, 10, v___x_1312_);
lean_ctor_set(v___x_1315_, 11, v___x_1314_);
v___x_1316_ = lean_box(0);
v___x_1317_ = lean_uint16_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3);
v___x_1318_ = 0;
v___x_1319_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1319_, 0, v___x_1315_);
lean_ctor_set(v___x_1319_, 1, v___x_1313_);
lean_ctor_set(v___x_1319_, 2, v___x_1316_);
lean_ctor_set_uint16(v___x_1319_, sizeof(void*)*3, v___x_1317_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*3 + 2, v___x_1300_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*3 + 3, v___x_1318_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*3 + 4, v___x_1300_);
v___x_1320_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_realizeValue_realizeAndReport___boxed), 5, 2);
lean_closure_set(v___x_1320_, 0, v___f_1294_);
lean_closure_set(v___x_1320_, 1, v___x_1319_);
{
struct lean_results_1 _res = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1284_, v_env_1297_, v_forConst_1286_, v_key_1287_, v___x_1320_);
v___y_1321_ = _res.v0;
v___y_1322_ = _res.v1;
}
if (v___y_1322_ == 0)
{
lean_object* v___x_1323_; 
v___x_1323_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v___y_1321_, v___x_1295_);
lean_dec(v___y_1321_);
if (lean_obj_tag(v___x_1323_) == 1)
{
lean_object* v_val_1324_; lean_object* v_res_x3f_1325_; lean_object* v_snap_x3f_1326_; lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v_snap_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; 
v_val_1324_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_val_1324_);
lean_dec_ref_known(v___x_1323_, 1);
v_res_x3f_1325_ = lean_ctor_get(v_val_1324_, 0);
lean_inc_ref(v_res_x3f_1325_);
v_snap_x3f_1326_ = lean_ctor_get(v_val_1324_, 1);
lean_inc(v_snap_x3f_1326_);
lean_dec(v_val_1324_);
if (lean_obj_tag(v_snap_x3f_1326_) == 1)
{
lean_object* v_val_1351_; lean_object* v___x_1352_; 
v_val_1351_ = lean_ctor_get(v_snap_x3f_1326_, 0);
lean_inc(v_val_1351_);
lean_dec_ref_known(v_snap_x3f_1326_, 1);
v___x_1352_ = l_Lean_Syntax_getRange_x3f(v_ref_1303_, v___x_1300_);
if (lean_obj_tag(v___x_1352_) == 1)
{
lean_object* v_val_1353_; lean_object* v_start_1354_; lean_object* v_stop_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v_val_1353_ = lean_ctor_get(v___x_1352_, 0);
lean_inc(v_val_1353_);
lean_dec_ref_known(v___x_1352_, 1);
v_start_1354_ = lean_ctor_get(v_val_1353_, 0);
lean_inc(v_start_1354_);
v_stop_1355_ = lean_ctor_get(v_val_1353_, 1);
lean_inc(v_stop_1355_);
lean_dec(v_val_1353_);
lean_inc_ref_n(v_fileMap_1305_, 2);
v___x_1356_ = l_Lean_FileMap_toPosition(v_fileMap_1305_, v_start_1354_);
lean_dec(v_start_1354_);
v___x_1357_ = l_Lean_FileMap_toPosition(v_fileMap_1305_, v_stop_1355_);
lean_dec(v_stop_1355_);
v___x_1358_ = l___private_Lean_Meta_Basic_0__Lean_Meta_setAllDiagRanges(v_val_1351_, v___x_1356_, v___x_1357_);
v_snap_1342_ = v___x_1358_;
v___y_1343_ = v_a_1289_;
v___y_1344_ = v_a_1290_;
v___y_1345_ = v_a_1291_;
v___y_1346_ = v_a_1292_;
goto v___jp_1341_;
}
else
{
lean_dec(v___x_1352_);
v_snap_1342_ = v_val_1351_;
v___y_1343_ = v_a_1289_;
v___y_1344_ = v_a_1290_;
v___y_1345_ = v_a_1291_;
v___y_1346_ = v_a_1292_;
goto v___jp_1341_;
}
}
else
{
lean_dec(v_snap_x3f_1326_);
v___y_1328_ = v_a_1289_;
v___y_1329_ = v_a_1290_;
v___y_1330_ = v_a_1291_;
v___y_1331_ = v_a_1292_;
goto v___jp_1327_;
}
v___jp_1327_:
{
if (lean_ptr_tag(v_res_x3f_1325_) == 0)
{
lean_object* v_a_1332_; uint8_t v_tag_1333_; 
lean_dec(v_inst_1285_);
v_a_1332_ = lean_ctor_get(v_res_x3f_1325_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v_res_x3f_1325_, 1);
v_tag_1333_ = 1;
struct lean_results_1 _res = {v_a_1332_, v_tag_1333_};
return _res;
}
else
{
lean_object* v_a_1334_; lean_object* v___x_1335_; 
v_a_1334_ = lean_ctor_get(v_res_x3f_1325_, 0);
lean_inc(v_a_1334_);
lean_dec_ref_known(v_res_x3f_1325_, 1);
v___x_1335_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1334_, v_inst_1285_);
lean_dec(v_inst_1285_);
lean_dec(v_a_1334_);
if (!lean_is_scalar(v___x_1335_))
{
lean_object* v_val_1339_; uint8_t v_tag_1340_; 
v_val_1339_ = lean_ctor_get(v___x_1335_, 0);
lean_inc(v_val_1339_);
lean_dec_ref_known(v___x_1335_, 1);
v_tag_1340_ = 0;
struct lean_results_1 _res = {v_val_1339_, v_tag_1340_};
return _res;
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6);
return l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1336_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
}
}
}
v___jp_1341_:
{
lean_object* v___x_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v___x_1347_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_1312_, v_snap_1342_);
{
struct lean_results_1 _res = l_Lean_Core_logSnapshotTask___redArg(v___x_1347_, v___y_1346_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
lean_dec(v___y_1348_);
v___y_1328_ = v___y_1343_;
v___y_1329_ = v___y_1344_;
v___y_1330_ = v___y_1345_;
v___y_1331_ = v___y_1346_;
goto v___jp_1327_;
}
else
{
uint8_t v_tag_1350_; 
lean_dec_ref(v_res_x3f_1325_);
lean_dec(v_inst_1285_);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1350_};
return _res;
}
}
}
else
{
lean_object* v___x_1359_; 
lean_dec(v___x_1323_);
lean_dec(v_inst_1285_);
v___x_1359_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7);
return l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1359_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_);
}
}
else
{
lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; uint8_t v_tag_1366_; 
lean_dec(v_inst_1285_);
v___x_1362_ = lean_io_error_to_string(v___y_1321_);
v___x_1363_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1362_);
v___x_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
lean_inc(v_ref_1303_);
v___x_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1365_, 0, v_ref_1303_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
v_tag_1366_ = 1;
struct lean_results_1 _res = {v___x_1365_, v_tag_1366_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___boxed(lean_object* v_inst_1367_, lean_object* v_inst_1368_, lean_object* v_forConst_1369_, lean_object* v_key_1370_, lean_object* v_realize_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
{
struct lean_results_1 _res = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1367_, v_inst_1368_, v_forConst_1369_, v_key_1370_, v_realize_1371_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_);
v_res_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1377_, 0, _res.v0);
}
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
lean_dec(v_a_1373_);
lean_dec_ref(v_a_1372_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(lean_object* v_keys_1378_, lean_object* v_vals_1379_, lean_object* v_k_1380_, lean_object* v_miss_1381_, size_t v_i_1382_){
_start:
{
size_t v___x_1383_; uint8_t v___x_1384_; 
v___x_1383_ = lean_array_size(v_keys_1378_);
v___x_1384_ = lean_usize_dec_lt(v_i_1382_, v___x_1383_);
if (v___x_1384_ == 0)
{
lean_inc(v_miss_1381_);
return v_miss_1381_;
}
else
{
lean_object* v_key_1385_; uint8_t v___x_1386_; 
v_key_1385_ = lean_array_uget_borrowed(v_keys_1378_, v_i_1382_);
v___x_1386_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_k_1380_, v_key_1385_);
if (v___x_1386_ == 0)
{
size_t v___x_1387_; size_t v___x_1388_; 
v___x_1387_ = ((size_t)1ULL);
v___x_1388_ = lean_usize_add(v_i_1382_, v___x_1387_);
v_i_1382_ = v___x_1388_;
goto _start;
}
else
{
lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1390_ = lean_array_uget_borrowed(v_vals_1379_, v_i_1382_);
lean_inc(v___x_1390_);
v___x_1391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
return v___x_1391_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg___boxed(lean_object* v_keys_1392_, lean_object* v_vals_1393_, lean_object* v_k_1394_, lean_object* v_miss_1395_, lean_object* v_i_1396_){
_start:
{
size_t v_i_boxed_1397_; lean_object* v_res_1398_; 
v_i_boxed_1397_ = lean_unbox_usize(v_i_1396_);
lean_dec(v_i_1396_);
v_res_1398_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_1392_, v_vals_1393_, v_k_1394_, v_miss_1395_, v_i_boxed_1397_);
lean_dec(v_miss_1395_);
lean_dec_ref(v_k_1394_);
lean_dec_ref(v_vals_1393_);
lean_dec_ref(v_keys_1392_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(lean_object* v_x_1399_, size_t v_x_1400_, lean_object* v_x_1401_){
_start:
{
if (lean_ptr_tag(v_x_1399_) == 0)
{
lean_object* v_es_1402_; lean_object* v___x_1403_; size_t v___x_1404_; size_t v___x_1405_; lean_object* v_j_1406_; lean_object* v___x_1407_; 
v_es_1402_ = lean_ctor_get(v_x_1399_, 0);
v___x_1403_ = lean_box(2);
v___x_1404_ = ((size_t)31ULL);
v___x_1405_ = lean_usize_land(v_x_1400_, v___x_1404_);
v_j_1406_ = lean_usize_to_nat(v___x_1405_);
v___x_1407_ = lean_array_get_borrowed(v___x_1403_, v_es_1402_, v_j_1406_);
lean_dec(v_j_1406_);
switch(lean_obj_tag(v___x_1407_))
{
case 0:
{
lean_object* v_key_1408_; lean_object* v_val_1409_; uint8_t v___x_1410_; 
v_key_1408_ = lean_ctor_get(v___x_1407_, 0);
v_val_1409_ = lean_ctor_get(v___x_1407_, 1);
v___x_1410_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1401_, v_key_1408_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1411_; 
v___x_1411_ = lean_box(0);
return v___x_1411_;
}
else
{
lean_object* v___x_1412_; 
lean_inc(v_val_1409_);
v___x_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1412_, 0, v_val_1409_);
return v___x_1412_;
}
}
case 1:
{
lean_object* v_node_1413_; size_t v___x_1414_; size_t v___x_1415_; 
v_node_1413_ = lean_ctor_get(v___x_1407_, 0);
v___x_1414_ = ((size_t)5ULL);
v___x_1415_ = lean_usize_shift_right(v_x_1400_, v___x_1414_);
v_x_1399_ = v_node_1413_;
v_x_1400_ = v___x_1415_;
goto _start;
}
case 2:
{
lean_object* v___x_1417_; 
v___x_1417_ = lean_box(0);
return v___x_1417_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1418_; lean_object* v_vs_1419_; lean_object* v___x_1420_; size_t v_i_1421_; lean_object* v___x_1422_; 
v_ks_1418_ = lean_ctor_get(v_x_1399_, 0);
v_vs_1419_ = lean_ctor_get(v_x_1399_, 1);
v___x_1420_ = lean_box(0);
v_i_1421_ = ((size_t)0ULL);
v___x_1422_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_ks_1418_, v_vs_1419_, v_x_1401_, v___x_1420_, v_i_1421_);
return v___x_1422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg___boxed(lean_object* v_x_1423_, lean_object* v_x_1424_, lean_object* v_x_1425_){
_start:
{
size_t v_x_10977__boxed_1426_; lean_object* v_res_1427_; 
v_x_10977__boxed_1426_ = lean_unbox_usize(v_x_1424_);
lean_dec(v_x_1424_);
v_res_1427_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1423_, v_x_10977__boxed_1426_, v_x_1425_);
lean_dec_ref(v_x_1425_);
lean_dec_ref(v_x_1423_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(lean_object* v_x_1428_, lean_object* v_x_1429_){
_start:
{
uint64_t v_configKey_1430_; lean_object* v_expr_1431_; lean_object* v_nargs_x3f_1432_; uint64_t v___x_1433_; uint64_t v___y_1435_; 
v_configKey_1430_ = lean_ctor_get_uint64(v_x_1429_, sizeof(void*)*2);
v_expr_1431_ = lean_ctor_get(v_x_1429_, 0);
v_nargs_x3f_1432_ = lean_ctor_get(v_x_1429_, 1);
v___x_1433_ = l_Lean_Expr_hash(v_expr_1431_);
if (!lean_is_scalar(v_nargs_x3f_1432_))
{
lean_object* v_val_1441_; uint64_t v___x_1442_; uint64_t v___x_1443_; uint64_t v___x_1444_; 
v_val_1441_ = lean_ctor_get(v_nargs_x3f_1432_, 0);
v___x_1442_ = lean_uint64_of_nat(v_val_1441_);
v___x_1443_ = 13ULL;
v___x_1444_ = lean_uint64_mix_hash(v___x_1442_, v___x_1443_);
v___y_1435_ = v___x_1444_;
goto v___jp_1434_;
}
else
{
uint64_t v___x_1440_; 
v___x_1440_ = 11ULL;
v___y_1435_ = v___x_1440_;
goto v___jp_1434_;
}
v___jp_1434_:
{
uint64_t v___x_1436_; uint64_t v___x_1437_; size_t v___x_1438_; lean_object* v___x_1439_; 
v___x_1436_ = lean_uint64_mix_hash(v___x_1433_, v___y_1435_);
v___x_1437_ = lean_uint64_mix_hash(v_configKey_1430_, v___x_1436_);
v___x_1438_ = lean_uint64_to_usize(v___x_1437_);
v___x_1439_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1428_, v___x_1438_, v_x_1429_);
return v___x_1439_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg___boxed(lean_object* v_x_1445_, lean_object* v_x_1446_){
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1445_, v_x_1446_);
lean_dec_ref(v_x_1446_);
lean_dec_ref(v_x_1445_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(lean_object* v_x_1448_, lean_object* v_x_1449_, lean_object* v_x_1450_, lean_object* v_x_1451_){
_start:
{
lean_object* v_ks_1452_; lean_object* v_vs_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1477_; 
v_ks_1452_ = lean_ctor_get(v_x_1448_, 0);
v_vs_1453_ = lean_ctor_get(v_x_1448_, 1);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_x_1448_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1455_ = v_x_1448_;
v_isShared_1456_ = v_isSharedCheck_1477_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_vs_1453_);
lean_inc(v_ks_1452_);
lean_dec(v_x_1448_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1477_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1457_; uint8_t v___x_1458_; 
v___x_1457_ = lean_array_get_size(v_ks_1452_);
v___x_1458_ = lean_nat_dec_lt(v_x_1449_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
lean_dec(v_x_1449_);
v___x_1459_ = lean_array_push(v_ks_1452_, v_x_1450_);
v___x_1460_ = lean_array_push(v_vs_1453_, v_x_1451_);
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 1, v___x_1460_);
lean_ctor_set(v___x_1455_, 0, v___x_1459_);
v___x_1462_ = v___x_1455_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v___x_1460_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
else
{
lean_object* v_k_x27_1464_; uint8_t v___x_1465_; 
v_k_x27_1464_ = lean_array_fget_borrowed(v_ks_1452_, v_x_1449_);
v___x_1465_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1450_, v_k_x27_1464_);
if (v___x_1465_ == 0)
{
lean_object* v___x_1467_; 
if (v_isShared_1456_ == 0)
{
v___x_1467_ = v___x_1455_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_ks_1452_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_vs_1453_);
v___x_1467_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___x_1468_ = lean_unsigned_to_nat(1u);
v___x_1469_ = lean_nat_add(v_x_1449_, v___x_1468_);
lean_dec(v_x_1449_);
v_x_1448_ = v___x_1467_;
v_x_1449_ = v___x_1469_;
goto _start;
}
}
else
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1475_; 
v___x_1472_ = lean_array_fset(v_ks_1452_, v_x_1449_, v_x_1450_);
v___x_1473_ = lean_array_fset(v_vs_1453_, v_x_1449_, v_x_1451_);
lean_dec(v_x_1449_);
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 1, v___x_1473_);
lean_ctor_set(v___x_1455_, 0, v___x_1472_);
v___x_1475_ = v___x_1455_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1472_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v___x_1473_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(lean_object* v_n_1478_, lean_object* v_k_1479_, lean_object* v_v_1480_){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1481_ = lean_unsigned_to_nat(0u);
v___x_1482_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_n_1478_, v___x_1481_, v_k_1479_, v_v_1480_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(lean_object* v_x_1483_, size_t v_x_1484_, size_t v_x_1485_, lean_object* v_x_1486_, lean_object* v_x_1487_){
_start:
{
if (lean_ptr_tag(v_x_1483_) == 0)
{
lean_object* v_es_1488_; size_t v___x_1489_; size_t v___x_1490_; lean_object* v_j_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; 
v_es_1488_ = lean_ctor_get(v_x_1483_, 0);
v___x_1489_ = ((size_t)31ULL);
v___x_1490_ = lean_usize_land(v_x_1484_, v___x_1489_);
v_j_1491_ = lean_usize_to_nat(v___x_1490_);
v___x_1492_ = lean_array_get_size(v_es_1488_);
v___x_1493_ = lean_nat_dec_lt(v_j_1491_, v___x_1492_);
if (v___x_1493_ == 0)
{
lean_dec(v_j_1491_);
lean_dec(v_x_1487_);
lean_dec_ref(v_x_1486_);
return v_x_1483_;
}
else
{
lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1533_; 
lean_inc_ref(v_es_1488_);
v_isSharedCheck_1533_ = !lean_is_exclusive(v_x_1483_);
if (v_isSharedCheck_1533_ == 0)
{
lean_object* v_unused_1534_; 
v_unused_1534_ = lean_ctor_get(v_x_1483_, 0);
lean_dec(v_unused_1534_);
v___x_1495_ = v_x_1483_;
v_isShared_1496_ = v_isSharedCheck_1533_;
goto v_resetjp_1494_;
}
else
{
lean_dec(v_x_1483_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1533_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v_xs_1497_; lean_object* v_v_1498_; lean_object* v___x_1499_; lean_object* v_xs_x27_1500_; lean_object* v___y_1502_; 
v_xs_1497_ = lean_ensure_exclusive_array(v_es_1488_);
v_v_1498_ = lean_array_fget_borrowed(v_xs_1497_, v_j_1491_);
v___x_1499_ = lean_box(0);
v_xs_x27_1500_ = lean_array_fset_exclusive_no_dec(v_xs_1497_, v_j_1491_, v___x_1499_);
switch(lean_obj_tag(v_v_1498_))
{
case 0:
{
lean_object* v_key_1507_; lean_object* v_val_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1518_; 
v_key_1507_ = lean_ctor_get(v_v_1498_, 0);
v_val_1508_ = lean_ctor_get(v_v_1498_, 1);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_v_1498_);
if (v_isSharedCheck_1518_ == 0)
{
v___x_1510_ = v_v_1498_;
v_isShared_1511_ = v_isSharedCheck_1518_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_val_1508_);
lean_inc(v_key_1507_);
lean_dec(v_v_1498_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1518_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
uint8_t v___x_1512_; 
v___x_1512_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1486_, v_key_1507_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
lean_del_object(v___x_1510_);
v___x_1513_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1507_, v_val_1508_, v_x_1486_, v_x_1487_);
v___x_1514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1513_);
v___y_1502_ = v___x_1514_;
goto v___jp_1501_;
}
else
{
lean_object* v___x_1516_; 
lean_dec(v_val_1508_);
lean_dec(v_key_1507_);
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 1, v_x_1487_);
lean_ctor_set(v___x_1510_, 0, v_x_1486_);
v___x_1516_ = v___x_1510_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v_x_1486_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_x_1487_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
v___y_1502_ = v___x_1516_;
goto v___jp_1501_;
}
}
}
}
case 1:
{
lean_object* v_node_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1531_; 
v_node_1519_ = lean_ctor_get(v_v_1498_, 0);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_v_1498_);
if (v_isSharedCheck_1531_ == 0)
{
v___x_1521_ = v_v_1498_;
v_isShared_1522_ = v_isSharedCheck_1531_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_node_1519_);
lean_dec(v_v_1498_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1531_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
size_t v___x_1523_; size_t v___x_1524_; size_t v___x_1525_; size_t v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1529_; 
v___x_1523_ = ((size_t)5ULL);
v___x_1524_ = lean_usize_shift_right(v_x_1484_, v___x_1523_);
v___x_1525_ = ((size_t)1ULL);
v___x_1526_ = lean_usize_add(v_x_1485_, v___x_1525_);
v___x_1527_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_node_1519_, v___x_1524_, v___x_1526_, v_x_1486_, v_x_1487_);
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 0, v___x_1527_);
v___x_1529_ = v___x_1521_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1527_);
v___x_1529_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
v___y_1502_ = v___x_1529_;
goto v___jp_1501_;
}
}
}
case 2:
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1532_, 0, v_x_1486_);
lean_ctor_set(v___x_1532_, 1, v_x_1487_);
v___y_1502_ = v___x_1532_;
goto v___jp_1501_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1501_:
{
lean_object* v___x_1503_; lean_object* v___x_1505_; 
v___x_1503_ = lean_array_fset(v_xs_x27_1500_, v_j_1491_, v___y_1502_);
lean_dec(v_j_1491_);
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 0, v___x_1503_);
v___x_1505_ = v___x_1495_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v___x_1503_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
}
else
{
lean_object* v_ks_1535_; lean_object* v_vs_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1554_; 
v_ks_1535_ = lean_ctor_get(v_x_1483_, 0);
v_vs_1536_ = lean_ctor_get(v_x_1483_, 1);
v_isSharedCheck_1554_ = !lean_is_exclusive(v_x_1483_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1538_ = v_x_1483_;
v_isShared_1539_ = v_isSharedCheck_1554_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_vs_1536_);
lean_inc(v_ks_1535_);
lean_dec(v_x_1483_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1554_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1541_; 
if (v_isShared_1539_ == 0)
{
v___x_1541_ = v___x_1538_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_ks_1535_);
lean_ctor_set(v_reuseFailAlloc_1553_, 1, v_vs_1536_);
v___x_1541_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
lean_object* v_newNode_1542_; size_t v___x_1543_; uint8_t v___x_1544_; 
v_newNode_1542_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v___x_1541_, v_x_1486_, v_x_1487_);
v___x_1543_ = ((size_t)7ULL);
v___x_1544_ = lean_usize_dec_le(v___x_1543_, v_x_1485_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; 
v___x_1545_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1542_);
v___x_1546_ = lean_unsigned_to_nat(4u);
v___x_1547_ = lean_nat_dec_lt(v___x_1545_, v___x_1546_);
lean_dec(v___x_1545_);
if (v___x_1547_ == 0)
{
lean_object* v_ks_1548_; lean_object* v_vs_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v_ks_1548_ = lean_ctor_get(v_newNode_1542_, 0);
lean_inc_ref(v_ks_1548_);
v_vs_1549_ = lean_ctor_get(v_newNode_1542_, 1);
lean_inc_ref(v_vs_1549_);
lean_dec_ref(v_newNode_1542_);
v___x_1550_ = lean_unsigned_to_nat(0u);
v___x_1551_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1552_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_x_1485_, v_ks_1548_, v_vs_1549_, v___x_1550_, v___x_1551_);
lean_dec_ref(v_vs_1549_);
lean_dec_ref(v_ks_1548_);
return v___x_1552_;
}
else
{
return v_newNode_1542_;
}
}
else
{
return v_newNode_1542_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(size_t v_depth_1555_, lean_object* v_keys_1556_, lean_object* v_vals_1557_, lean_object* v_i_1558_, lean_object* v_entries_1559_){
_start:
{
lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1560_ = lean_array_get_size(v_keys_1556_);
v___x_1561_ = lean_nat_dec_lt(v_i_1558_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_dec(v_i_1558_);
return v_entries_1559_;
}
else
{
lean_object* v_k_1562_; uint64_t v_configKey_1563_; lean_object* v_expr_1564_; lean_object* v_nargs_x3f_1565_; lean_object* v_v_1566_; uint64_t v___x_1567_; uint64_t v___y_1569_; 
v_k_1562_ = lean_array_fget_borrowed(v_keys_1556_, v_i_1558_);
v_configKey_1563_ = lean_ctor_get_uint64(v_k_1562_, sizeof(void*)*2);
v_expr_1564_ = lean_ctor_get(v_k_1562_, 0);
v_nargs_x3f_1565_ = lean_ctor_get(v_k_1562_, 1);
v_v_1566_ = lean_array_fget_borrowed(v_vals_1557_, v_i_1558_);
v___x_1567_ = l_Lean_Expr_hash(v_expr_1564_);
if (!lean_is_scalar(v_nargs_x3f_1565_))
{
lean_object* v_val_1583_; uint64_t v___x_1584_; uint64_t v___x_1585_; uint64_t v___x_1586_; 
v_val_1583_ = lean_ctor_get(v_nargs_x3f_1565_, 0);
v___x_1584_ = lean_uint64_of_nat(v_val_1583_);
v___x_1585_ = 13ULL;
v___x_1586_ = lean_uint64_mix_hash(v___x_1584_, v___x_1585_);
v___y_1569_ = v___x_1586_;
goto v___jp_1568_;
}
else
{
uint64_t v___x_1582_; 
v___x_1582_ = 11ULL;
v___y_1569_ = v___x_1582_;
goto v___jp_1568_;
}
v___jp_1568_:
{
uint64_t v___x_1570_; uint64_t v___x_1571_; size_t v_h_1572_; size_t v___x_1573_; lean_object* v___x_1574_; size_t v___x_1575_; size_t v___x_1576_; size_t v___x_1577_; size_t v_h_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1570_ = lean_uint64_mix_hash(v___x_1567_, v___y_1569_);
v___x_1571_ = lean_uint64_mix_hash(v_configKey_1563_, v___x_1570_);
v_h_1572_ = lean_uint64_to_usize(v___x_1571_);
v___x_1573_ = ((size_t)5ULL);
v___x_1574_ = lean_unsigned_to_nat(1u);
v___x_1575_ = ((size_t)1ULL);
v___x_1576_ = lean_usize_sub(v_depth_1555_, v___x_1575_);
v___x_1577_ = lean_usize_mul(v___x_1573_, v___x_1576_);
v_h_1578_ = lean_usize_shift_right(v_h_1572_, v___x_1577_);
v___x_1579_ = lean_nat_add(v_i_1558_, v___x_1574_);
lean_dec(v_i_1558_);
lean_inc(v_v_1566_);
lean_inc(v_k_1562_);
v___x_1580_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_entries_1559_, v_h_1578_, v_depth_1555_, v_k_1562_, v_v_1566_);
v_i_1558_ = v___x_1579_;
v_entries_1559_ = v___x_1580_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_depth_1587_, lean_object* v_keys_1588_, lean_object* v_vals_1589_, lean_object* v_i_1590_, lean_object* v_entries_1591_){
_start:
{
size_t v_depth_boxed_1592_; lean_object* v_res_1593_; 
v_depth_boxed_1592_ = lean_unbox_usize(v_depth_1587_);
lean_dec(v_depth_1587_);
v_res_1593_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_boxed_1592_, v_keys_1588_, v_vals_1589_, v_i_1590_, v_entries_1591_);
lean_dec_ref(v_vals_1589_);
lean_dec_ref(v_keys_1588_);
return v_res_1593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg___boxed(lean_object* v_x_1594_, lean_object* v_x_1595_, lean_object* v_x_1596_, lean_object* v_x_1597_, lean_object* v_x_1598_){
_start:
{
size_t v_x_11147__boxed_1599_; size_t v_x_11148__boxed_1600_; lean_object* v_res_1601_; 
v_x_11147__boxed_1599_ = lean_unbox_usize(v_x_1595_);
lean_dec(v_x_1595_);
v_x_11148__boxed_1600_ = lean_unbox_usize(v_x_1596_);
lean_dec(v_x_1596_);
v_res_1601_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1594_, v_x_11147__boxed_1599_, v_x_11148__boxed_1600_, v_x_1597_, v_x_1598_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(lean_object* v_x_1602_, lean_object* v_x_1603_, lean_object* v_x_1604_){
_start:
{
uint64_t v_configKey_1605_; lean_object* v_expr_1606_; lean_object* v_nargs_x3f_1607_; uint64_t v___x_1608_; uint64_t v___y_1610_; 
v_configKey_1605_ = lean_ctor_get_uint64(v_x_1603_, sizeof(void*)*2);
v_expr_1606_ = lean_ctor_get(v_x_1603_, 0);
v_nargs_x3f_1607_ = lean_ctor_get(v_x_1603_, 1);
v___x_1608_ = l_Lean_Expr_hash(v_expr_1606_);
if (!lean_is_scalar(v_nargs_x3f_1607_))
{
lean_object* v_val_1617_; uint64_t v___x_1618_; uint64_t v___x_1619_; uint64_t v___x_1620_; 
v_val_1617_ = lean_ctor_get(v_nargs_x3f_1607_, 0);
v___x_1618_ = lean_uint64_of_nat(v_val_1617_);
v___x_1619_ = 13ULL;
v___x_1620_ = lean_uint64_mix_hash(v___x_1618_, v___x_1619_);
v___y_1610_ = v___x_1620_;
goto v___jp_1609_;
}
else
{
uint64_t v___x_1616_; 
v___x_1616_ = 11ULL;
v___y_1610_ = v___x_1616_;
goto v___jp_1609_;
}
v___jp_1609_:
{
uint64_t v___x_1611_; uint64_t v___x_1612_; size_t v___x_1613_; size_t v___x_1614_; lean_object* v___x_1615_; 
v___x_1611_ = lean_uint64_mix_hash(v___x_1608_, v___y_1610_);
v___x_1612_ = lean_uint64_mix_hash(v_configKey_1605_, v___x_1611_);
v___x_1613_ = lean_uint64_to_usize(v___x_1612_);
v___x_1614_ = ((size_t)1ULL);
v___x_1615_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1602_, v___x_1613_, v___x_1614_, v_x_1603_, v_x_1604_);
return v___x_1615_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(lean_object* v_x_1621_){
_start:
{
if (!lean_is_scalar(v_x_1621_))
{
lean_object* v_head_1623_; lean_object* v_tail_1624_; uint8_t v___x_1625_; 
v_head_1623_ = lean_ctor_get(v_x_1621_, 0);
v_tail_1624_ = lean_ctor_get(v_x_1621_, 1);
v___x_1625_ = l_Lean_Level_hasMVar(v_head_1623_);
if (v___x_1625_ == 0)
{
v_x_1621_ = v_tail_1624_;
goto _start;
}
else
{
return v___x_1625_;
}
}
else
{
uint8_t v___x_1622_; 
v___x_1622_ = 0;
return v___x_1622_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8___boxed(lean_object* v_x_1627_){
_start:
{
uint8_t v_res_1628_; lean_object* v_r_1629_; 
v_res_1628_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_x_1627_);
lean_dec(v_x_1627_);
v_r_1629_ = lean_box(v_res_1628_);
return v_r_1629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(lean_object* v_fn_1632_, lean_object* v_maxArgs_x3f_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_){
_start:
{
lean_object* v___f_1639_; lean_object* v___f_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; 
v___f_1639_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0));
lean_inc_n(v_maxArgs_x3f_1633_, 2);
lean_inc_ref_n(v_fn_1632_, 2);
v___f_1640_ = lean_alloc_closure((void*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed), 8, 3);
lean_closure_set(v___f_1640_, 0, v_fn_1632_);
lean_closure_set(v___f_1640_, 1, v_maxArgs_x3f_1633_);
lean_closure_set(v___f_1640_, 2, v___f_1639_);
v___x_1641_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_));
v___x_1642_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_23_;
{
struct lean_results_1 _res = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_1632_, v_maxArgs_x3f_1633_, v_a_1634_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
if (v___y_1644_ == 0)
{
lean_object* v_finfo_1646_; lean_object* v___y_1647_; lean_object* v___x_1680_; lean_object* v_cache_1681_; lean_object* v_funInfo_1682_; lean_object* v___x_1683_; 
v___x_1680_ = lean_st_ref_get(v_a_1635_);
v_cache_1681_ = lean_ctor_get(v___x_1680_, 1);
lean_inc_ref(v_cache_1681_);
lean_dec(v___x_1680_);
v_funInfo_1682_ = lean_ctor_get(v_cache_1681_, 1);
lean_inc_ref(v_funInfo_1682_);
lean_dec_ref(v_cache_1681_);
v___x_1683_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_funInfo_1682_, v___y_1643_);
lean_dec_ref(v_funInfo_1682_);
if (!lean_is_scalar(v___x_1683_))
{
lean_object* v_val_1694_; uint8_t v_tag_1695_; 
lean_dec(v___y_1643_);
lean_dec_ref(v___f_1640_);
lean_dec(v_maxArgs_x3f_1633_);
lean_dec_ref(v_fn_1632_);
v_val_1694_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_val_1694_);
lean_dec_ref_known(v___x_1683_, 1);
v_tag_1695_ = 0;
struct lean_results_1 _res = {v_val_1694_, v_tag_1695_};
return _res;
}
else
{
if (lean_ptr_tag(v_fn_1632_) == 4)
{
lean_object* v_declName_1684_; lean_object* v_us_1685_; uint8_t v___x_1686_; 
v_declName_1684_ = lean_ctor_get(v_fn_1632_, 0);
v_us_1685_ = lean_ctor_get(v_fn_1632_, 1);
v___x_1686_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_us_1685_);
if (v___x_1686_ == 0)
{
lean_object* v___x_1687_; lean_object* v___y_1688_; uint8_t v___y_1689_; 
lean_inc(v_us_1685_);
lean_inc_n(v_declName_1684_, 2);
lean_dec_ref_known(v_fn_1632_, 2);
v___x_1687_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1687_, 0, v_declName_1684_);
lean_ctor_set(v___x_1687_, 1, v_us_1685_);
lean_ctor_set(v___x_1687_, 2, v_maxArgs_x3f_1633_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v___x_1641_, v___x_1642_, v_declName_1684_, v___x_1687_, v___f_1640_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
v___y_1688_ = _res.v0;
v___y_1689_ = _res.v1;
}
if (v___y_1689_ == 0)
{
v_finfo_1646_ = v___y_1688_;
v___y_1647_ = v_a_1635_;
goto v___jp_1645_;
}
else
{
lean_dec(v___y_1643_);
struct lean_results_1 _res = {v___y_1688_, v___y_1689_};
return _res;
}
}
else
{
lean_object* v___y_1690_; uint8_t v___y_1691_; 
lean_dec_ref(v___f_1640_);
lean_inc_ref(v_a_1634_);
{
struct lean_results_1 _res = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1632_, v_maxArgs_x3f_1633_, v___f_1639_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
if (v___y_1691_ == 0)
{
v_finfo_1646_ = v___y_1690_;
v___y_1647_ = v_a_1635_;
goto v___jp_1645_;
}
else
{
lean_dec(v___y_1643_);
struct lean_results_1 _res = {v___y_1690_, v___y_1691_};
return _res;
}
}
}
else
{
lean_object* v___y_1692_; uint8_t v___y_1693_; 
lean_dec_ref(v___f_1640_);
lean_inc_ref(v_a_1634_);
{
struct lean_results_1 _res = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1632_, v_maxArgs_x3f_1633_, v___f_1639_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
v___y_1692_ = _res.v0;
v___y_1693_ = _res.v1;
}
if (v___y_1693_ == 0)
{
v_finfo_1646_ = v___y_1692_;
v___y_1647_ = v_a_1635_;
goto v___jp_1645_;
}
else
{
lean_dec(v___y_1643_);
struct lean_results_1 _res = {v___y_1692_, v___y_1693_};
return _res;
}
}
}
v___jp_1645_:
{
lean_object* v___x_1648_; lean_object* v_cache_1649_; lean_object* v_mctx_1650_; lean_object* v_zetaDeltaFVarIds_1651_; lean_object* v_postponed_1652_; lean_object* v_diag_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1679_; 
v___x_1648_ = lean_st_ref_take(v___y_1647_);
v_cache_1649_ = lean_ctor_get(v___x_1648_, 1);
v_mctx_1650_ = lean_ctor_get(v___x_1648_, 0);
v_zetaDeltaFVarIds_1651_ = lean_ctor_get(v___x_1648_, 2);
v_postponed_1652_ = lean_ctor_get(v___x_1648_, 3);
v_diag_1653_ = lean_ctor_get(v___x_1648_, 4);
v_isSharedCheck_1679_ = !lean_is_exclusive(v___x_1648_);
if (v_isSharedCheck_1679_ == 0)
{
v___x_1655_ = v___x_1648_;
v_isShared_1656_ = v_isSharedCheck_1679_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_diag_1653_);
lean_inc(v_postponed_1652_);
lean_inc(v_zetaDeltaFVarIds_1651_);
lean_inc(v_cache_1649_);
lean_inc(v_mctx_1650_);
lean_dec(v___x_1648_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1679_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v_inferType_1657_; lean_object* v_funInfo_1658_; lean_object* v_synthInstance_1659_; lean_object* v_whnf_1660_; lean_object* v_defEqTrans_1661_; lean_object* v_defEqPerm_1662_; lean_object* v_unfold_1663_; lean_object* v_noIota_1664_; lean_object* v_noSmartUnfolding_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1678_; 
v_inferType_1657_ = lean_ctor_get(v_cache_1649_, 0);
v_funInfo_1658_ = lean_ctor_get(v_cache_1649_, 1);
v_synthInstance_1659_ = lean_ctor_get(v_cache_1649_, 2);
v_whnf_1660_ = lean_ctor_get(v_cache_1649_, 3);
v_defEqTrans_1661_ = lean_ctor_get(v_cache_1649_, 4);
v_defEqPerm_1662_ = lean_ctor_get(v_cache_1649_, 5);
v_unfold_1663_ = lean_ctor_get(v_cache_1649_, 6);
v_noIota_1664_ = lean_ctor_get(v_cache_1649_, 7);
v_noSmartUnfolding_1665_ = lean_ctor_get(v_cache_1649_, 8);
v_isSharedCheck_1678_ = !lean_is_exclusive(v_cache_1649_);
if (v_isSharedCheck_1678_ == 0)
{
v___x_1667_ = v_cache_1649_;
v_isShared_1668_ = v_isSharedCheck_1678_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_noSmartUnfolding_1665_);
lean_inc(v_noIota_1664_);
lean_inc(v_unfold_1663_);
lean_inc(v_defEqPerm_1662_);
lean_inc(v_defEqTrans_1661_);
lean_inc(v_whnf_1660_);
lean_inc(v_synthInstance_1659_);
lean_inc(v_funInfo_1658_);
lean_inc(v_inferType_1657_);
lean_dec(v_cache_1649_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1678_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1669_; lean_object* v___x_1671_; 
lean_inc_ref(v_finfo_1646_);
v___x_1669_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_funInfo_1658_, v___y_1643_, v_finfo_1646_);
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 1, v___x_1669_);
v___x_1671_ = v___x_1667_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v_inferType_1657_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v___x_1669_);
lean_ctor_set(v_reuseFailAlloc_1677_, 2, v_synthInstance_1659_);
lean_ctor_set(v_reuseFailAlloc_1677_, 3, v_whnf_1660_);
lean_ctor_set(v_reuseFailAlloc_1677_, 4, v_defEqTrans_1661_);
lean_ctor_set(v_reuseFailAlloc_1677_, 5, v_defEqPerm_1662_);
lean_ctor_set(v_reuseFailAlloc_1677_, 6, v_unfold_1663_);
lean_ctor_set(v_reuseFailAlloc_1677_, 7, v_noIota_1664_);
lean_ctor_set(v_reuseFailAlloc_1677_, 8, v_noSmartUnfolding_1665_);
v___x_1671_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
lean_object* v___x_1673_; 
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 1, v___x_1671_);
v___x_1673_ = v___x_1655_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_mctx_1650_);
lean_ctor_set(v_reuseFailAlloc_1676_, 1, v___x_1671_);
lean_ctor_set(v_reuseFailAlloc_1676_, 2, v_zetaDeltaFVarIds_1651_);
lean_ctor_set(v_reuseFailAlloc_1676_, 3, v_postponed_1652_);
lean_ctor_set(v_reuseFailAlloc_1676_, 4, v_diag_1653_);
v___x_1673_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
lean_object* v___x_1674_; uint8_t v_tag_1675_; 
v___x_1674_ = lean_st_ref_put(v___y_1647_, v___x_1673_);
v_tag_1675_ = 0;
struct lean_results_1 _res = {v_finfo_1646_, v_tag_1675_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1696_; 
lean_dec_ref(v___f_1640_);
lean_dec(v_maxArgs_x3f_1633_);
lean_dec_ref(v_fn_1632_);
v_tag_1696_ = 1;
struct lean_results_1 _res = {v___y_1643_, v_tag_1696_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___boxed(lean_object* v_fn_1697_, lean_object* v_maxArgs_x3f_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_){
_start:
{
lean_object* v_res_1704_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_1697_, v_maxArgs_x3f_1698_, v_a_1699_, v_a_1700_, v_a_1701_, v_a_1702_);
v_res_1704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1704_, 0, _res.v0);
}
lean_dec(v_a_1702_);
lean_dec_ref(v_a_1701_);
lean_dec(v_a_1700_);
lean_dec_ref(v_a_1699_);
return v_res_1704_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(lean_object* v_upperBound_1705_, lean_object* v_val_1706_, lean_object* v___y_1707_, lean_object* v_fvars_1708_, lean_object* v_next_1709_, lean_object* v_upperBound_1710_, lean_object* v_inst_1711_, lean_object* v_R_1712_, lean_object* v_a_1713_, lean_object* v_b_1714_, lean_object* v_c_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_1705_, v_val_1706_, v___y_1707_, v_fvars_1708_, v_next_1709_, v_upperBound_1710_, v_a_1713_, v_b_1714_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___boxed(lean_object* v_upperBound_1723_, lean_object* v_val_1724_, lean_object* v___y_1725_, lean_object* v_fvars_1726_, lean_object* v_next_1727_, lean_object* v_upperBound_1728_, lean_object* v_inst_1729_, lean_object* v_R_1730_, lean_object* v_a_1731_, lean_object* v_b_1732_, lean_object* v_c_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(v_upperBound_1723_, v_val_1724_, v___y_1725_, v_fvars_1726_, v_next_1727_, v_upperBound_1728_, v_inst_1729_, v_R_1730_, v_a_1731_, v_b_1732_, v_c_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
v_res_1739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1739_, 0, _res.v0);
}
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec(v_upperBound_1728_);
lean_dec(v_next_1727_);
lean_dec_ref(v_fvars_1726_);
lean_dec_ref(v___y_1725_);
lean_dec_ref(v_val_1724_);
lean_dec(v_upperBound_1723_);
return v_res_1739_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(lean_object* v_upperBound_1740_, lean_object* v_fvars_1741_, lean_object* v_inst_1742_, lean_object* v_R_1743_, lean_object* v_a_1744_, lean_object* v_b_1745_, lean_object* v_c_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_1740_, v_fvars_1741_, v_a_1744_, v_b_1745_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___boxed(lean_object* v_upperBound_1754_, lean_object* v_fvars_1755_, lean_object* v_inst_1756_, lean_object* v_R_1757_, lean_object* v_a_1758_, lean_object* v_b_1759_, lean_object* v_c_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
lean_object* v_res_1766_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(v_upperBound_1754_, v_fvars_1755_, v_inst_1756_, v_R_1757_, v_a_1758_, v_b_1759_, v_c_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
v_res_1766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1766_, 0, _res.v0);
}
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec_ref(v_fvars_1755_);
lean_dec(v_upperBound_1754_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6(lean_object* v_00_u03b2_1767_, lean_object* v_x_1768_, lean_object* v_x_1769_, lean_object* v_x_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_x_1768_, v_x_1769_, v_x_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(lean_object* v_00_u03b2_1772_, lean_object* v_x_1773_, lean_object* v_x_1774_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1773_, v_x_1774_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___boxed(lean_object* v_00_u03b2_1776_, lean_object* v_x_1777_, lean_object* v_x_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(v_00_u03b2_1776_, v_x_1777_, v_x_1778_);
lean_dec_ref(v_x_1778_);
lean_dec_ref(v_x_1777_);
return v_res_1779_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(lean_object* v_00_u03b2_1780_, lean_object* v_msg_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
return l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1789_, lean_object* v_msg_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v_res_1796_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(v_00_u03b2_1789_, v_msg_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
v_res_1796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1796_, 0, _res.v0);
}
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
return v_res_1796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(lean_object* v_00_u03b2_1797_, lean_object* v_inst_1798_, lean_object* v_inst_1799_, lean_object* v_forConst_1800_, lean_object* v_key_1801_, lean_object* v_realize_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_){
_start:
{
return l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1798_, v_inst_1799_, v_forConst_1800_, v_key_1801_, v_realize_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___boxed(lean_object* v_00_u03b2_1810_, lean_object* v_inst_1811_, lean_object* v_inst_1812_, lean_object* v_forConst_1813_, lean_object* v_key_1814_, lean_object* v_realize_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_res_1821_; 
{
struct lean_results_1 _res = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(v_00_u03b2_1810_, v_inst_1811_, v_inst_1812_, v_forConst_1813_, v_key_1814_, v_realize_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
lean_dec(v_a_1817_);
lean_dec_ref(v_a_1816_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(lean_object* v_00_u03b2_1822_, lean_object* v_x_1823_, size_t v_x_1824_, size_t v_x_1825_, lean_object* v_x_1826_, lean_object* v_x_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1823_, v_x_1824_, v_x_1825_, v_x_1826_, v_x_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1829_, lean_object* v_x_1830_, lean_object* v_x_1831_, lean_object* v_x_1832_, lean_object* v_x_1833_, lean_object* v_x_1834_){
_start:
{
size_t v_x_11580__boxed_1835_; size_t v_x_11581__boxed_1836_; lean_object* v_res_1837_; 
v_x_11580__boxed_1835_ = lean_unbox_usize(v_x_1831_);
lean_dec(v_x_1831_);
v_x_11581__boxed_1836_ = lean_unbox_usize(v_x_1832_);
lean_dec(v_x_1832_);
v_res_1837_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(v_00_u03b2_1829_, v_x_1830_, v_x_11580__boxed_1835_, v_x_11581__boxed_1836_, v_x_1833_, v_x_1834_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(lean_object* v_00_u03b2_1838_, lean_object* v_x_1839_, size_t v_x_1840_, lean_object* v_x_1841_){
_start:
{
lean_object* v___x_1842_; 
v___x_1842_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1839_, v_x_1840_, v_x_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___boxed(lean_object* v_00_u03b2_1843_, lean_object* v_x_1844_, lean_object* v_x_1845_, lean_object* v_x_1846_){
_start:
{
size_t v_x_11597__boxed_1847_; lean_object* v_res_1848_; 
v_x_11597__boxed_1847_ = lean_unbox_usize(v_x_1845_);
lean_dec(v_x_1845_);
v_res_1848_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(v_00_u03b2_1843_, v_x_1844_, v_x_11597__boxed_1847_, v_x_1846_);
lean_dec_ref(v_x_1846_);
lean_dec_ref(v_x_1844_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9(lean_object* v_00_u03b2_1849_, lean_object* v_n_1850_, lean_object* v_k_1851_, lean_object* v_v_1852_){
_start:
{
lean_object* v___x_1853_; 
v___x_1853_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v_n_1850_, v_k_1851_, v_v_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(lean_object* v_00_u03b2_1854_, size_t v_depth_1855_, lean_object* v_keys_1856_, lean_object* v_vals_1857_, lean_object* v_heq_1858_, lean_object* v_i_1859_, lean_object* v_entries_1860_){
_start:
{
lean_object* v___x_1861_; 
v___x_1861_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_1855_, v_keys_1856_, v_vals_1857_, v_i_1859_, v_entries_1860_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b2_1862_, lean_object* v_depth_1863_, lean_object* v_keys_1864_, lean_object* v_vals_1865_, lean_object* v_heq_1866_, lean_object* v_i_1867_, lean_object* v_entries_1868_){
_start:
{
size_t v_depth_boxed_1869_; lean_object* v_res_1870_; 
v_depth_boxed_1869_ = lean_unbox_usize(v_depth_1863_);
lean_dec(v_depth_1863_);
v_res_1870_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(v_00_u03b2_1862_, v_depth_boxed_1869_, v_keys_1864_, v_vals_1865_, v_heq_1866_, v_i_1867_, v_entries_1868_);
lean_dec_ref(v_vals_1865_);
lean_dec_ref(v_keys_1864_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(lean_object* v_00_u03b2_1871_, lean_object* v_keys_1872_, lean_object* v_vals_1873_, lean_object* v_heq_1874_, lean_object* v_k_1875_, lean_object* v_miss_1876_, size_t v_i_1877_){
_start:
{
lean_object* v___x_1878_; 
v___x_1878_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_1872_, v_vals_1873_, v_k_1875_, v_miss_1876_, v_i_1877_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1879_, lean_object* v_keys_1880_, lean_object* v_vals_1881_, lean_object* v_heq_1882_, lean_object* v_k_1883_, lean_object* v_miss_1884_, lean_object* v_i_1885_){
_start:
{
size_t v_i_boxed_1886_; lean_object* v_res_1887_; 
v_i_boxed_1886_ = lean_unbox_usize(v_i_1885_);
lean_dec(v_i_1885_);
v_res_1887_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(v_00_u03b2_1879_, v_keys_1880_, v_vals_1881_, v_heq_1882_, v_k_1883_, v_miss_1884_, v_i_boxed_1886_);
lean_dec(v_miss_1884_);
lean_dec_ref(v_k_1883_);
lean_dec_ref(v_vals_1881_);
lean_dec_ref(v_keys_1880_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(lean_object* v_00_u03b2_1888_, lean_object* v_x_1889_, lean_object* v_x_1890_){
_start:
{
lean_object* v___x_1891_; 
v___x_1891_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_1889_, v_x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___boxed(lean_object* v_00_u03b2_1892_, lean_object* v_x_1893_, lean_object* v_x_1894_){
_start:
{
lean_object* v_res_1895_; 
v_res_1895_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(v_00_u03b2_1892_, v_x_1893_, v_x_1894_);
lean_dec_ref(v_x_1894_);
lean_dec_ref(v_x_1893_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18(lean_object* v_00_u03b2_1896_, lean_object* v_x_1897_, lean_object* v_x_1898_, lean_object* v_x_1899_){
_start:
{
lean_object* v___x_1900_; 
v___x_1900_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v_x_1897_, v_x_1898_, v_x_1899_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14(lean_object* v_00_u03b2_1901_, lean_object* v_x_1902_, lean_object* v_x_1903_, lean_object* v_x_1904_, lean_object* v_x_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_x_1902_, v_x_1903_, v_x_1904_, v_x_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(lean_object* v_00_u03b2_1907_, lean_object* v_x_1908_, size_t v_x_1909_, lean_object* v_x_1910_){
_start:
{
lean_object* v___x_1911_; 
v___x_1911_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1908_, v_x_1909_, v_x_1910_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___boxed(lean_object* v_00_u03b2_1912_, lean_object* v_x_1913_, lean_object* v_x_1914_, lean_object* v_x_1915_){
_start:
{
size_t v_x_11640__boxed_1916_; lean_object* v_res_1917_; 
v_x_11640__boxed_1916_ = lean_unbox_usize(v_x_1914_);
lean_dec(v_x_1914_);
v_res_1917_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(v_00_u03b2_1912_, v_x_1913_, v_x_11640__boxed_1916_, v_x_1915_);
lean_dec_ref(v_x_1915_);
lean_dec_ref(v_x_1913_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(lean_object* v_00_u03b2_1918_, lean_object* v_x_1919_, size_t v_x_1920_, size_t v_x_1921_, lean_object* v_x_1922_, lean_object* v_x_1923_){
_start:
{
lean_object* v___x_1924_; 
v___x_1924_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1919_, v_x_1920_, v_x_1921_, v_x_1922_, v_x_1923_);
return v___x_1924_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___boxed(lean_object* v_00_u03b2_1925_, lean_object* v_x_1926_, lean_object* v_x_1927_, lean_object* v_x_1928_, lean_object* v_x_1929_, lean_object* v_x_1930_){
_start:
{
size_t v_x_11651__boxed_1931_; size_t v_x_11652__boxed_1932_; lean_object* v_res_1933_; 
v_x_11651__boxed_1931_ = lean_unbox_usize(v_x_1927_);
lean_dec(v_x_1927_);
v_x_11652__boxed_1932_ = lean_unbox_usize(v_x_1928_);
lean_dec(v_x_1928_);
v_res_1933_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(v_00_u03b2_1925_, v_x_1926_, v_x_11651__boxed_1931_, v_x_11652__boxed_1932_, v_x_1929_, v_x_1930_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(lean_object* v_00_u03b2_1934_, lean_object* v_keys_1935_, lean_object* v_vals_1936_, lean_object* v_heq_1937_, lean_object* v_k_1938_, lean_object* v_miss_1939_, size_t v_i_1940_){
_start:
{
lean_object* v___x_1941_; 
v___x_1941_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_1935_, v_vals_1936_, v_k_1938_, v_miss_1939_, v_i_1940_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___boxed(lean_object* v_00_u03b2_1942_, lean_object* v_keys_1943_, lean_object* v_vals_1944_, lean_object* v_heq_1945_, lean_object* v_k_1946_, lean_object* v_miss_1947_, lean_object* v_i_1948_){
_start:
{
size_t v_i_boxed_1949_; lean_object* v_res_1950_; 
v_i_boxed_1949_ = lean_unbox_usize(v_i_1948_);
lean_dec(v_i_1948_);
v_res_1950_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(v_00_u03b2_1942_, v_keys_1943_, v_vals_1944_, v_heq_1945_, v_k_1946_, v_miss_1947_, v_i_boxed_1949_);
lean_dec(v_miss_1947_);
lean_dec_ref(v_k_1946_);
lean_dec_ref(v_vals_1944_);
lean_dec_ref(v_keys_1943_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24(lean_object* v_00_u03b2_1951_, lean_object* v_n_1952_, lean_object* v_k_1953_, lean_object* v_v_1954_){
_start:
{
lean_object* v___x_1955_; 
v___x_1955_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v_n_1952_, v_k_1953_, v_v_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(lean_object* v_00_u03b2_1956_, size_t v_depth_1957_, lean_object* v_keys_1958_, lean_object* v_vals_1959_, lean_object* v_heq_1960_, lean_object* v_i_1961_, lean_object* v_entries_1962_){
_start:
{
lean_object* v___x_1963_; 
v___x_1963_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_1957_, v_keys_1958_, v_vals_1959_, v_i_1961_, v_entries_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___boxed(lean_object* v_00_u03b2_1964_, lean_object* v_depth_1965_, lean_object* v_keys_1966_, lean_object* v_vals_1967_, lean_object* v_heq_1968_, lean_object* v_i_1969_, lean_object* v_entries_1970_){
_start:
{
size_t v_depth_boxed_1971_; lean_object* v_res_1972_; 
v_depth_boxed_1971_ = lean_unbox_usize(v_depth_1965_);
lean_dec(v_depth_1965_);
v_res_1972_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(v_00_u03b2_1964_, v_depth_boxed_1971_, v_keys_1966_, v_vals_1967_, v_heq_1968_, v_i_1969_, v_entries_1970_);
lean_dec_ref(v_vals_1967_);
lean_dec_ref(v_keys_1966_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25(lean_object* v_00_u03b2_1973_, lean_object* v_x_1974_, lean_object* v_x_1975_, lean_object* v_x_1976_, lean_object* v_x_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_x_1974_, v_x_1975_, v_x_1976_, v_x_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object* v_fn_1979_, lean_object* v_maxArgs_x3f_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_){
_start:
{
return l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_1979_, v_maxArgs_x3f_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object* v_fn_1988_, lean_object* v_maxArgs_x3f_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v_res_1995_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_fn_1988_, v_maxArgs_x3f_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_);
v_res_1995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1995_, 0, _res.v0);
}
lean_dec(v_a_1993_);
lean_dec_ref(v_a_1992_);
lean_dec(v_a_1991_);
lean_dec_ref(v_a_1990_);
return v_res_1995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object* v_fn_1996_, lean_object* v_nargs_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_){
_start:
{
lean_object* v___x_2003_; 
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v_nargs_1997_);
return l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_1996_, v___x_2003_, v_a_1998_, v_a_1999_, v_a_2000_, v_a_2001_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object* v_fn_2006_, lean_object* v_nargs_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_fn_2006_, v_nargs_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
v_res_2013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2013_, 0, _res.v0);
}
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec(v_a_2009_);
lean_dec_ref(v_a_2008_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity(lean_object* v_info_2014_){
_start:
{
lean_object* v_paramInfo_2015_; lean_object* v___x_2016_; 
v_paramInfo_2015_ = lean_ctor_get(v_info_2014_, 0);
v___x_2016_ = lean_array_get_size(v_paramInfo_2015_);
return v___x_2016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity___boxed(lean_object* v_info_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l_Lean_Meta_FunInfo_getArity(v_info_2017_);
lean_dec_ref(v_info_2017_);
return v_res_2018_;
}
}
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_FunInfo(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_FunInfo(builtin);
}
#ifdef __cplusplus
}
#endif
