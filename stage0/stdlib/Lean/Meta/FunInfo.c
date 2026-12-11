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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_level_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
uint8_t l_Lean_Meta_instBEqInfoCacheKey_beq(lean_object*, lean_object*);
uint8_t l_Lean_Level_hasMVar(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
extern lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_373817412____hygCtx___hyg_13_;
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
lean_object* l_Lean_Core_logSnapshotTask___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_setAllDiagRanges(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFVarLocalDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
lean_object* l_Lean_getOutParamPositions_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
lean_object* lean_find_expr(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_24_;
lean_object* l_Lean_Meta_mkInfoCacheKey___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_hasMVar___boxed(lean_object*);
lean_object* l_Lean_Meta_instBEqInfoCacheKey_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instHashableInfoCacheKey___private__1___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_any___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_realizeValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__0_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__1_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__3_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "FunInfo"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__5_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__6_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(112, 52, 23, 53, 37, 12, 118, 217)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__7_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(73, 147, 169, 8, 188, 234, 221, 232)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__8_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__2_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(140, 0, 92, 209, 70, 2, 10, 135)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__9_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__4_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(176, 237, 136, 34, 252, 176, 16, 86)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_string_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "FunInfoEnvCacheKey"};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_ctor_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__10_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),((lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__11_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value),LEAN_SCALAR_PTR_LITERAL(77, 18, 248, 164, 207, 212, 124, 226)}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_ = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_instTypeNameFunInfoEnvCacheKey = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl___closed__12_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49__value;
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_hasMVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instBEqInfoCacheKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instHashableInfoCacheKey___private__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Meta.FunInfo"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0;
static lean_once_cell_t l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq_spec__1(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
if (lean_obj_tag(v_x_2_) == 0)
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
else
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
}
else
{
if (lean_obj_tag(v_x_2_) == 0)
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
else
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = lean_nat_dec_eq(v_val_6_, v_val_7_);
return v___x_8_;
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
if (lean_obj_tag(v_x_13_) == 0)
{
if (lean_obj_tag(v_x_14_) == 0)
{
uint8_t v___x_15_; 
v___x_15_ = 1;
return v___x_15_;
}
else
{
uint8_t v___x_16_; 
v___x_16_ = 0;
return v___x_16_;
}
}
else
{
if (lean_obj_tag(v_x_14_) == 0)
{
uint8_t v___x_17_; 
v___x_17_ = 0;
return v___x_17_;
}
else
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
if (lean_obj_tag(v_x_46_) == 0)
{
return v_x_45_;
}
else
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
if (lean_obj_tag(v_maxArgs_x3f_60_) == 0)
{
uint64_t v___x_66_; uint64_t v___x_67_; 
v___x_66_ = 11ULL;
v___x_67_ = lean_uint64_mix_hash(v___x_65_, v___x_66_);
return v___x_67_;
}
else
{
lean_object* v_val_68_; uint64_t v___x_69_; uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; 
v_val_68_ = lean_ctor_get(v_maxArgs_x3f_60_, 0);
v___x_69_ = lean_uint64_of_nat(v_val_68_);
v___x_70_ = 13ULL;
v___x_71_ = lean_uint64_mix_hash(v___x_69_, v___x_70_);
v___x_72_ = lean_uint64_mix_hash(v___x_65_, v___x_71_);
return v___x_72_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(lean_object* v_fn_114_, lean_object* v_maxArgs_x3f_115_, lean_object* v_k_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___f_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___f_122_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0));
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1));
v___x_124_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2));
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0));
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0));
v___x_127_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_));
v___x_128_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_24_;
lean_inc(v_maxArgs_x3f_115_);
lean_inc_ref(v_fn_114_);
v___x_129_ = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_114_, v_maxArgs_x3f_115_, v_a_117_);
if (lean_obj_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_191_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_191_ == 0)
{
v___x_132_ = v___x_129_;
v_isShared_133_ = v_isSharedCheck_191_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_a_130_);
lean_dec(v___x_129_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_191_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v_finfo_135_; lean_object* v___y_136_; lean_object* v___x_169_; lean_object* v_cache_170_; lean_object* v_funInfo_171_; lean_object* v___x_172_; 
v___x_169_ = lean_st_ref_get(v_a_118_);
v_cache_170_ = lean_ctor_get(v___x_169_, 1);
lean_inc_ref(v_cache_170_);
lean_dec(v___x_169_);
v_funInfo_171_ = lean_ctor_get(v_cache_170_, 1);
lean_inc_ref(v_funInfo_171_);
lean_dec_ref(v_cache_170_);
lean_inc(v_a_130_);
v___x_172_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_123_, v___x_124_, v_funInfo_171_, v_a_130_);
lean_dec_ref(v_funInfo_171_);
if (lean_obj_tag(v___x_172_) == 0)
{
if (lean_obj_tag(v_fn_114_) == 4)
{
lean_object* v_declName_173_; lean_object* v_us_174_; uint8_t v___x_175_; 
v_declName_173_ = lean_ctor_get(v_fn_114_, 0);
lean_inc(v_declName_173_);
v_us_174_ = lean_ctor_get(v_fn_114_, 1);
lean_inc_n(v_us_174_, 2);
lean_dec_ref_known(v_fn_114_, 2);
v___x_175_ = l_List_any___redArg(v_us_174_, v___f_122_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; lean_object* v___x_177_; 
lean_inc(v_declName_173_);
v___x_176_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_176_, 0, v_declName_173_);
lean_ctor_set(v___x_176_, 1, v_us_174_);
lean_ctor_set(v___x_176_, 2, v_maxArgs_x3f_115_);
v___x_177_ = l_Lean_Meta_realizeValue___redArg(v___x_125_, v___x_126_, v___x_127_, v___x_128_, v_declName_173_, v___x_176_, v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
if (lean_obj_tag(v___x_177_) == 0)
{
lean_object* v_a_178_; 
v_a_178_ = lean_ctor_get(v___x_177_, 0);
lean_inc(v_a_178_);
lean_dec_ref_known(v___x_177_, 1);
v_finfo_135_ = v_a_178_;
v___y_136_ = v_a_118_;
goto v___jp_134_;
}
else
{
lean_del_object(v___x_132_);
lean_dec(v_a_130_);
return v___x_177_;
}
}
else
{
lean_object* v___x_179_; 
lean_dec(v_us_174_);
lean_dec(v_declName_173_);
lean_dec(v_maxArgs_x3f_115_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_179_ = lean_apply_5(v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
if (lean_obj_tag(v___x_179_) == 0)
{
lean_object* v_a_180_; 
v_a_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc(v_a_180_);
lean_dec_ref_known(v___x_179_, 1);
v_finfo_135_ = v_a_180_;
v___y_136_ = v_a_118_;
goto v___jp_134_;
}
else
{
lean_del_object(v___x_132_);
lean_dec(v_a_130_);
return v___x_179_;
}
}
}
else
{
lean_object* v___x_181_; 
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_181_ = lean_apply_5(v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
if (lean_obj_tag(v___x_181_) == 0)
{
lean_object* v_a_182_; 
v_a_182_ = lean_ctor_get(v___x_181_, 0);
lean_inc(v_a_182_);
lean_dec_ref_known(v___x_181_, 1);
v_finfo_135_ = v_a_182_;
v___y_136_ = v_a_118_;
goto v___jp_134_;
}
else
{
lean_del_object(v___x_132_);
lean_dec(v_a_130_);
return v___x_181_;
}
}
}
else
{
lean_object* v_val_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_190_; 
lean_del_object(v___x_132_);
lean_dec(v_a_130_);
lean_dec_ref(v_k_116_);
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
v_val_183_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_190_ == 0)
{
v___x_185_ = v___x_172_;
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_val_183_);
lean_dec(v___x_172_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_188_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set_tag(v___x_185_, 0);
v___x_188_ = v___x_185_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_val_183_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
v___jp_134_:
{
lean_object* v___x_137_; lean_object* v_cache_138_; lean_object* v_mctx_139_; lean_object* v_zetaDeltaFVarIds_140_; lean_object* v_postponed_141_; lean_object* v_diag_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_168_; 
v___x_137_ = lean_st_ref_take(v___y_136_);
v_cache_138_ = lean_ctor_get(v___x_137_, 1);
v_mctx_139_ = lean_ctor_get(v___x_137_, 0);
v_zetaDeltaFVarIds_140_ = lean_ctor_get(v___x_137_, 2);
v_postponed_141_ = lean_ctor_get(v___x_137_, 3);
v_diag_142_ = lean_ctor_get(v___x_137_, 4);
v_isSharedCheck_168_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_168_ == 0)
{
v___x_144_ = v___x_137_;
v_isShared_145_ = v_isSharedCheck_168_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_diag_142_);
lean_inc(v_postponed_141_);
lean_inc(v_zetaDeltaFVarIds_140_);
lean_inc(v_cache_138_);
lean_inc(v_mctx_139_);
lean_dec(v___x_137_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_168_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v_inferType_146_; lean_object* v_funInfo_147_; lean_object* v_synthInstance_148_; lean_object* v_whnf_149_; lean_object* v_defEqTrans_150_; lean_object* v_defEqPerm_151_; lean_object* v_unfold_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_167_; 
v_inferType_146_ = lean_ctor_get(v_cache_138_, 0);
v_funInfo_147_ = lean_ctor_get(v_cache_138_, 1);
v_synthInstance_148_ = lean_ctor_get(v_cache_138_, 2);
v_whnf_149_ = lean_ctor_get(v_cache_138_, 3);
v_defEqTrans_150_ = lean_ctor_get(v_cache_138_, 4);
v_defEqPerm_151_ = lean_ctor_get(v_cache_138_, 5);
v_unfold_152_ = lean_ctor_get(v_cache_138_, 6);
v_isSharedCheck_167_ = !lean_is_exclusive(v_cache_138_);
if (v_isSharedCheck_167_ == 0)
{
v___x_154_ = v_cache_138_;
v_isShared_155_ = v_isSharedCheck_167_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_unfold_152_);
lean_inc(v_defEqPerm_151_);
lean_inc(v_defEqTrans_150_);
lean_inc(v_whnf_149_);
lean_inc(v_synthInstance_148_);
lean_inc(v_funInfo_147_);
lean_inc(v_inferType_146_);
lean_dec(v_cache_138_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_167_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v___x_156_; lean_object* v___x_158_; 
lean_inc_ref(v_finfo_135_);
v___x_156_ = l_Lean_PersistentHashMap_insert___redArg(v___x_123_, v___x_124_, v_funInfo_147_, v_a_130_, v_finfo_135_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v___x_156_);
v___x_158_ = v___x_154_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_inferType_146_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v_synthInstance_148_);
lean_ctor_set(v_reuseFailAlloc_166_, 3, v_whnf_149_);
lean_ctor_set(v_reuseFailAlloc_166_, 4, v_defEqTrans_150_);
lean_ctor_set(v_reuseFailAlloc_166_, 5, v_defEqPerm_151_);
lean_ctor_set(v_reuseFailAlloc_166_, 6, v_unfold_152_);
v___x_158_ = v_reuseFailAlloc_166_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_160_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 1, v___x_158_);
v___x_160_ = v___x_144_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v_mctx_139_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_165_, 2, v_zetaDeltaFVarIds_140_);
lean_ctor_set(v_reuseFailAlloc_165_, 3, v_postponed_141_);
lean_ctor_set(v_reuseFailAlloc_165_, 4, v_diag_142_);
v___x_160_ = v_reuseFailAlloc_165_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
lean_object* v___x_161_; lean_object* v___x_163_; 
v___x_161_ = lean_st_ref_put(v___y_136_, v___x_160_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 0, v_finfo_135_);
v___x_163_ = v___x_132_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v_finfo_135_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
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
lean_object* v_a_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_199_; 
lean_dec_ref(v_k_116_);
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
v_a_192_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_199_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_199_ == 0)
{
v___x_194_ = v___x_129_;
v_isShared_195_ = v_isSharedCheck_199_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_a_192_);
lean_dec(v___x_129_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_199_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___x_197_; 
if (v_isShared_195_ == 0)
{
v___x_197_ = v___x_194_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v_a_192_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___boxed(lean_object* v_fn_200_, lean_object* v_maxArgs_x3f_201_, lean_object* v_k_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(v_fn_200_, v_maxArgs_x3f_201_, v_k_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_);
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
return v_res_208_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(lean_object* v_k_209_, lean_object* v_t_210_){
_start:
{
if (lean_obj_tag(v_t_210_) == 0)
{
lean_object* v_k_211_; lean_object* v_l_212_; lean_object* v_r_213_; uint8_t v___x_214_; 
v_k_211_ = lean_ctor_get(v_t_210_, 1);
v_l_212_ = lean_ctor_get(v_t_210_, 3);
v_r_213_ = lean_ctor_get(v_t_210_, 4);
v___x_214_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_209_, v_k_211_);
switch(v___x_214_)
{
case 0:
{
v_t_210_ = v_l_212_;
goto _start;
}
case 1:
{
uint8_t v___x_216_; 
v___x_216_ = 1;
return v___x_216_;
}
default: 
{
v_t_210_ = v_r_213_;
goto _start;
}
}
}
else
{
uint8_t v___x_218_; 
v___x_218_ = 0;
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg___boxed(lean_object* v_k_219_, lean_object* v_t_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v_k_219_, v_t_220_);
lean_dec(v_t_220_);
lean_dec(v_k_219_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(lean_object* v_fvars_223_, lean_object* v_fvarSet_224_, lean_object* v_as_225_, size_t v_i_226_, size_t v_stop_227_, lean_object* v_b_228_){
_start:
{
lean_object* v___y_230_; uint8_t v___x_234_; 
v___x_234_ = lean_usize_dec_eq(v_i_226_, v_stop_227_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_235_ = l_Lean_instInhabitedExpr;
v___x_236_ = lean_array_uget_borrowed(v_as_225_, v_i_226_);
v___x_237_ = lean_array_get_borrowed(v___x_235_, v_fvars_223_, v___x_236_);
v___x_238_ = l_Lean_Expr_fvarId_x21(v___x_237_);
v___x_239_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v___x_238_, v_fvarSet_224_);
lean_dec(v___x_238_);
if (v___x_239_ == 0)
{
v___y_230_ = v_b_228_;
goto v___jp_229_;
}
else
{
lean_object* v___x_240_; 
lean_inc(v___x_236_);
v___x_240_ = lean_array_push(v_b_228_, v___x_236_);
v___y_230_ = v___x_240_;
goto v___jp_229_;
}
}
else
{
return v_b_228_;
}
v___jp_229_:
{
size_t v___x_231_; size_t v___x_232_; 
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_add(v_i_226_, v___x_231_);
v_i_226_ = v___x_232_;
v_b_228_ = v___y_230_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1___boxed(lean_object* v_fvars_241_, lean_object* v_fvarSet_242_, lean_object* v_as_243_, lean_object* v_i_244_, lean_object* v_stop_245_, lean_object* v_b_246_){
_start:
{
size_t v_i_boxed_247_; size_t v_stop_boxed_248_; lean_object* v_res_249_; 
v_i_boxed_247_ = lean_unbox_usize(v_i_244_);
lean_dec(v_i_244_);
v_stop_boxed_248_ = lean_unbox_usize(v_stop_245_);
lean_dec(v_stop_245_);
v_res_249_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(v_fvars_241_, v_fvarSet_242_, v_as_243_, v_i_boxed_247_, v_stop_boxed_248_, v_b_246_);
lean_dec_ref(v_as_243_);
lean_dec(v_fvarSet_242_);
lean_dec_ref(v_fvars_241_);
return v_res_249_;
}
}
static lean_object* _init_l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_252_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0));
v___x_253_ = lean_box(1);
v___x_254_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_253_, v___x_252_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(lean_object* v_fvars_255_, lean_object* v_e_256_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_257_ = lean_array_get_size(v_fvars_255_);
v___x_258_ = l_Array_range(v___x_257_);
v___x_259_ = lean_unsigned_to_nat(0u);
v___x_260_ = lean_array_get_size(v___x_258_);
v___x_261_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0));
v___x_262_ = lean_nat_dec_lt(v___x_259_, v___x_260_);
if (v___x_262_ == 0)
{
lean_dec_ref(v___x_258_);
lean_dec_ref(v_e_256_);
return v___x_261_;
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v_fvarSet_265_; size_t v___x_266_; size_t v___x_267_; lean_object* v___x_268_; 
v___x_263_ = lean_obj_once(&l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1, &l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1_once, _init_l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1);
v___x_264_ = l_Lean_collectFVars(v___x_263_, v_e_256_);
v_fvarSet_265_ = lean_ctor_get(v___x_264_, 1);
lean_inc(v_fvarSet_265_);
lean_dec_ref(v___x_264_);
v___x_266_ = ((size_t)0ULL);
v___x_267_ = lean_usize_of_nat(v___x_260_);
v___x_268_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(v_fvars_255_, v_fvarSet_265_, v___x_258_, v___x_266_, v___x_267_, v___x_261_);
lean_dec_ref(v___x_258_);
lean_dec(v_fvarSet_265_);
return v___x_268_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___boxed(lean_object* v_fvars_269_, lean_object* v_e_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_269_, v_e_270_);
lean_dec_ref(v_fvars_269_);
return v_res_271_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(lean_object* v_00_u03b2_272_, lean_object* v_k_273_, lean_object* v_t_274_){
_start:
{
uint8_t v___x_275_; 
v___x_275_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v_k_273_, v_t_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___boxed(lean_object* v_00_u03b2_276_, lean_object* v_k_277_, lean_object* v_t_278_){
_start:
{
uint8_t v_res_279_; lean_object* v_r_280_; 
v_res_279_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(v_00_u03b2_276_, v_k_277_, v_t_278_);
lean_dec(v_t_278_);
lean_dec(v_k_277_);
v_r_280_ = lean_box(v_res_279_);
return v_r_280_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(lean_object* v_a_281_, lean_object* v_as_282_, size_t v_i_283_, size_t v_stop_284_){
_start:
{
uint8_t v___x_285_; 
v___x_285_ = lean_usize_dec_eq(v_i_283_, v_stop_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = lean_array_uget_borrowed(v_as_282_, v_i_283_);
v___x_287_ = lean_nat_dec_eq(v_a_281_, v___x_286_);
if (v___x_287_ == 0)
{
size_t v___x_288_; size_t v___x_289_; 
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_i_283_, v___x_288_);
v_i_283_ = v___x_289_;
goto _start;
}
else
{
return v___x_287_;
}
}
else
{
uint8_t v___x_291_; 
v___x_291_ = 0;
return v___x_291_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0___boxed(lean_object* v_a_292_, lean_object* v_as_293_, lean_object* v_i_294_, lean_object* v_stop_295_){
_start:
{
size_t v_i_boxed_296_; size_t v_stop_boxed_297_; uint8_t v_res_298_; lean_object* v_r_299_; 
v_i_boxed_296_ = lean_unbox_usize(v_i_294_);
lean_dec(v_i_294_);
v_stop_boxed_297_ = lean_unbox_usize(v_stop_295_);
lean_dec(v_stop_295_);
v_res_298_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(v_a_292_, v_as_293_, v_i_boxed_296_, v_stop_boxed_297_);
lean_dec_ref(v_as_293_);
lean_dec(v_a_292_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(lean_object* v_as_300_, lean_object* v_a_301_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_array_get_size(v_as_300_);
v___x_304_ = lean_nat_dec_lt(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
return v___x_304_;
}
else
{
size_t v___x_305_; size_t v___x_306_; uint8_t v___x_307_; 
v___x_305_ = ((size_t)0ULL);
v___x_306_ = lean_usize_of_nat(v___x_303_);
v___x_307_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(v_a_301_, v_as_300_, v___x_305_, v___x_306_);
return v___x_307_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0___boxed(lean_object* v_as_308_, lean_object* v_a_309_){
_start:
{
uint8_t v_res_310_; lean_object* v_r_311_; 
v_res_310_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_as_308_, v_a_309_);
lean_dec(v_a_309_);
lean_dec_ref(v_as_308_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(lean_object* v_backDeps_312_, size_t v_sz_313_, size_t v_i_314_, lean_object* v_bs_315_){
_start:
{
uint8_t v___x_316_; 
v___x_316_ = lean_usize_dec_lt(v_i_314_, v_sz_313_);
if (v___x_316_ == 0)
{
return v_bs_315_;
}
else
{
lean_object* v_v_317_; uint8_t v_binderInfo_318_; uint8_t v_hasFwdDeps_319_; lean_object* v_backDeps_320_; uint8_t v_isProp_321_; uint8_t v_isDecInst_322_; uint8_t v_isInstance_323_; uint8_t v_higherOrderOutParam_324_; uint8_t v_dependsOnHigherOrderOutParam_325_; lean_object* v___x_326_; lean_object* v_bs_x27_327_; lean_object* v___y_329_; 
v_v_317_ = lean_array_uget(v_bs_315_, v_i_314_);
v_binderInfo_318_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1);
v_hasFwdDeps_319_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1 + 1);
v_backDeps_320_ = lean_ctor_get(v_v_317_, 0);
v_isProp_321_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1 + 2);
v_isDecInst_322_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1 + 3);
v_isInstance_323_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1 + 4);
v_higherOrderOutParam_324_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1 + 5);
v_dependsOnHigherOrderOutParam_325_ = lean_ctor_get_uint8(v_v_317_, sizeof(void*)*1 + 6);
v___x_326_ = lean_unsigned_to_nat(0u);
v_bs_x27_327_ = lean_array_uset(v_bs_315_, v_i_314_, v___x_326_);
if (v_hasFwdDeps_319_ == 0)
{
lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_334_ = lean_usize_to_nat(v_i_314_);
v___x_335_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_backDeps_312_, v___x_334_);
lean_dec(v___x_334_);
if (v___x_335_ == 0)
{
v___y_329_ = v_v_317_;
goto v___jp_328_;
}
else
{
lean_object* v___x_337_; uint8_t v_isShared_338_; uint8_t v_isSharedCheck_342_; 
lean_inc_ref(v_backDeps_320_);
v_isSharedCheck_342_ = !lean_is_exclusive(v_v_317_);
if (v_isSharedCheck_342_ == 0)
{
lean_object* v_unused_343_; 
v_unused_343_ = lean_ctor_get(v_v_317_, 0);
lean_dec(v_unused_343_);
v___x_337_ = v_v_317_;
v_isShared_338_ = v_isSharedCheck_342_;
goto v_resetjp_336_;
}
else
{
lean_dec(v_v_317_);
v___x_337_ = lean_box(0);
v_isShared_338_ = v_isSharedCheck_342_;
goto v_resetjp_336_;
}
v_resetjp_336_:
{
lean_object* v___x_340_; 
if (v_isShared_338_ == 0)
{
v___x_340_ = v___x_337_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_backDeps_320_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*1, v_binderInfo_318_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*1 + 2, v_isProp_321_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*1 + 3, v_isDecInst_322_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*1 + 4, v_isInstance_323_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*1 + 5, v_higherOrderOutParam_324_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*1 + 6, v_dependsOnHigherOrderOutParam_325_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
lean_ctor_set_uint8(v___x_340_, sizeof(void*)*1 + 1, v___x_335_);
v___y_329_ = v___x_340_;
goto v___jp_328_;
}
}
}
}
else
{
v___y_329_ = v_v_317_;
goto v___jp_328_;
}
v___jp_328_:
{
size_t v___x_330_; size_t v___x_331_; lean_object* v___x_332_; 
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_314_, v___x_330_);
v___x_332_ = lean_array_uset(v_bs_x27_327_, v_i_314_, v___y_329_);
v_i_314_ = v___x_331_;
v_bs_315_ = v___x_332_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg___boxed(lean_object* v_backDeps_344_, lean_object* v_sz_345_, lean_object* v_i_346_, lean_object* v_bs_347_){
_start:
{
size_t v_sz_boxed_348_; size_t v_i_boxed_349_; lean_object* v_res_350_; 
v_sz_boxed_348_ = lean_unbox_usize(v_sz_345_);
lean_dec(v_sz_345_);
v_i_boxed_349_ = lean_unbox_usize(v_i_346_);
lean_dec(v_i_346_);
v_res_350_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_344_, v_sz_boxed_348_, v_i_boxed_349_, v_bs_347_);
lean_dec_ref(v_backDeps_344_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(lean_object* v_pinfo_351_, lean_object* v_backDeps_352_){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_353_ = lean_array_get_size(v_backDeps_352_);
v___x_354_ = lean_unsigned_to_nat(0u);
v___x_355_ = lean_nat_dec_eq(v___x_353_, v___x_354_);
if (v___x_355_ == 0)
{
size_t v_sz_356_; size_t v___x_357_; lean_object* v___x_358_; 
v_sz_356_ = lean_array_size(v_pinfo_351_);
v___x_357_ = ((size_t)0ULL);
v___x_358_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_352_, v_sz_356_, v___x_357_, v_pinfo_351_);
return v___x_358_;
}
else
{
return v_pinfo_351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps___boxed(lean_object* v_pinfo_359_, lean_object* v_backDeps_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_pinfo_359_, v_backDeps_360_);
lean_dec_ref(v_backDeps_360_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(lean_object* v_backDeps_362_, lean_object* v_as_363_, size_t v_sz_364_, size_t v_i_365_, lean_object* v_bs_366_){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_362_, v_sz_364_, v_i_365_, v_bs_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___boxed(lean_object* v_backDeps_368_, lean_object* v_as_369_, lean_object* v_sz_370_, lean_object* v_i_371_, lean_object* v_bs_372_){
_start:
{
size_t v_sz_boxed_373_; size_t v_i_boxed_374_; lean_object* v_res_375_; 
v_sz_boxed_373_ = lean_unbox_usize(v_sz_370_);
lean_dec(v_sz_370_);
v_i_boxed_374_ = lean_unbox_usize(v_i_371_);
lean_dec(v_i_371_);
v_res_375_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(v_backDeps_368_, v_as_369_, v_sz_boxed_373_, v_i_boxed_374_, v_bs_372_);
lean_dec_ref(v_as_369_);
lean_dec_ref(v_backDeps_368_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(lean_object* v_k_376_, lean_object* v_b_377_, lean_object* v_c_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___x_384_; 
lean_inc(v___y_382_);
lean_inc_ref(v___y_381_);
lean_inc(v___y_380_);
lean_inc_ref(v___y_379_);
v___x_384_ = lean_apply_7(v_k_376_, v_b_377_, v_c_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, lean_box(0));
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed(lean_object* v_k_385_, lean_object* v_b_386_, lean_object* v_c_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(v_k_385_, v_b_386_, v_c_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(lean_object* v_type_394_, lean_object* v_k_395_, uint8_t v_cleanupAnnotations_396_, uint8_t v_whnfType_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___f_403_; lean_object* v___x_404_; 
v___f_403_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_403_, 0, v_k_395_);
v___x_404_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_394_, v___f_403_, v_cleanupAnnotations_396_, v_whnfType_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
if (lean_obj_tag(v___x_404_) == 0)
{
lean_object* v_a_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_412_; 
v_a_405_ = lean_ctor_get(v___x_404_, 0);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_404_);
if (v_isSharedCheck_412_ == 0)
{
v___x_407_ = v___x_404_;
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_a_405_);
lean_dec(v___x_404_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_410_; 
if (v_isShared_408_ == 0)
{
v___x_410_ = v___x_407_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_a_405_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
else
{
lean_object* v_a_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_420_; 
v_a_413_ = lean_ctor_get(v___x_404_, 0);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_404_);
if (v_isSharedCheck_420_ == 0)
{
v___x_415_ = v___x_404_;
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_a_413_);
lean_dec(v___x_404_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_a_413_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___boxed(lean_object* v_type_421_, lean_object* v_k_422_, lean_object* v_cleanupAnnotations_423_, lean_object* v_whnfType_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_430_; uint8_t v_whnfType_boxed_431_; lean_object* v_res_432_; 
v_cleanupAnnotations_boxed_430_ = lean_unbox(v_cleanupAnnotations_423_);
v_whnfType_boxed_431_ = lean_unbox(v_whnfType_424_);
v_res_432_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v_type_421_, v_k_422_, v_cleanupAnnotations_boxed_430_, v_whnfType_boxed_431_, v___y_425_, v___y_426_, v___y_427_, v___y_428_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(lean_object* v_00_u03b1_433_, lean_object* v_type_434_, lean_object* v_k_435_, uint8_t v_cleanupAnnotations_436_, uint8_t v_whnfType_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v_type_434_, v_k_435_, v_cleanupAnnotations_436_, v_whnfType_437_, v___y_438_, v___y_439_, v___y_440_, v___y_441_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___boxed(lean_object* v_00_u03b1_444_, lean_object* v_type_445_, lean_object* v_k_446_, lean_object* v_cleanupAnnotations_447_, lean_object* v_whnfType_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_454_; uint8_t v_whnfType_boxed_455_; lean_object* v_res_456_; 
v_cleanupAnnotations_boxed_454_ = lean_unbox(v_cleanupAnnotations_447_);
v_whnfType_boxed_455_ = lean_unbox(v_whnfType_448_);
v_res_456_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(v_00_u03b1_444_, v_type_445_, v_k_446_, v_cleanupAnnotations_boxed_454_, v_whnfType_boxed_455_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(lean_object* v_msg_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v___f_464_; lean_object* v___x_8490__overap_465_; lean_object* v___x_466_; 
v___f_464_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_8490__overap_465_ = lean_panic_fn_borrowed(v___f_464_, v_msg_458_);
lean_inc(v___y_462_);
lean_inc_ref(v___y_461_);
lean_inc(v___y_460_);
lean_inc_ref(v___y_459_);
v___x_466_ = lean_apply_5(v___x_8490__overap_465_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, lean_box(0));
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___boxed(lean_object* v_msg_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v_msg_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(lean_object* v_type_474_, lean_object* v_maxFVars_x3f_475_, lean_object* v_k_476_, uint8_t v_cleanupAnnotations_477_, uint8_t v_whnfType_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___f_484_; lean_object* v___x_485_; 
v___f_484_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_484_, 0, v_k_476_);
v___x_485_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_474_, v_maxFVars_x3f_475_, v___f_484_, v_cleanupAnnotations_477_, v_whnfType_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
if (lean_obj_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_493_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_493_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_491_; 
if (v_isShared_489_ == 0)
{
v___x_491_ = v___x_488_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_486_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
else
{
lean_object* v_a_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_501_; 
v_a_494_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_501_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_501_ == 0)
{
v___x_496_ = v___x_485_;
v_isShared_497_ = v_isSharedCheck_501_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_a_494_);
lean_dec(v___x_485_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_501_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_499_; 
if (v_isShared_497_ == 0)
{
v___x_499_ = v___x_496_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_a_494_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg___boxed(lean_object* v_type_502_, lean_object* v_maxFVars_x3f_503_, lean_object* v_k_504_, lean_object* v_cleanupAnnotations_505_, lean_object* v_whnfType_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_512_; uint8_t v_whnfType_boxed_513_; lean_object* v_res_514_; 
v_cleanupAnnotations_boxed_512_ = lean_unbox(v_cleanupAnnotations_505_);
v_whnfType_boxed_513_ = lean_unbox(v_whnfType_506_);
v_res_514_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_type_502_, v_maxFVars_x3f_503_, v_k_504_, v_cleanupAnnotations_boxed_512_, v_whnfType_boxed_513_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v___y_507_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(lean_object* v_00_u03b1_515_, lean_object* v_type_516_, lean_object* v_maxFVars_x3f_517_, lean_object* v_k_518_, uint8_t v_cleanupAnnotations_519_, uint8_t v_whnfType_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_type_516_, v_maxFVars_x3f_517_, v_k_518_, v_cleanupAnnotations_519_, v_whnfType_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___boxed(lean_object* v_00_u03b1_527_, lean_object* v_type_528_, lean_object* v_maxFVars_x3f_529_, lean_object* v_k_530_, lean_object* v_cleanupAnnotations_531_, lean_object* v_whnfType_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_538_; uint8_t v_whnfType_boxed_539_; lean_object* v_res_540_; 
v_cleanupAnnotations_boxed_538_ = lean_unbox(v_cleanupAnnotations_531_);
v_whnfType_boxed_539_ = lean_unbox(v_whnfType_532_);
v_res_540_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(v_00_u03b1_527_, v_type_528_, v_maxFVars_x3f_529_, v_k_530_, v_cleanupAnnotations_boxed_538_, v_whnfType_boxed_539_, v___y_533_, v___y_534_, v___y_535_, v___y_536_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(lean_object* v_xs_541_, lean_object* v_v_542_, lean_object* v_i_543_){
_start:
{
lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_544_ = lean_array_get_size(v_xs_541_);
v___x_545_ = lean_nat_dec_lt(v_i_543_, v___x_544_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; 
lean_dec(v_i_543_);
v___x_546_ = lean_box(0);
return v___x_546_;
}
else
{
lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_547_ = lean_array_fget_borrowed(v_xs_541_, v_i_543_);
v___x_548_ = lean_expr_eqv(v___x_547_, v_v_542_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_549_ = lean_unsigned_to_nat(1u);
v___x_550_ = lean_nat_add(v_i_543_, v___x_549_);
lean_dec(v_i_543_);
v_i_543_ = v___x_550_;
goto _start;
}
else
{
lean_object* v___x_552_; 
v___x_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_552_, 0, v_i_543_);
return v___x_552_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4___boxed(lean_object* v_xs_553_, lean_object* v_v_554_, lean_object* v_i_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(v_xs_553_, v_v_554_, v_i_555_);
lean_dec_ref(v_v_554_);
lean_dec_ref(v_xs_553_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(lean_object* v_xs_557_, lean_object* v_v_558_){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_unsigned_to_nat(0u);
v___x_560_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(v_xs_557_, v_v_558_, v___x_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1___boxed(lean_object* v_xs_561_, lean_object* v_v_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(v_xs_561_, v_v_562_);
lean_dec_ref(v_v_562_);
lean_dec_ref(v_xs_561_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(lean_object* v_xs_564_, lean_object* v_v_565_){
_start:
{
lean_object* v___x_566_; 
v___x_566_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(v_xs_564_, v_v_565_);
if (lean_obj_tag(v___x_566_) == 0)
{
lean_object* v___x_567_; 
v___x_567_ = lean_box(0);
return v___x_567_;
}
else
{
lean_object* v_val_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_575_; 
v_val_568_ = lean_ctor_get(v___x_566_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v___x_566_);
if (v_isSharedCheck_575_ == 0)
{
v___x_570_ = v___x_566_;
v_isShared_571_ = v_isSharedCheck_575_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_val_568_);
lean_dec(v___x_566_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_575_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_573_; 
if (v_isShared_571_ == 0)
{
v___x_573_ = v___x_570_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_val_568_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
return v___x_573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1___boxed(lean_object* v_xs_576_, lean_object* v_v_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(v_xs_576_, v_v_577_);
lean_dec_ref(v_v_577_);
lean_dec_ref(v_xs_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(lean_object* v_upperBound_579_, lean_object* v_val_580_, lean_object* v___x_581_, lean_object* v_fvars_582_, lean_object* v_next_583_, lean_object* v_upperBound_584_, lean_object* v_a_585_, lean_object* v_b_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_a_593_; uint8_t v___x_597_; 
v___x_597_ = lean_nat_dec_lt(v_a_585_, v_upperBound_579_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; 
lean_dec(v_a_585_);
v___x_598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_598_, 0, v_b_586_);
return v___x_598_;
}
else
{
lean_object* v_fst_599_; lean_object* v_snd_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_664_; 
v_fst_599_ = lean_ctor_get(v_b_586_, 0);
v_snd_600_ = lean_ctor_get(v_b_586_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v_b_586_);
if (v_isSharedCheck_664_ == 0)
{
v___x_602_ = v_b_586_;
v_isShared_603_ = v_isSharedCheck_664_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_snd_600_);
lean_inc(v_fst_599_);
lean_dec(v_b_586_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_664_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
uint8_t v___x_604_; 
v___x_604_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_val_580_, v_a_585_);
if (v___x_604_ == 0)
{
lean_object* v___x_606_; 
if (v_isShared_603_ == 0)
{
v___x_606_ = v___x_602_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_fst_599_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_snd_600_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
v_a_593_ = v___x_606_;
goto v___jp_592_;
}
}
else
{
lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_608_ = lean_array_fget_borrowed(v___x_581_, v_a_585_);
v___x_609_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(v_fvars_582_, v___x_608_);
if (lean_obj_tag(v___x_609_) == 1)
{
lean_object* v_val_610_; uint8_t v___x_611_; lean_object* v___x_612_; 
v_val_610_ = lean_ctor_get(v___x_609_, 0);
lean_inc(v_val_610_);
lean_dec_ref_known(v___x_609_, 1);
v___x_611_ = lean_nat_dec_lt(v_next_583_, v_upperBound_584_);
lean_inc(v___y_590_);
lean_inc_ref(v___y_589_);
lean_inc(v___y_588_);
lean_inc_ref(v___y_587_);
lean_inc(v___x_608_);
v___x_612_ = lean_infer_type(v___x_608_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_obj_tag(v___x_612_) == 0)
{
lean_object* v_a_613_; lean_object* v___x_614_; 
v_a_613_ = lean_ctor_get(v___x_612_, 0);
lean_inc(v_a_613_);
lean_dec_ref_known(v___x_612_, 1);
lean_inc(v___y_590_);
lean_inc_ref(v___y_589_);
lean_inc(v___y_588_);
lean_inc_ref(v___y_587_);
v___x_614_ = lean_whnf(v_a_613_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_obj_tag(v___x_614_) == 0)
{
lean_object* v_a_615_; lean_object* v___y_617_; uint8_t v___x_623_; 
v_a_615_ = lean_ctor_get(v___x_614_, 0);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_614_, 1);
v___x_623_ = l_Lean_Expr_isForall(v_a_615_);
lean_dec(v_a_615_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
lean_dec(v_val_610_);
lean_del_object(v___x_602_);
v___x_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_624_, 0, v_fst_599_);
lean_ctor_set(v___x_624_, 1, v_snd_600_);
v_a_593_ = v___x_624_;
goto v___jp_592_;
}
else
{
lean_object* v___x_625_; uint8_t v___x_626_; 
v___x_625_ = lean_array_get_size(v_fst_599_);
v___x_626_ = lean_nat_dec_lt(v_val_610_, v___x_625_);
if (v___x_626_ == 0)
{
lean_dec(v_val_610_);
v___y_617_ = v_fst_599_;
goto v___jp_616_;
}
else
{
lean_object* v_v_627_; uint8_t v_binderInfo_628_; uint8_t v_hasFwdDeps_629_; lean_object* v_backDeps_630_; uint8_t v_isProp_631_; uint8_t v_isDecInst_632_; uint8_t v_isInstance_633_; uint8_t v_dependsOnHigherOrderOutParam_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_644_; 
v_v_627_ = lean_array_fget(v_fst_599_, v_val_610_);
v_binderInfo_628_ = lean_ctor_get_uint8(v_v_627_, sizeof(void*)*1);
v_hasFwdDeps_629_ = lean_ctor_get_uint8(v_v_627_, sizeof(void*)*1 + 1);
v_backDeps_630_ = lean_ctor_get(v_v_627_, 0);
v_isProp_631_ = lean_ctor_get_uint8(v_v_627_, sizeof(void*)*1 + 2);
v_isDecInst_632_ = lean_ctor_get_uint8(v_v_627_, sizeof(void*)*1 + 3);
v_isInstance_633_ = lean_ctor_get_uint8(v_v_627_, sizeof(void*)*1 + 4);
v_dependsOnHigherOrderOutParam_634_ = lean_ctor_get_uint8(v_v_627_, sizeof(void*)*1 + 6);
v_isSharedCheck_644_ = !lean_is_exclusive(v_v_627_);
if (v_isSharedCheck_644_ == 0)
{
v___x_636_ = v_v_627_;
v_isShared_637_ = v_isSharedCheck_644_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_backDeps_630_);
lean_dec(v_v_627_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_644_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; lean_object* v_xs_x27_639_; lean_object* v___x_641_; 
v___x_638_ = lean_box(0);
v_xs_x27_639_ = lean_array_fset(v_fst_599_, v_val_610_, v___x_638_);
if (v_isShared_637_ == 0)
{
v___x_641_ = v___x_636_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_backDeps_630_);
lean_ctor_set_uint8(v_reuseFailAlloc_643_, sizeof(void*)*1, v_binderInfo_628_);
lean_ctor_set_uint8(v_reuseFailAlloc_643_, sizeof(void*)*1 + 1, v_hasFwdDeps_629_);
lean_ctor_set_uint8(v_reuseFailAlloc_643_, sizeof(void*)*1 + 2, v_isProp_631_);
lean_ctor_set_uint8(v_reuseFailAlloc_643_, sizeof(void*)*1 + 3, v_isDecInst_632_);
lean_ctor_set_uint8(v_reuseFailAlloc_643_, sizeof(void*)*1 + 4, v_isInstance_633_);
lean_ctor_set_uint8(v_reuseFailAlloc_643_, sizeof(void*)*1 + 6, v_dependsOnHigherOrderOutParam_634_);
v___x_641_ = v_reuseFailAlloc_643_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___x_642_; 
lean_ctor_set_uint8(v___x_641_, sizeof(void*)*1 + 5, v___x_611_);
v___x_642_ = lean_array_fset(v_xs_x27_639_, v_val_610_, v___x_641_);
lean_dec(v_val_610_);
v___y_617_ = v___x_642_;
goto v___jp_616_;
}
}
}
}
v___jp_616_:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_618_ = l_Lean_Expr_fvarId_x21(v___x_608_);
v___x_619_ = l_Lean_FVarIdSet_insert(v_snd_600_, v___x_618_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 1, v___x_619_);
lean_ctor_set(v___x_602_, 0, v___y_617_);
v___x_621_ = v___x_602_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___y_617_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v___x_619_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
v_a_593_ = v___x_621_;
goto v___jp_592_;
}
}
}
else
{
lean_object* v_a_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_652_; 
lean_dec(v_val_610_);
lean_del_object(v___x_602_);
lean_dec(v_snd_600_);
lean_dec(v_fst_599_);
lean_dec(v_a_585_);
v_a_645_ = lean_ctor_get(v___x_614_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v___x_614_);
if (v_isSharedCheck_652_ == 0)
{
v___x_647_ = v___x_614_;
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_a_645_);
lean_dec(v___x_614_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_650_; 
if (v_isShared_648_ == 0)
{
v___x_650_ = v___x_647_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_a_645_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
}
else
{
lean_object* v_a_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_660_; 
lean_dec(v_val_610_);
lean_del_object(v___x_602_);
lean_dec(v_snd_600_);
lean_dec(v_fst_599_);
lean_dec(v_a_585_);
v_a_653_ = lean_ctor_get(v___x_612_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v___x_612_);
if (v_isSharedCheck_660_ == 0)
{
v___x_655_ = v___x_612_;
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_a_653_);
lean_dec(v___x_612_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
if (v_isShared_656_ == 0)
{
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_a_653_);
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
lean_object* v___x_662_; 
lean_dec(v___x_609_);
if (v_isShared_603_ == 0)
{
v___x_662_ = v___x_602_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_fst_599_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_snd_600_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
v_a_593_ = v___x_662_;
goto v___jp_592_;
}
}
}
}
}
v___jp_592_:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_unsigned_to_nat(1u);
v___x_595_ = lean_nat_add(v_a_585_, v___x_594_);
lean_dec(v_a_585_);
v_a_585_ = v___x_595_;
v_b_586_ = v_a_593_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg___boxed(lean_object* v_upperBound_665_, lean_object* v_val_666_, lean_object* v___x_667_, lean_object* v_fvars_668_, lean_object* v_next_669_, lean_object* v_upperBound_670_, lean_object* v_a_671_, lean_object* v_b_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_665_, v_val_666_, v___x_667_, v_fvars_668_, v_next_669_, v_upperBound_670_, v_a_671_, v_b_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v_upperBound_670_);
lean_dec(v_next_669_);
lean_dec_ref(v_fvars_668_);
lean_dec_ref(v___x_667_);
lean_dec_ref(v_val_666_);
lean_dec(v_upperBound_665_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(lean_object* v_x_682_, lean_object* v_type_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
lean_object* v___x_689_; uint8_t v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_689_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1));
v___x_690_ = l_Lean_Expr_isAppOf(v_type_683_, v___x_689_);
v___x_691_ = lean_box(v___x_690_);
v___x_692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_692_, 0, v___x_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed(lean_object* v_x_693_, lean_object* v_type_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(v_x_693_, v_type_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec_ref(v_type_694_);
lean_dec_ref(v_x_693_);
return v_res_700_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(lean_object* v_snd_701_, lean_object* v_e_702_){
_start:
{
uint8_t v___x_703_; 
v___x_703_ = l_Lean_Expr_isFVar(v_e_702_);
if (v___x_703_ == 0)
{
return v___x_703_;
}
else
{
lean_object* v___x_704_; uint8_t v___x_705_; 
v___x_704_ = l_Lean_Expr_fvarId_x21(v_e_702_);
v___x_705_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v___x_704_, v_snd_701_);
lean_dec(v___x_704_);
return v___x_705_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed(lean_object* v_snd_706_, lean_object* v_e_707_){
_start:
{
uint8_t v_res_708_; lean_object* v_r_709_; 
v_res_708_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(v_snd_706_, v_e_707_);
lean_dec_ref(v_e_707_);
lean_dec(v_snd_706_);
v_r_709_ = lean_box(v_res_708_);
return v_r_709_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_711_; lean_object* v_dummy_712_; 
v___x_711_ = lean_box(0);
v_dummy_712_ = l_Lean_Expr_sort___override(v___x_711_);
return v_dummy_712_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_716_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_717_ = lean_unsigned_to_nat(47u);
v___x_718_ = lean_unsigned_to_nat(107u);
v___x_719_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3));
v___x_720_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2));
v___x_721_ = l_mkPanicMessageWithDecl(v___x_720_, v___x_719_, v___x_718_, v___x_717_, v___x_716_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(lean_object* v_upperBound_722_, lean_object* v_fvars_723_, lean_object* v_a_724_, lean_object* v_b_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_a_732_; uint8_t v___x_736_; 
v___x_736_ = lean_nat_dec_lt(v_a_724_, v_upperBound_722_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
lean_dec(v_a_724_);
v___x_737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_737_, 0, v_b_725_);
return v___x_737_;
}
else
{
lean_object* v_fst_738_; lean_object* v_snd_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_859_; 
v_fst_738_ = lean_ctor_get(v_b_725_, 0);
v_snd_739_ = lean_ctor_get(v_b_725_, 1);
v_isSharedCheck_859_ = !lean_is_exclusive(v_b_725_);
if (v_isSharedCheck_859_ == 0)
{
v___x_741_ = v_b_725_;
v_isShared_742_ = v_isSharedCheck_859_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_snd_739_);
lean_inc(v_fst_738_);
lean_dec(v_b_725_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_859_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___f_743_; lean_object* v___f_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v___f_743_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0));
lean_inc(v_snd_739_);
v___f_744_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_744_, 0, v_snd_739_);
v___x_745_ = lean_array_fget_borrowed(v_fvars_723_, v_a_724_);
v___x_746_ = l_Lean_Meta_getFVarLocalDecl___redArg(v___x_745_, v___y_726_, v___y_728_, v___y_729_);
if (lean_obj_tag(v___x_746_) == 0)
{
lean_object* v_a_747_; lean_object* v___x_748_; lean_object* v___x_749_; uint8_t v___y_751_; lean_object* v___y_752_; uint8_t v___y_753_; uint8_t v___y_833_; 
v_a_747_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_a_747_);
lean_dec_ref_known(v___x_746_, 1);
v___x_748_ = l_Lean_LocalDecl_type(v_a_747_);
lean_inc_ref(v___x_748_);
v___x_749_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_723_, v___x_748_);
if (lean_obj_tag(v_snd_739_) == 0)
{
lean_object* v___x_848_; 
v___x_848_ = lean_find_expr(v___f_744_, v___x_748_);
lean_dec_ref(v___f_744_);
if (lean_obj_tag(v___x_848_) == 0)
{
uint8_t v___x_849_; 
v___x_849_ = 0;
v___y_833_ = v___x_849_;
goto v___jp_832_;
}
else
{
lean_dec_ref_known(v___x_848_, 1);
v___y_833_ = v___x_736_;
goto v___jp_832_;
}
}
else
{
uint8_t v___x_850_; 
lean_dec_ref(v___f_744_);
v___x_850_ = 0;
v___y_833_ = v___x_850_;
goto v___jp_832_;
}
v___jp_750_:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_738_, v___x_749_);
lean_inc_ref(v___x_748_);
v___x_755_ = l_Lean_Meta_isProp(v___x_748_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_obj_tag(v___x_755_) == 0)
{
lean_object* v_a_756_; uint8_t v___x_757_; lean_object* v___x_758_; 
v_a_756_ = lean_ctor_get(v___x_755_, 0);
lean_inc(v_a_756_);
lean_dec_ref_known(v___x_755_, 1);
v___x_757_ = 0;
lean_inc_ref(v___x_748_);
v___x_758_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v___x_748_, v___f_743_, v___x_757_, v___x_757_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_obj_tag(v___x_758_) == 0)
{
lean_object* v_a_759_; uint8_t v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; uint8_t v___x_763_; lean_object* v___x_764_; 
v_a_759_ = lean_ctor_get(v___x_758_, 0);
lean_inc(v_a_759_);
lean_dec_ref_known(v___x_758_, 1);
v___x_760_ = l_Lean_LocalDecl_binderInfo(v_a_747_);
lean_dec(v_a_747_);
v___x_761_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v___x_761_, 0, v___x_749_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1, v___x_760_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1 + 1, v___x_757_);
v___x_762_ = lean_unbox(v_a_756_);
lean_dec(v_a_756_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1 + 2, v___x_762_);
v___x_763_ = lean_unbox(v_a_759_);
lean_dec(v_a_759_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1 + 3, v___x_763_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1 + 4, v___y_753_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1 + 5, v___x_757_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1 + 6, v___y_751_);
v___x_764_ = lean_array_push(v___x_754_, v___x_761_);
if (v___y_753_ == 0)
{
lean_object* v___x_766_; 
lean_dec(v___y_752_);
lean_dec_ref(v___x_748_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_764_);
v___x_766_ = v___x_741_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_snd_739_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
v_a_732_ = v___x_766_;
goto v___jp_731_;
}
}
else
{
if (lean_obj_tag(v___y_752_) == 1)
{
lean_object* v_val_768_; lean_object* v___x_769_; lean_object* v_env_770_; lean_object* v___x_771_; 
v_val_768_ = lean_ctor_get(v___y_752_, 0);
lean_inc(v_val_768_);
lean_dec_ref_known(v___y_752_, 1);
v___x_769_ = lean_st_ref_get(v___y_729_);
v_env_770_ = lean_ctor_get(v___x_769_, 0);
lean_inc_ref(v_env_770_);
lean_dec(v___x_769_);
v___x_771_ = l_Lean_getOutParamPositions_x3f(v_env_770_, v_val_768_);
lean_dec(v_val_768_);
if (lean_obj_tag(v___x_771_) == 1)
{
lean_object* v_val_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v_val_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_val_772_);
lean_dec_ref_known(v___x_771_, 1);
v___x_773_ = lean_array_get_size(v_val_772_);
v___x_774_ = lean_unsigned_to_nat(0u);
v___x_775_ = lean_nat_dec_eq(v___x_773_, v___x_774_);
if (v___x_775_ == 0)
{
lean_object* v_dummy_776_; lean_object* v_nargs_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_784_; 
v_dummy_776_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1);
v_nargs_777_ = l_Lean_Expr_getAppNumArgs(v___x_748_);
lean_inc(v_nargs_777_);
v___x_778_ = lean_mk_array(v_nargs_777_, v_dummy_776_);
v___x_779_ = lean_unsigned_to_nat(1u);
v___x_780_ = lean_nat_sub(v_nargs_777_, v___x_779_);
lean_dec(v_nargs_777_);
v___x_781_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_748_, v___x_778_, v___x_780_);
v___x_782_ = lean_array_get_size(v___x_781_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_764_);
v___x_784_ = v___x_741_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_snd_739_);
v___x_784_ = v_reuseFailAlloc_796_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
lean_object* v___x_785_; 
v___x_785_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v___x_782_, v_val_772_, v___x_781_, v_fvars_723_, v_a_724_, v_upperBound_722_, v___x_774_, v___x_784_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
lean_dec_ref(v___x_781_);
lean_dec(v_val_772_);
if (lean_obj_tag(v___x_785_) == 0)
{
lean_object* v_a_786_; lean_object* v_fst_787_; lean_object* v_snd_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
v_a_786_ = lean_ctor_get(v___x_785_, 0);
lean_inc(v_a_786_);
lean_dec_ref_known(v___x_785_, 1);
v_fst_787_ = lean_ctor_get(v_a_786_, 0);
v_snd_788_ = lean_ctor_get(v_a_786_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v_a_786_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v_a_786_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_snd_788_);
lean_inc(v_fst_787_);
lean_dec(v_a_786_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_fst_787_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_snd_788_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
v_a_732_ = v___x_793_;
goto v___jp_731_;
}
}
}
else
{
lean_dec(v_a_724_);
return v___x_785_;
}
}
}
else
{
lean_object* v___x_798_; 
lean_dec(v_val_772_);
lean_dec_ref(v___x_748_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_764_);
v___x_798_ = v___x_741_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_snd_739_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
v_a_732_ = v___x_798_;
goto v___jp_731_;
}
}
}
else
{
lean_object* v___x_801_; 
lean_dec(v___x_771_);
lean_dec_ref(v___x_748_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_764_);
v___x_801_ = v___x_741_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v_snd_739_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
v_a_732_ = v___x_801_;
goto v___jp_731_;
}
}
}
else
{
lean_object* v___x_803_; lean_object* v___x_804_; 
lean_dec(v___y_752_);
lean_dec_ref(v___x_748_);
v___x_803_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5);
v___x_804_ = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v___x_803_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_obj_tag(v___x_804_) == 0)
{
lean_object* v___x_806_; 
lean_dec_ref_known(v___x_804_, 1);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_764_);
v___x_806_ = v___x_741_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_807_, 1, v_snd_739_);
v___x_806_ = v_reuseFailAlloc_807_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
v_a_732_ = v___x_806_;
goto v___jp_731_;
}
}
else
{
lean_object* v_a_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_815_; 
lean_dec_ref(v___x_764_);
lean_del_object(v___x_741_);
lean_dec(v_snd_739_);
lean_dec(v_a_724_);
v_a_808_ = lean_ctor_get(v___x_804_, 0);
v_isSharedCheck_815_ = !lean_is_exclusive(v___x_804_);
if (v_isSharedCheck_815_ == 0)
{
v___x_810_ = v___x_804_;
v_isShared_811_ = v_isSharedCheck_815_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_a_808_);
lean_dec(v___x_804_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_815_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v___x_813_; 
if (v_isShared_811_ == 0)
{
v___x_813_ = v___x_810_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_a_808_);
v___x_813_ = v_reuseFailAlloc_814_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
return v___x_813_;
}
}
}
}
}
}
else
{
lean_object* v_a_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_823_; 
lean_dec(v_a_756_);
lean_dec_ref(v___x_754_);
lean_dec(v___y_752_);
lean_dec_ref(v___x_749_);
lean_dec_ref(v___x_748_);
lean_dec(v_a_747_);
lean_del_object(v___x_741_);
lean_dec(v_snd_739_);
lean_dec(v_a_724_);
v_a_816_ = lean_ctor_get(v___x_758_, 0);
v_isSharedCheck_823_ = !lean_is_exclusive(v___x_758_);
if (v_isSharedCheck_823_ == 0)
{
v___x_818_ = v___x_758_;
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_a_816_);
lean_dec(v___x_758_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_821_; 
if (v_isShared_819_ == 0)
{
v___x_821_ = v___x_818_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_a_816_);
v___x_821_ = v_reuseFailAlloc_822_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
return v___x_821_;
}
}
}
}
else
{
lean_object* v_a_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_831_; 
lean_dec_ref(v___x_754_);
lean_dec(v___y_752_);
lean_dec_ref(v___x_749_);
lean_dec_ref(v___x_748_);
lean_dec(v_a_747_);
lean_del_object(v___x_741_);
lean_dec(v_snd_739_);
lean_dec(v_a_724_);
v_a_824_ = lean_ctor_get(v___x_755_, 0);
v_isSharedCheck_831_ = !lean_is_exclusive(v___x_755_);
if (v_isSharedCheck_831_ == 0)
{
v___x_826_ = v___x_755_;
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_a_824_);
lean_dec(v___x_755_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_829_; 
if (v_isShared_827_ == 0)
{
v___x_829_ = v___x_826_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_a_824_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
v___jp_832_:
{
lean_object* v___x_834_; 
lean_inc_ref(v___x_748_);
v___x_834_ = l_Lean_Meta_isClass_x3f(v___x_748_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_obj_tag(v___x_834_) == 0)
{
lean_object* v_a_835_; 
v_a_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_835_);
lean_dec_ref_known(v___x_834_, 1);
if (lean_obj_tag(v_a_835_) == 0)
{
uint8_t v___x_836_; 
v___x_836_ = 0;
v___y_751_ = v___y_833_;
v___y_752_ = v_a_835_;
v___y_753_ = v___x_836_;
goto v___jp_750_;
}
else
{
uint8_t v___x_837_; uint8_t v___x_838_; 
v___x_837_ = l_Lean_LocalDecl_binderInfo(v_a_747_);
v___x_838_ = l_Lean_BinderInfo_isExplicit(v___x_837_);
if (v___x_838_ == 0)
{
v___y_751_ = v___y_833_;
v___y_752_ = v_a_835_;
v___y_753_ = v___x_736_;
goto v___jp_750_;
}
else
{
uint8_t v___x_839_; 
v___x_839_ = 0;
v___y_751_ = v___y_833_;
v___y_752_ = v_a_835_;
v___y_753_ = v___x_839_;
goto v___jp_750_;
}
}
}
else
{
lean_object* v_a_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_847_; 
lean_dec_ref(v___x_749_);
lean_dec_ref(v___x_748_);
lean_dec(v_a_747_);
lean_del_object(v___x_741_);
lean_dec(v_snd_739_);
lean_dec(v_fst_738_);
lean_dec(v_a_724_);
v_a_840_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_847_ == 0)
{
v___x_842_ = v___x_834_;
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_a_840_);
lean_dec(v___x_834_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_845_; 
if (v_isShared_843_ == 0)
{
v___x_845_ = v___x_842_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_a_840_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
}
}
else
{
lean_object* v_a_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_858_; 
lean_dec_ref(v___f_744_);
lean_del_object(v___x_741_);
lean_dec(v_snd_739_);
lean_dec(v_fst_738_);
lean_dec(v_a_724_);
v_a_851_ = lean_ctor_get(v___x_746_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_858_ == 0)
{
v___x_853_ = v___x_746_;
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_a_851_);
lean_dec(v___x_746_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_856_; 
if (v_isShared_854_ == 0)
{
v___x_856_ = v___x_853_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_a_851_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
}
v___jp_731_:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = lean_unsigned_to_nat(1u);
v___x_734_ = lean_nat_add(v_a_724_, v___x_733_);
lean_dec(v_a_724_);
v_a_724_ = v___x_734_;
v_b_725_ = v_a_732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___boxed(lean_object* v_upperBound_860_, lean_object* v_fvars_861_, lean_object* v_a_862_, lean_object* v_b_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_860_, v_fvars_861_, v_a_862_, v_b_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec_ref(v_fvars_861_);
lean_dec(v_upperBound_860_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(lean_object* v___x_872_, lean_object* v_fvars_873_, lean_object* v_type_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_880_ = lean_array_get_size(v_fvars_873_);
v___x_881_ = lean_unsigned_to_nat(0u);
v___x_882_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0));
v___x_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_882_);
lean_ctor_set(v___x_883_, 1, v___x_872_);
v___x_884_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v___x_880_, v_fvars_873_, v___x_881_, v___x_883_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
if (lean_obj_tag(v___x_884_) == 0)
{
lean_object* v_a_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_903_; 
v_a_885_ = lean_ctor_get(v___x_884_, 0);
v_isSharedCheck_903_ = !lean_is_exclusive(v___x_884_);
if (v_isSharedCheck_903_ == 0)
{
v___x_887_ = v___x_884_;
v_isShared_888_ = v_isSharedCheck_903_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_a_885_);
lean_dec(v___x_884_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_903_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v_fst_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_901_; 
v_fst_889_ = lean_ctor_get(v_a_885_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v_a_885_);
if (v_isSharedCheck_901_ == 0)
{
lean_object* v_unused_902_; 
v_unused_902_ = lean_ctor_get(v_a_885_, 1);
lean_dec(v_unused_902_);
v___x_891_ = v_a_885_;
v_isShared_892_ = v_isSharedCheck_901_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_fst_889_);
lean_dec(v_a_885_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_901_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_896_; 
v___x_893_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_873_, v_type_874_);
v___x_894_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_889_, v___x_893_);
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 1, v___x_893_);
lean_ctor_set(v___x_891_, 0, v___x_894_);
v___x_896_ = v___x_891_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_894_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v___x_893_);
v___x_896_ = v_reuseFailAlloc_900_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
lean_object* v___x_898_; 
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 0, v___x_896_);
v___x_898_ = v___x_887_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_896_);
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
else
{
lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_911_; 
lean_dec_ref(v_type_874_);
v_a_904_ = lean_ctor_get(v___x_884_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_884_);
if (v_isSharedCheck_911_ == 0)
{
v___x_906_ = v___x_884_;
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_dec(v___x_884_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_904_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed(lean_object* v___x_912_, lean_object* v_fvars_913_, lean_object* v_type_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(v___x_912_, v_fvars_913_, v_type_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec_ref(v_fvars_913_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(lean_object* v_fn_921_, lean_object* v_maxArgs_x3f_922_, lean_object* v___f_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
lean_object* v___y_930_; lean_object* v___x_947_; 
lean_inc(v___y_927_);
lean_inc_ref(v___y_926_);
lean_inc(v___y_925_);
lean_inc_ref(v___y_924_);
v___x_947_ = lean_infer_type(v_fn_921_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
if (lean_obj_tag(v___x_947_) == 0)
{
lean_object* v_a_948_; lean_object* v___x_949_; uint8_t v_transparency_950_; uint8_t v___x_951_; uint8_t v___x_952_; uint8_t v___x_953_; 
v_a_948_ = lean_ctor_get(v___x_947_, 0);
lean_inc(v_a_948_);
lean_dec_ref_known(v___x_947_, 1);
v___x_949_ = l_Lean_Meta_Context_config(v___y_924_);
v_transparency_950_ = lean_ctor_get_uint8(v___x_949_, 9);
lean_dec_ref(v___x_949_);
v___x_951_ = 1;
v___x_952_ = 0;
v___x_953_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_950_, v___x_951_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_948_, v_maxArgs_x3f_922_, v___f_923_, v___x_952_, v___x_952_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
v___y_930_ = v___x_954_;
goto v___jp_929_;
}
else
{
lean_object* v_keyedConfig_955_; uint8_t v_trackZetaDelta_956_; lean_object* v_zetaDeltaSet_957_; lean_object* v_lctx_958_; lean_object* v_localInstances_959_; lean_object* v_defEqCtx_x3f_960_; lean_object* v_synthPendingDepth_961_; lean_object* v_customCanUnfoldPredicate_x3f_962_; uint8_t v_univApprox_963_; uint8_t v_inTypeClassResolution_964_; uint8_t v_cacheInferType_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_974_; 
v_keyedConfig_955_ = lean_ctor_get(v___y_924_, 0);
v_trackZetaDelta_956_ = lean_ctor_get_uint8(v___y_924_, sizeof(void*)*7);
v_zetaDeltaSet_957_ = lean_ctor_get(v___y_924_, 1);
v_lctx_958_ = lean_ctor_get(v___y_924_, 2);
v_localInstances_959_ = lean_ctor_get(v___y_924_, 3);
v_defEqCtx_x3f_960_ = lean_ctor_get(v___y_924_, 4);
v_synthPendingDepth_961_ = lean_ctor_get(v___y_924_, 5);
v_customCanUnfoldPredicate_x3f_962_ = lean_ctor_get(v___y_924_, 6);
v_univApprox_963_ = lean_ctor_get_uint8(v___y_924_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_964_ = lean_ctor_get_uint8(v___y_924_, sizeof(void*)*7 + 2);
v_cacheInferType_965_ = lean_ctor_get_uint8(v___y_924_, sizeof(void*)*7 + 3);
v_isSharedCheck_974_ = !lean_is_exclusive(v___y_924_);
if (v_isSharedCheck_974_ == 0)
{
v___x_967_ = v___y_924_;
v_isShared_968_ = v_isSharedCheck_974_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_962_);
lean_inc(v_synthPendingDepth_961_);
lean_inc(v_defEqCtx_x3f_960_);
lean_inc(v_localInstances_959_);
lean_inc(v_lctx_958_);
lean_inc(v_zetaDeltaSet_957_);
lean_inc(v_keyedConfig_955_);
lean_dec(v___y_924_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_974_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_971_; 
v___x_969_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_951_, v_keyedConfig_955_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 0, v___x_969_);
v___x_971_ = v___x_967_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_zetaDeltaSet_957_);
lean_ctor_set(v_reuseFailAlloc_973_, 2, v_lctx_958_);
lean_ctor_set(v_reuseFailAlloc_973_, 3, v_localInstances_959_);
lean_ctor_set(v_reuseFailAlloc_973_, 4, v_defEqCtx_x3f_960_);
lean_ctor_set(v_reuseFailAlloc_973_, 5, v_synthPendingDepth_961_);
lean_ctor_set(v_reuseFailAlloc_973_, 6, v_customCanUnfoldPredicate_x3f_962_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*7, v_trackZetaDelta_956_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*7 + 1, v_univApprox_963_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*7 + 2, v_inTypeClassResolution_964_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*7 + 3, v_cacheInferType_965_);
v___x_971_ = v_reuseFailAlloc_973_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_948_, v_maxArgs_x3f_922_, v___f_923_, v___x_952_, v___x_952_, v___x_971_, v___y_925_, v___y_926_, v___y_927_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___x_971_);
v___y_930_ = v___x_972_;
goto v___jp_929_;
}
}
}
}
else
{
lean_object* v_a_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_982_; 
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec_ref(v___f_923_);
lean_dec(v_maxArgs_x3f_922_);
v_a_975_ = lean_ctor_get(v___x_947_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___x_947_);
if (v_isSharedCheck_982_ == 0)
{
v___x_977_ = v___x_947_;
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_a_975_);
lean_dec(v___x_947_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_980_; 
if (v_isShared_978_ == 0)
{
v___x_980_ = v___x_977_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_a_975_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
v___jp_929_:
{
if (lean_obj_tag(v___y_930_) == 0)
{
lean_object* v_a_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_938_; 
v_a_931_ = lean_ctor_get(v___y_930_, 0);
v_isSharedCheck_938_ = !lean_is_exclusive(v___y_930_);
if (v_isSharedCheck_938_ == 0)
{
v___x_933_ = v___y_930_;
v_isShared_934_ = v_isSharedCheck_938_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_a_931_);
lean_dec(v___y_930_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_938_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_936_; 
if (v_isShared_934_ == 0)
{
v___x_936_ = v___x_933_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_a_931_);
v___x_936_ = v_reuseFailAlloc_937_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
return v___x_936_;
}
}
}
else
{
lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_946_; 
v_a_939_ = lean_ctor_get(v___y_930_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___y_930_);
if (v_isSharedCheck_946_ == 0)
{
v___x_941_ = v___y_930_;
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___y_930_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_944_; 
if (v_isShared_942_ == 0)
{
v___x_944_ = v___x_941_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_a_939_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed(lean_object* v_fn_983_, lean_object* v_maxArgs_x3f_984_, lean_object* v___f_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_983_, v_maxArgs_x3f_984_, v___f_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(lean_object* v_x_992_, lean_object* v_x_993_, lean_object* v_x_994_, lean_object* v_x_995_){
_start:
{
lean_object* v_ks_996_; lean_object* v_vs_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1021_; 
v_ks_996_ = lean_ctor_get(v_x_992_, 0);
v_vs_997_ = lean_ctor_get(v_x_992_, 1);
v_isSharedCheck_1021_ = !lean_is_exclusive(v_x_992_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_999_ = v_x_992_;
v_isShared_1000_ = v_isSharedCheck_1021_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_vs_997_);
lean_inc(v_ks_996_);
lean_dec(v_x_992_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1021_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_1001_ = lean_array_get_size(v_ks_996_);
v___x_1002_ = lean_nat_dec_lt(v_x_993_, v___x_1001_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1006_; 
lean_dec(v_x_993_);
v___x_1003_ = lean_array_push(v_ks_996_, v_x_994_);
v___x_1004_ = lean_array_push(v_vs_997_, v_x_995_);
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 1, v___x_1004_);
lean_ctor_set(v___x_999_, 0, v___x_1003_);
v___x_1006_ = v___x_999_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1003_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
else
{
lean_object* v_k_x27_1008_; uint8_t v___x_1009_; 
v_k_x27_1008_ = lean_array_fget_borrowed(v_ks_996_, v_x_993_);
v___x_1009_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_994_, v_k_x27_1008_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1011_; 
if (v_isShared_1000_ == 0)
{
v___x_1011_ = v___x_999_;
goto v_reusejp_1010_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_ks_996_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_vs_997_);
v___x_1011_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1010_;
}
v_reusejp_1010_:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = lean_unsigned_to_nat(1u);
v___x_1013_ = lean_nat_add(v_x_993_, v___x_1012_);
lean_dec(v_x_993_);
v_x_992_ = v___x_1011_;
v_x_993_ = v___x_1013_;
goto _start;
}
}
else
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1019_; 
v___x_1016_ = lean_array_fset(v_ks_996_, v_x_993_, v_x_994_);
v___x_1017_ = lean_array_fset(v_vs_997_, v_x_993_, v_x_995_);
lean_dec(v_x_993_);
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 1, v___x_1017_);
lean_ctor_set(v___x_999_, 0, v___x_1016_);
v___x_1019_ = v___x_999_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1020_, 1, v___x_1017_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
return v___x_1019_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(lean_object* v_n_1022_, lean_object* v_k_1023_, lean_object* v_v_1024_){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1025_ = lean_unsigned_to_nat(0u);
v___x_1026_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_n_1022_, v___x_1025_, v_k_1023_, v_v_1024_);
return v___x_1026_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0(void){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(lean_object* v_x_1028_, size_t v_x_1029_, size_t v_x_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_){
_start:
{
if (lean_obj_tag(v_x_1028_) == 0)
{
lean_object* v_es_1033_; size_t v___x_1034_; size_t v___x_1035_; lean_object* v_j_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; 
v_es_1033_ = lean_ctor_get(v_x_1028_, 0);
v___x_1034_ = ((size_t)31ULL);
v___x_1035_ = lean_usize_land(v_x_1029_, v___x_1034_);
v_j_1036_ = lean_usize_to_nat(v___x_1035_);
v___x_1037_ = lean_array_get_size(v_es_1033_);
v___x_1038_ = lean_nat_dec_lt(v_j_1036_, v___x_1037_);
if (v___x_1038_ == 0)
{
lean_dec(v_j_1036_);
lean_dec(v_x_1032_);
lean_dec_ref(v_x_1031_);
return v_x_1028_;
}
else
{
lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1077_; 
lean_inc_ref(v_es_1033_);
v_isSharedCheck_1077_ = !lean_is_exclusive(v_x_1028_);
if (v_isSharedCheck_1077_ == 0)
{
lean_object* v_unused_1078_; 
v_unused_1078_ = lean_ctor_get(v_x_1028_, 0);
lean_dec(v_unused_1078_);
v___x_1040_ = v_x_1028_;
v_isShared_1041_ = v_isSharedCheck_1077_;
goto v_resetjp_1039_;
}
else
{
lean_dec(v_x_1028_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1077_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v_v_1042_; lean_object* v___x_1043_; lean_object* v_xs_x27_1044_; lean_object* v___y_1046_; 
v_v_1042_ = lean_array_fget(v_es_1033_, v_j_1036_);
v___x_1043_ = lean_box(0);
v_xs_x27_1044_ = lean_array_fset(v_es_1033_, v_j_1036_, v___x_1043_);
switch(lean_obj_tag(v_v_1042_))
{
case 0:
{
lean_object* v_key_1051_; lean_object* v_val_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1062_; 
v_key_1051_ = lean_ctor_get(v_v_1042_, 0);
v_val_1052_ = lean_ctor_get(v_v_1042_, 1);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_v_1042_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1054_ = v_v_1042_;
v_isShared_1055_ = v_isSharedCheck_1062_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_val_1052_);
lean_inc(v_key_1051_);
lean_dec(v_v_1042_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1062_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
uint8_t v___x_1056_; 
v___x_1056_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_1031_, v_key_1051_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
lean_del_object(v___x_1054_);
v___x_1057_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1051_, v_val_1052_, v_x_1031_, v_x_1032_);
v___x_1058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
v___y_1046_ = v___x_1058_;
goto v___jp_1045_;
}
else
{
lean_object* v___x_1060_; 
lean_dec(v_val_1052_);
lean_dec(v_key_1051_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 1, v_x_1032_);
lean_ctor_set(v___x_1054_, 0, v_x_1031_);
v___x_1060_ = v___x_1054_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_x_1031_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_x_1032_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
v___y_1046_ = v___x_1060_;
goto v___jp_1045_;
}
}
}
}
case 1:
{
lean_object* v_node_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1075_; 
v_node_1063_ = lean_ctor_get(v_v_1042_, 0);
v_isSharedCheck_1075_ = !lean_is_exclusive(v_v_1042_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1065_ = v_v_1042_;
v_isShared_1066_ = v_isSharedCheck_1075_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_node_1063_);
lean_dec(v_v_1042_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1075_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
size_t v___x_1067_; size_t v___x_1068_; size_t v___x_1069_; size_t v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1073_; 
v___x_1067_ = ((size_t)5ULL);
v___x_1068_ = lean_usize_shift_right(v_x_1029_, v___x_1067_);
v___x_1069_ = ((size_t)1ULL);
v___x_1070_ = lean_usize_add(v_x_1030_, v___x_1069_);
v___x_1071_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_node_1063_, v___x_1068_, v___x_1070_, v_x_1031_, v_x_1032_);
if (v_isShared_1066_ == 0)
{
lean_ctor_set(v___x_1065_, 0, v___x_1071_);
v___x_1073_ = v___x_1065_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___x_1071_);
v___x_1073_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
v___y_1046_ = v___x_1073_;
goto v___jp_1045_;
}
}
}
default: 
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1076_, 0, v_x_1031_);
lean_ctor_set(v___x_1076_, 1, v_x_1032_);
v___y_1046_ = v___x_1076_;
goto v___jp_1045_;
}
}
v___jp_1045_:
{
lean_object* v___x_1047_; lean_object* v___x_1049_; 
v___x_1047_ = lean_array_fset(v_xs_x27_1044_, v_j_1036_, v___y_1046_);
lean_dec(v_j_1036_);
if (v_isShared_1041_ == 0)
{
lean_ctor_set(v___x_1040_, 0, v___x_1047_);
v___x_1049_ = v___x_1040_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
}
}
}
else
{
lean_object* v_ks_1079_; lean_object* v_vs_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1098_; 
v_ks_1079_ = lean_ctor_get(v_x_1028_, 0);
v_vs_1080_ = lean_ctor_get(v_x_1028_, 1);
v_isSharedCheck_1098_ = !lean_is_exclusive(v_x_1028_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1082_ = v_x_1028_;
v_isShared_1083_ = v_isSharedCheck_1098_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_vs_1080_);
lean_inc(v_ks_1079_);
lean_dec(v_x_1028_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1098_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1085_; 
if (v_isShared_1083_ == 0)
{
v___x_1085_ = v___x_1082_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_ks_1079_);
lean_ctor_set(v_reuseFailAlloc_1097_, 1, v_vs_1080_);
v___x_1085_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
lean_object* v_newNode_1086_; size_t v___x_1087_; uint8_t v___x_1088_; 
v_newNode_1086_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v___x_1085_, v_x_1031_, v_x_1032_);
v___x_1087_ = ((size_t)7ULL);
v___x_1088_ = lean_usize_dec_le(v___x_1087_, v_x_1030_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
v___x_1089_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1086_);
v___x_1090_ = lean_unsigned_to_nat(4u);
v___x_1091_ = lean_nat_dec_lt(v___x_1089_, v___x_1090_);
lean_dec(v___x_1089_);
if (v___x_1091_ == 0)
{
lean_object* v_ks_1092_; lean_object* v_vs_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v_ks_1092_ = lean_ctor_get(v_newNode_1086_, 0);
lean_inc_ref(v_ks_1092_);
v_vs_1093_ = lean_ctor_get(v_newNode_1086_, 1);
lean_inc_ref(v_vs_1093_);
lean_dec_ref(v_newNode_1086_);
v___x_1094_ = lean_unsigned_to_nat(0u);
v___x_1095_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1096_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_x_1030_, v_ks_1092_, v_vs_1093_, v___x_1094_, v___x_1095_);
lean_dec_ref(v_vs_1093_);
lean_dec_ref(v_ks_1092_);
return v___x_1096_;
}
else
{
return v_newNode_1086_;
}
}
else
{
return v_newNode_1086_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(size_t v_depth_1099_, lean_object* v_keys_1100_, lean_object* v_vals_1101_, lean_object* v_i_1102_, lean_object* v_entries_1103_){
_start:
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = lean_array_get_size(v_keys_1100_);
v___x_1105_ = lean_nat_dec_lt(v_i_1102_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_dec(v_i_1102_);
return v_entries_1103_;
}
else
{
lean_object* v_k_1106_; lean_object* v_v_1107_; uint64_t v___x_1108_; size_t v_h_1109_; size_t v___x_1110_; lean_object* v___x_1111_; size_t v___x_1112_; size_t v___x_1113_; size_t v___x_1114_; size_t v_h_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; 
v_k_1106_ = lean_array_fget_borrowed(v_keys_1100_, v_i_1102_);
v_v_1107_ = lean_array_fget_borrowed(v_vals_1101_, v_i_1102_);
v___x_1108_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_k_1106_);
v_h_1109_ = lean_uint64_to_usize(v___x_1108_);
v___x_1110_ = ((size_t)5ULL);
v___x_1111_ = lean_unsigned_to_nat(1u);
v___x_1112_ = ((size_t)1ULL);
v___x_1113_ = lean_usize_sub(v_depth_1099_, v___x_1112_);
v___x_1114_ = lean_usize_mul(v___x_1110_, v___x_1113_);
v_h_1115_ = lean_usize_shift_right(v_h_1109_, v___x_1114_);
v___x_1116_ = lean_nat_add(v_i_1102_, v___x_1111_);
lean_dec(v_i_1102_);
lean_inc(v_v_1107_);
lean_inc(v_k_1106_);
v___x_1117_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_entries_1103_, v_h_1115_, v_depth_1099_, v_k_1106_, v_v_1107_);
v_i_1102_ = v___x_1116_;
v_entries_1103_ = v___x_1117_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg___boxed(lean_object* v_depth_1119_, lean_object* v_keys_1120_, lean_object* v_vals_1121_, lean_object* v_i_1122_, lean_object* v_entries_1123_){
_start:
{
size_t v_depth_boxed_1124_; lean_object* v_res_1125_; 
v_depth_boxed_1124_ = lean_unbox_usize(v_depth_1119_);
lean_dec(v_depth_1119_);
v_res_1125_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_boxed_1124_, v_keys_1120_, v_vals_1121_, v_i_1122_, v_entries_1123_);
lean_dec_ref(v_vals_1121_);
lean_dec_ref(v_keys_1120_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___boxed(lean_object* v_x_1126_, lean_object* v_x_1127_, lean_object* v_x_1128_, lean_object* v_x_1129_, lean_object* v_x_1130_){
_start:
{
size_t v_x_11731__boxed_1131_; size_t v_x_11732__boxed_1132_; lean_object* v_res_1133_; 
v_x_11731__boxed_1131_ = lean_unbox_usize(v_x_1127_);
lean_dec(v_x_1127_);
v_x_11732__boxed_1132_ = lean_unbox_usize(v_x_1128_);
lean_dec(v_x_1128_);
v_res_1133_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1126_, v_x_11731__boxed_1131_, v_x_11732__boxed_1132_, v_x_1129_, v_x_1130_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(lean_object* v_x_1134_, lean_object* v_x_1135_, lean_object* v_x_1136_){
_start:
{
uint64_t v___x_1137_; size_t v___x_1138_; size_t v___x_1139_; lean_object* v___x_1140_; 
v___x_1137_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1135_);
v___x_1138_ = lean_uint64_to_usize(v___x_1137_);
v___x_1139_ = ((size_t)1ULL);
v___x_1140_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1134_, v___x_1138_, v___x_1139_, v_x_1135_, v_x_1136_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(lean_object* v_keys_1141_, lean_object* v_vals_1142_, lean_object* v_i_1143_, lean_object* v_k_1144_){
_start:
{
lean_object* v___x_1145_; uint8_t v___x_1146_; 
v___x_1145_ = lean_array_get_size(v_keys_1141_);
v___x_1146_ = lean_nat_dec_lt(v_i_1143_, v___x_1145_);
if (v___x_1146_ == 0)
{
lean_object* v___x_1147_; 
lean_dec(v_i_1143_);
v___x_1147_ = lean_box(0);
return v___x_1147_;
}
else
{
lean_object* v_k_x27_1148_; uint8_t v___x_1149_; 
v_k_x27_1148_ = lean_array_fget_borrowed(v_keys_1141_, v_i_1143_);
v___x_1149_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_k_1144_, v_k_x27_1148_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = lean_unsigned_to_nat(1u);
v___x_1151_ = lean_nat_add(v_i_1143_, v___x_1150_);
lean_dec(v_i_1143_);
v_i_1143_ = v___x_1151_;
goto _start;
}
else
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_array_fget_borrowed(v_vals_1142_, v_i_1143_);
lean_dec(v_i_1143_);
lean_inc(v___x_1153_);
v___x_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
return v___x_1154_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg___boxed(lean_object* v_keys_1155_, lean_object* v_vals_1156_, lean_object* v_i_1157_, lean_object* v_k_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_1155_, v_vals_1156_, v_i_1157_, v_k_1158_);
lean_dec_ref(v_k_1158_);
lean_dec_ref(v_vals_1156_);
lean_dec_ref(v_keys_1155_);
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(lean_object* v_x_1160_, size_t v_x_1161_, lean_object* v_x_1162_){
_start:
{
if (lean_obj_tag(v_x_1160_) == 0)
{
lean_object* v_es_1163_; lean_object* v___x_1164_; size_t v___x_1165_; size_t v___x_1166_; lean_object* v_j_1167_; lean_object* v___x_1168_; 
v_es_1163_ = lean_ctor_get(v_x_1160_, 0);
v___x_1164_ = lean_box(2);
v___x_1165_ = ((size_t)31ULL);
v___x_1166_ = lean_usize_land(v_x_1161_, v___x_1165_);
v_j_1167_ = lean_usize_to_nat(v___x_1166_);
v___x_1168_ = lean_array_get_borrowed(v___x_1164_, v_es_1163_, v_j_1167_);
lean_dec(v_j_1167_);
switch(lean_obj_tag(v___x_1168_))
{
case 0:
{
lean_object* v_key_1169_; lean_object* v_val_1170_; uint8_t v___x_1171_; 
v_key_1169_ = lean_ctor_get(v___x_1168_, 0);
v_val_1170_ = lean_ctor_get(v___x_1168_, 1);
v___x_1171_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_1162_, v_key_1169_);
if (v___x_1171_ == 0)
{
lean_object* v___x_1172_; 
v___x_1172_ = lean_box(0);
return v___x_1172_;
}
else
{
lean_object* v___x_1173_; 
lean_inc(v_val_1170_);
v___x_1173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1173_, 0, v_val_1170_);
return v___x_1173_;
}
}
case 1:
{
lean_object* v_node_1174_; size_t v___x_1175_; size_t v___x_1176_; 
v_node_1174_ = lean_ctor_get(v___x_1168_, 0);
v___x_1175_ = ((size_t)5ULL);
v___x_1176_ = lean_usize_shift_right(v_x_1161_, v___x_1175_);
v_x_1160_ = v_node_1174_;
v_x_1161_ = v___x_1176_;
goto _start;
}
default: 
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_box(0);
return v___x_1178_;
}
}
}
else
{
lean_object* v_ks_1179_; lean_object* v_vs_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v_ks_1179_ = lean_ctor_get(v_x_1160_, 0);
v_vs_1180_ = lean_ctor_get(v_x_1160_, 1);
v___x_1181_ = lean_unsigned_to_nat(0u);
v___x_1182_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_ks_1179_, v_vs_1180_, v___x_1181_, v_x_1162_);
return v___x_1182_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg___boxed(lean_object* v_x_1183_, lean_object* v_x_1184_, lean_object* v_x_1185_){
_start:
{
size_t v_x_11915__boxed_1186_; lean_object* v_res_1187_; 
v_x_11915__boxed_1186_ = lean_unbox_usize(v_x_1184_);
lean_dec(v_x_1184_);
v_res_1187_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1183_, v_x_11915__boxed_1186_, v_x_1185_);
lean_dec_ref(v_x_1185_);
lean_dec_ref(v_x_1183_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(lean_object* v_x_1188_, lean_object* v_x_1189_){
_start:
{
uint64_t v___x_1190_; size_t v___x_1191_; lean_object* v___x_1192_; 
v___x_1190_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1189_);
v___x_1191_ = lean_uint64_to_usize(v___x_1190_);
v___x_1192_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1188_, v___x_1191_, v_x_1189_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg___boxed(lean_object* v_x_1193_, lean_object* v_x_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_1193_, v_x_1194_);
lean_dec_ref(v_x_1194_);
lean_dec_ref(v_x_1193_);
return v_res_1195_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1196_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0);
v___x_1198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(lean_object* v_realizeMapRef_1199_, lean_object* v_env_1200_, lean_object* v_env_1201_, lean_object* v_forConst_1202_, lean_object* v_ctx_1203_, lean_object* v_realize_1204_, lean_object* v_opts_1205_, lean_object* v_key_1206_, lean_object* v_inst_1207_, lean_object* v_____r_1208_){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v_fst_1213_; lean_object* v_snd_1214_; lean_object* v___y_1264_; lean_object* v___x_1269_; 
v___x_1210_ = lean_io_promise_new();
v___x_1211_ = lean_st_ref_take(v_realizeMapRef_1199_);
v___x_1269_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1211_, v_inst_1207_);
if (lean_obj_tag(v___x_1269_) == 0)
{
lean_object* v___x_1270_; 
v___x_1270_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1);
v___y_1264_ = v___x_1270_;
goto v___jp_1263_;
}
else
{
lean_object* v_val_1271_; 
v_val_1271_ = lean_ctor_get(v___x_1269_, 0);
lean_inc(v_val_1271_);
lean_dec_ref_known(v___x_1269_, 1);
v___y_1264_ = v_val_1271_;
goto v___jp_1263_;
}
v___jp_1212_:
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_st_ref_put(v_realizeMapRef_1199_, v_snd_1214_);
if (lean_obj_tag(v_fst_1213_) == 1)
{
lean_object* v_val_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1224_; 
lean_dec(v___x_1210_);
lean_dec_ref(v_opts_1205_);
lean_dec_ref(v_realize_1204_);
lean_dec_ref(v_ctx_1203_);
lean_dec(v_forConst_1202_);
lean_dec_ref(v_env_1201_);
lean_dec(v_env_1200_);
v_val_1216_ = lean_ctor_get(v_fst_1213_, 0);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_fst_1213_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1218_ = v_fst_1213_;
v_isShared_1219_ = v_isSharedCheck_1224_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_val_1216_);
lean_dec(v_fst_1213_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1224_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1220_; lean_object* v___x_1222_; 
v___x_1220_ = lean_task_get_own(v_val_1216_);
if (v_isShared_1219_ == 0)
{
lean_ctor_set_tag(v___x_1218_, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1220_);
v___x_1222_ = v___x_1218_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1220_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
else
{
lean_object* v_base_1225_; lean_object* v_serverBaseExts_1226_; lean_object* v_checked_1227_; lean_object* v_asyncConstsMap_1228_; lean_object* v_asyncCtx_x3f_1229_; lean_object* v_localRealizationCtxMap_1230_; lean_object* v_allRealizations_1231_; uint8_t v_isExporting_1232_; uint8_t v_isRecordingDeps_1233_; lean_object* v_synthCacheRaw_x3f_1234_; lean_object* v_declChangeLog_1235_; lean_object* v_recordingConstGen_1236_; lean_object* v_constAddedGens_1237_; lean_object* v_constGen_1238_; lean_object* v_importRealizationCtx_x3f_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1250_; 
lean_dec(v_fst_1213_);
v_base_1225_ = lean_ctor_get(v_env_1200_, 0);
lean_inc_ref(v_base_1225_);
v_serverBaseExts_1226_ = lean_ctor_get(v_env_1200_, 1);
lean_inc_ref(v_serverBaseExts_1226_);
v_checked_1227_ = lean_ctor_get(v_env_1200_, 2);
lean_inc_ref(v_checked_1227_);
v_asyncConstsMap_1228_ = lean_ctor_get(v_env_1200_, 3);
lean_inc_ref(v_asyncConstsMap_1228_);
v_asyncCtx_x3f_1229_ = lean_ctor_get(v_env_1200_, 4);
lean_inc(v_asyncCtx_x3f_1229_);
v_localRealizationCtxMap_1230_ = lean_ctor_get(v_env_1200_, 6);
lean_inc(v_localRealizationCtxMap_1230_);
v_allRealizations_1231_ = lean_ctor_get(v_env_1200_, 7);
lean_inc_ref(v_allRealizations_1231_);
v_isExporting_1232_ = lean_ctor_get_uint8(v_env_1200_, sizeof(void*)*13);
v_isRecordingDeps_1233_ = lean_ctor_get_uint8(v_env_1200_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_1234_ = lean_ctor_get(v_env_1200_, 8);
lean_inc(v_synthCacheRaw_x3f_1234_);
v_declChangeLog_1235_ = lean_ctor_get(v_env_1200_, 9);
lean_inc_ref(v_declChangeLog_1235_);
v_recordingConstGen_1236_ = lean_ctor_get(v_env_1200_, 10);
lean_inc(v_recordingConstGen_1236_);
v_constAddedGens_1237_ = lean_ctor_get(v_env_1200_, 11);
lean_inc_ref(v_constAddedGens_1237_);
v_constGen_1238_ = lean_ctor_get(v_env_1200_, 12);
lean_inc(v_constGen_1238_);
lean_dec(v_env_1200_);
v_importRealizationCtx_x3f_1239_ = lean_ctor_get(v_env_1201_, 5);
v_isSharedCheck_1250_ = !lean_is_exclusive(v_env_1201_);
if (v_isSharedCheck_1250_ == 0)
{
lean_object* v_unused_1251_; lean_object* v_unused_1252_; lean_object* v_unused_1253_; lean_object* v_unused_1254_; lean_object* v_unused_1255_; lean_object* v_unused_1256_; lean_object* v_unused_1257_; lean_object* v_unused_1258_; lean_object* v_unused_1259_; lean_object* v_unused_1260_; lean_object* v_unused_1261_; lean_object* v_unused_1262_; 
v_unused_1251_ = lean_ctor_get(v_env_1201_, 12);
lean_dec(v_unused_1251_);
v_unused_1252_ = lean_ctor_get(v_env_1201_, 11);
lean_dec(v_unused_1252_);
v_unused_1253_ = lean_ctor_get(v_env_1201_, 10);
lean_dec(v_unused_1253_);
v_unused_1254_ = lean_ctor_get(v_env_1201_, 9);
lean_dec(v_unused_1254_);
v_unused_1255_ = lean_ctor_get(v_env_1201_, 8);
lean_dec(v_unused_1255_);
v_unused_1256_ = lean_ctor_get(v_env_1201_, 7);
lean_dec(v_unused_1256_);
v_unused_1257_ = lean_ctor_get(v_env_1201_, 6);
lean_dec(v_unused_1257_);
v_unused_1258_ = lean_ctor_get(v_env_1201_, 4);
lean_dec(v_unused_1258_);
v_unused_1259_ = lean_ctor_get(v_env_1201_, 3);
lean_dec(v_unused_1259_);
v_unused_1260_ = lean_ctor_get(v_env_1201_, 2);
lean_dec(v_unused_1260_);
v_unused_1261_ = lean_ctor_get(v_env_1201_, 1);
lean_dec(v_unused_1261_);
v_unused_1262_ = lean_ctor_get(v_env_1201_, 0);
lean_dec(v_unused_1262_);
v___x_1241_ = v_env_1201_;
v_isShared_1242_ = v_isSharedCheck_1250_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_importRealizationCtx_x3f_1239_);
lean_dec(v_env_1201_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1250_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1243_; lean_object* v___x_1245_; 
v___x_1243_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_forConst_1202_, v_ctx_1203_, v_localRealizationCtxMap_1230_);
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 12, v_constGen_1238_);
lean_ctor_set(v___x_1241_, 11, v_constAddedGens_1237_);
lean_ctor_set(v___x_1241_, 10, v_recordingConstGen_1236_);
lean_ctor_set(v___x_1241_, 9, v_declChangeLog_1235_);
lean_ctor_set(v___x_1241_, 8, v_synthCacheRaw_x3f_1234_);
lean_ctor_set(v___x_1241_, 7, v_allRealizations_1231_);
lean_ctor_set(v___x_1241_, 6, v___x_1243_);
lean_ctor_set(v___x_1241_, 4, v_asyncCtx_x3f_1229_);
lean_ctor_set(v___x_1241_, 3, v_asyncConstsMap_1228_);
lean_ctor_set(v___x_1241_, 2, v_checked_1227_);
lean_ctor_set(v___x_1241_, 1, v_serverBaseExts_1226_);
lean_ctor_set(v___x_1241_, 0, v_base_1225_);
v___x_1245_ = v___x_1241_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_base_1225_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_serverBaseExts_1226_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_checked_1227_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v_asyncConstsMap_1228_);
lean_ctor_set(v_reuseFailAlloc_1249_, 4, v_asyncCtx_x3f_1229_);
lean_ctor_set(v_reuseFailAlloc_1249_, 5, v_importRealizationCtx_x3f_1239_);
lean_ctor_set(v_reuseFailAlloc_1249_, 6, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1249_, 7, v_allRealizations_1231_);
lean_ctor_set(v_reuseFailAlloc_1249_, 8, v_synthCacheRaw_x3f_1234_);
lean_ctor_set(v_reuseFailAlloc_1249_, 9, v_declChangeLog_1235_);
lean_ctor_set(v_reuseFailAlloc_1249_, 10, v_recordingConstGen_1236_);
lean_ctor_set(v_reuseFailAlloc_1249_, 11, v_constAddedGens_1237_);
lean_ctor_set(v_reuseFailAlloc_1249_, 12, v_constGen_1238_);
v___x_1245_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; 
lean_ctor_set_uint8(v___x_1245_, sizeof(void*)*13, v_isExporting_1232_);
lean_ctor_set_uint8(v___x_1245_, sizeof(void*)*13 + 1, v_isRecordingDeps_1233_);
v___x_1246_ = lean_apply_3(v_realize_1204_, v___x_1245_, v_opts_1205_, lean_box(0));
lean_inc(v___x_1246_);
v___x_1247_ = lean_io_promise_resolve(v___x_1246_, v___x_1210_);
lean_dec(v___x_1210_);
v___x_1248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1246_);
return v___x_1248_;
}
}
}
}
v___jp_1263_:
{
lean_object* v___x_1265_; 
v___x_1265_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v___y_1264_, v_key_1206_);
if (lean_obj_tag(v___x_1265_) == 0)
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1266_ = l_IO_Promise_result_x21___redArg(v___x_1210_);
v___x_1267_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v___y_1264_, v_key_1206_, v___x_1266_);
v___x_1268_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_inst_1207_, v___x_1267_, v___x_1211_);
v_fst_1213_ = v___x_1265_;
v_snd_1214_ = v___x_1268_;
goto v___jp_1212_;
}
else
{
lean_dec_ref(v___y_1264_);
lean_dec(v_inst_1207_);
lean_dec_ref(v_key_1206_);
v_fst_1213_ = v___x_1265_;
v_snd_1214_ = v___x_1211_;
goto v___jp_1212_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___boxed(lean_object* v_realizeMapRef_1272_, lean_object* v_env_1273_, lean_object* v_env_1274_, lean_object* v_forConst_1275_, lean_object* v_ctx_1276_, lean_object* v_realize_1277_, lean_object* v_opts_1278_, lean_object* v_key_1279_, lean_object* v_inst_1280_, lean_object* v_____r_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1272_, v_env_1273_, v_env_1274_, v_forConst_1275_, v_ctx_1276_, v_realize_1277_, v_opts_1278_, v_key_1279_, v_inst_1280_, v_____r_1281_);
lean_dec(v_realizeMapRef_1272_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(lean_object* v_inst_1290_, lean_object* v_env_1291_, lean_object* v_forConst_1292_, lean_object* v_key_1293_, lean_object* v_realize_1294_){
_start:
{
lean_object* v___x_1296_; lean_object* v_a_1298_; lean_object* v___y_1302_; lean_object* v_ctx_1305_; uint8_t v___x_1319_; 
v___x_1296_ = lean_io_get_num_heartbeats();
v___x_1319_ = l_Lean_Environment_isImportedConst(v_env_1291_, v_forConst_1292_);
if (v___x_1319_ == 0)
{
lean_object* v_localRealizationCtxMap_1320_; lean_object* v___x_1321_; 
v_localRealizationCtxMap_1320_ = lean_ctor_get(v_env_1291_, 6);
v___x_1321_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localRealizationCtxMap_1320_, v_forConst_1292_);
if (lean_obj_tag(v___x_1321_) == 0)
{
lean_object* v___x_1322_; uint8_t v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_dec(v___x_1296_);
lean_dec_ref(v_realize_1294_);
lean_dec_ref(v_key_1293_);
lean_dec_ref(v_env_1291_);
v___x_1322_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0));
v___x_1323_ = 1;
v___x_1324_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_inst_1290_, v___x_1323_);
v___x_1325_ = lean_string_append(v___x_1322_, v___x_1324_);
lean_dec_ref(v___x_1324_);
v___x_1326_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1));
v___x_1327_ = lean_string_append(v___x_1325_, v___x_1326_);
v___x_1328_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_forConst_1292_, v___x_1323_);
v___x_1329_ = lean_string_append(v___x_1327_, v___x_1328_);
lean_dec_ref(v___x_1328_);
v___x_1330_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2));
v___x_1331_ = lean_string_append(v___x_1329_, v___x_1330_);
v___x_1332_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
v___x_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
return v___x_1333_;
}
else
{
lean_object* v_val_1334_; 
v_val_1334_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_val_1334_);
lean_dec_ref_known(v___x_1321_, 1);
v_ctx_1305_ = v_val_1334_;
goto v___jp_1304_;
}
}
else
{
lean_object* v_importRealizationCtx_x3f_1335_; 
v_importRealizationCtx_x3f_1335_ = lean_ctor_get(v_env_1291_, 5);
if (lean_obj_tag(v_importRealizationCtx_x3f_1335_) == 0)
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
lean_dec(v___x_1296_);
lean_dec_ref(v_realize_1294_);
lean_dec_ref(v_key_1293_);
lean_dec(v_forConst_1292_);
lean_dec_ref(v_env_1291_);
lean_dec(v_inst_1290_);
v___x_1336_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4));
v___x_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
return v___x_1337_;
}
else
{
lean_object* v_val_1338_; 
v_val_1338_ = lean_ctor_get(v_importRealizationCtx_x3f_1335_, 0);
lean_inc(v_val_1338_);
v_ctx_1305_ = v_val_1338_;
goto v___jp_1304_;
}
}
v___jp_1297_:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1299_ = lean_io_set_heartbeats(v___x_1296_);
v___x_1300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1300_, 0, v_a_1298_);
return v___x_1300_;
}
v___jp_1301_:
{
lean_object* v_a_1303_; 
v_a_1303_ = lean_ctor_get(v___y_1302_, 0);
lean_inc(v_a_1303_);
lean_dec_ref(v___y_1302_);
v_a_1298_ = v_a_1303_;
goto v___jp_1297_;
}
v___jp_1304_:
{
lean_object* v_env_1306_; lean_object* v_opts_1307_; lean_object* v_realizeMapRef_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v_env_1306_ = lean_ctor_get(v_ctx_1305_, 0);
lean_inc(v_env_1306_);
v_opts_1307_ = lean_ctor_get(v_ctx_1305_, 1);
lean_inc_ref(v_opts_1307_);
v_realizeMapRef_1308_ = lean_ctor_get(v_ctx_1305_, 2);
lean_inc(v_realizeMapRef_1308_);
v___x_1309_ = lean_st_ref_get(v_realizeMapRef_1308_);
v___x_1310_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1309_, v_inst_1290_);
lean_dec(v___x_1309_);
if (lean_obj_tag(v___x_1310_) == 1)
{
lean_object* v_val_1311_; lean_object* v___x_1312_; 
v_val_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc(v_val_1311_);
lean_dec_ref_known(v___x_1310_, 1);
v___x_1312_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_val_1311_, v_key_1293_);
lean_dec(v_val_1311_);
if (lean_obj_tag(v___x_1312_) == 1)
{
lean_object* v_val_1313_; lean_object* v___x_1314_; 
lean_dec(v_realizeMapRef_1308_);
lean_dec_ref(v_opts_1307_);
lean_dec(v_env_1306_);
lean_dec_ref(v_ctx_1305_);
lean_dec_ref(v_realize_1294_);
lean_dec_ref(v_key_1293_);
lean_dec(v_forConst_1292_);
lean_dec_ref(v_env_1291_);
lean_dec(v_inst_1290_);
v_val_1313_ = lean_ctor_get(v___x_1312_, 0);
lean_inc(v_val_1313_);
lean_dec_ref_known(v___x_1312_, 1);
v___x_1314_ = lean_task_get_own(v_val_1313_);
v_a_1298_ = v___x_1314_;
goto v___jp_1297_;
}
else
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
lean_dec(v___x_1312_);
v___x_1315_ = lean_box(0);
v___x_1316_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1308_, v_env_1306_, v_env_1291_, v_forConst_1292_, v_ctx_1305_, v_realize_1294_, v_opts_1307_, v_key_1293_, v_inst_1290_, v___x_1315_);
lean_dec(v_realizeMapRef_1308_);
v___y_1302_ = v___x_1316_;
goto v___jp_1301_;
}
}
else
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
lean_dec(v___x_1310_);
v___x_1317_ = lean_box(0);
v___x_1318_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1308_, v_env_1306_, v_env_1291_, v_forConst_1292_, v_ctx_1305_, v_realize_1294_, v_opts_1307_, v_key_1293_, v_inst_1290_, v___x_1317_);
lean_dec(v_realizeMapRef_1308_);
v___y_1302_ = v___x_1318_;
goto v___jp_1301_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___boxed(lean_object* v_inst_1339_, lean_object* v_env_1340_, lean_object* v_forConst_1341_, lean_object* v_key_1342_, lean_object* v_realize_1343_, lean_object* v_a_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1339_, v_env_1340_, v_forConst_1341_, v_key_1342_, v_realize_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(lean_object* v_msg_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v___f_1352_; lean_object* v___x_9947__overap_1353_; lean_object* v___x_1354_; 
v___f_1352_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_9947__overap_1353_ = lean_panic_fn_borrowed(v___f_1352_, v_msg_1346_);
lean_inc(v___y_1350_);
lean_inc_ref(v___y_1349_);
lean_inc(v___y_1348_);
lean_inc_ref(v___y_1347_);
v___x_1354_ = lean_apply_5(v___x_9947__overap_1353_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, lean_box(0));
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg___boxed(lean_object* v_msg_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(lean_object* v_realize_1362_, lean_object* v_inst_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v___x_1369_; 
lean_inc(v___y_1367_);
lean_inc_ref(v___y_1366_);
lean_inc(v___y_1365_);
v___x_1369_ = lean_apply_5(v_realize_1362_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, lean_box(0));
if (lean_obj_tag(v___x_1369_) == 0)
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1378_; 
v_a_1370_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1372_ = v___x_1369_;
v_isShared_1373_ = v_isSharedCheck_1378_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1369_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1378_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v___x_1376_; 
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v_inst_1363_);
lean_ctor_set(v___x_1374_, 1, v_a_1370_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 0, v___x_1374_);
v___x_1376_ = v___x_1372_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1374_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
else
{
lean_object* v_a_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1386_; 
lean_dec(v_inst_1363_);
v_a_1379_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1381_ = v___x_1369_;
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_a_1379_);
lean_dec(v___x_1369_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v___x_1384_; 
if (v_isShared_1382_ == 0)
{
v___x_1384_ = v___x_1381_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v_a_1379_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed(lean_object* v_realize_1387_, lean_object* v_inst_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_){
_start:
{
lean_object* v_res_1394_; 
v_res_1394_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(v_realize_1387_, v_inst_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
return v_res_1394_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; 
v___x_1395_ = l_Lean_Options_empty;
v___x_1396_ = l_Lean_Core_getMaxHeartbeats(v___x_1395_);
return v___x_1396_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1397_ = lean_box(0);
v___x_1398_ = lean_unsigned_to_nat(16u);
v___x_1399_ = lean_mk_array(v___x_1398_, v___x_1397_);
return v___x_1399_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
v___x_1400_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1);
v___x_1401_ = lean_unsigned_to_nat(0u);
v___x_1402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1401_);
lean_ctor_set(v___x_1402_, 1, v___x_1400_);
return v___x_1402_;
}
}
static uint16_t _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_1403_; uint16_t v___x_1404_; 
v___x_1403_ = l_Lean_Options_empty;
v___x_1404_ = l_Lean_OptionFlags_ofOptions(v___x_1403_);
return v___x_1404_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1407_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1408_ = lean_unsigned_to_nat(36u);
v___x_1409_ = lean_unsigned_to_nat(2889u);
v___x_1410_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1411_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1412_ = l_mkPanicMessageWithDecl(v___x_1411_, v___x_1410_, v___x_1409_, v___x_1408_, v___x_1407_);
return v___x_1412_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1413_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1414_ = lean_unsigned_to_nat(48u);
v___x_1415_ = lean_unsigned_to_nat(2880u);
v___x_1416_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1417_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1418_ = l_mkPanicMessageWithDecl(v___x_1417_, v___x_1416_, v___x_1415_, v___x_1414_, v___x_1413_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(lean_object* v_inst_1419_, lean_object* v_inst_1420_, lean_object* v_forConst_1421_, lean_object* v_key_1422_, lean_object* v_realize_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_){
_start:
{
lean_object* v___f_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v_env_1432_; uint8_t v___x_1433_; 
lean_inc(v_inst_1420_);
lean_inc_ref(v_realize_1423_);
v___f_1429_ = lean_alloc_closure((void*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1429_, 0, v_realize_1423_);
lean_closure_set(v___f_1429_, 1, v_inst_1420_);
v___x_1430_ = l___private_Lean_Meta_Basic_0__Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_373817412____hygCtx___hyg_13_;
v___x_1431_ = lean_st_ref_get(v_a_1427_);
v_env_1432_ = lean_ctor_get(v___x_1431_, 0);
lean_inc_ref(v_env_1432_);
lean_dec(v___x_1431_);
v___x_1433_ = l_Lean_Environment_areRealizationsEnabledForConst(v_env_1432_, v_forConst_1421_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; 
lean_dec_ref(v_env_1432_);
lean_dec_ref(v___f_1429_);
lean_dec_ref(v_key_1422_);
lean_dec(v_forConst_1421_);
lean_dec(v_inst_1420_);
lean_dec(v_inst_1419_);
lean_inc(v_a_1427_);
lean_inc_ref(v_a_1426_);
lean_inc(v_a_1425_);
lean_inc_ref(v_a_1424_);
v___x_1434_ = lean_apply_5(v_realize_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, lean_box(0));
return v___x_1434_;
}
else
{
uint8_t v___x_1435_; lean_object* v___x_1436_; lean_object* v_toCold_1437_; lean_object* v_ref_1438_; lean_object* v_fileName_1439_; lean_object* v_fileMap_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; uint16_t v___x_1452_; uint8_t v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
lean_dec_ref(v_realize_1423_);
v___x_1435_ = 0;
v___x_1436_ = lean_io_get_num_heartbeats();
v_toCold_1437_ = lean_ctor_get(v_a_1426_, 0);
v_ref_1438_ = lean_ctor_get(v_a_1426_, 2);
v_fileName_1439_ = lean_ctor_get(v_toCold_1437_, 0);
v_fileMap_1440_ = lean_ctor_get(v_toCold_1437_, 1);
v___x_1441_ = l_Lean_Options_empty;
v___x_1442_ = lean_unsigned_to_nat(1000u);
v___x_1443_ = lean_box(0);
v___x_1444_ = lean_box(0);
v___x_1445_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0);
v___x_1446_ = l_Lean_firstFrontendMacroScope;
v___x_1447_ = lean_box(0);
v___x_1448_ = lean_unsigned_to_nat(0u);
v___x_1449_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2);
lean_inc_ref(v_fileMap_1440_);
lean_inc_ref(v_fileName_1439_);
v___x_1450_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1450_, 0, v_fileName_1439_);
lean_ctor_set(v___x_1450_, 1, v_fileMap_1440_);
lean_ctor_set(v___x_1450_, 2, v___x_1441_);
lean_ctor_set(v___x_1450_, 3, v___x_1442_);
lean_ctor_set(v___x_1450_, 4, v___x_1443_);
lean_ctor_set(v___x_1450_, 5, v___x_1444_);
lean_ctor_set(v___x_1450_, 6, v___x_1436_);
lean_ctor_set(v___x_1450_, 7, v___x_1445_);
lean_ctor_set(v___x_1450_, 8, v___x_1443_);
lean_ctor_set(v___x_1450_, 9, v___x_1446_);
lean_ctor_set(v___x_1450_, 10, v___x_1447_);
lean_ctor_set(v___x_1450_, 11, v___x_1449_);
v___x_1451_ = lean_box(0);
v___x_1452_ = lean_uint16_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3);
v___x_1453_ = 0;
v___x_1454_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1454_, 0, v___x_1450_);
lean_ctor_set(v___x_1454_, 1, v___x_1448_);
lean_ctor_set(v___x_1454_, 2, v___x_1451_);
lean_ctor_set_uint16(v___x_1454_, sizeof(void*)*3, v___x_1452_);
lean_ctor_set_uint8(v___x_1454_, sizeof(void*)*3 + 2, v___x_1435_);
lean_ctor_set_uint8(v___x_1454_, sizeof(void*)*3 + 3, v___x_1453_);
lean_ctor_set_uint8(v___x_1454_, sizeof(void*)*3 + 4, v___x_1435_);
v___x_1455_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_realizeValue_realizeAndReport___boxed), 5, 2);
lean_closure_set(v___x_1455_, 0, v___f_1429_);
lean_closure_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1419_, v_env_1432_, v_forConst_1421_, v_key_1422_, v___x_1455_);
if (lean_obj_tag(v___x_1456_) == 0)
{
lean_object* v_a_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1508_; 
v_a_1457_ = lean_ctor_get(v___x_1456_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1456_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1459_ = v___x_1456_;
v_isShared_1460_ = v_isSharedCheck_1508_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_a_1457_);
lean_dec(v___x_1456_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1508_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v___x_1461_; 
v___x_1461_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1457_, v___x_1430_);
lean_dec(v_a_1457_);
if (lean_obj_tag(v___x_1461_) == 1)
{
lean_object* v_val_1462_; lean_object* v_res_x3f_1463_; lean_object* v_snap_x3f_1464_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v_snap_1483_; lean_object* v___y_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; 
v_val_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_val_1462_);
lean_dec_ref_known(v___x_1461_, 1);
v_res_x3f_1463_ = lean_ctor_get(v_val_1462_, 0);
lean_inc_ref(v_res_x3f_1463_);
v_snap_x3f_1464_ = lean_ctor_get(v_val_1462_, 1);
lean_inc(v_snap_x3f_1464_);
lean_dec(v_val_1462_);
if (lean_obj_tag(v_snap_x3f_1464_) == 1)
{
lean_object* v_val_1498_; lean_object* v___x_1499_; 
v_val_1498_ = lean_ctor_get(v_snap_x3f_1464_, 0);
lean_inc(v_val_1498_);
lean_dec_ref_known(v_snap_x3f_1464_, 1);
v___x_1499_ = l_Lean_Syntax_getRange_x3f(v_ref_1438_, v___x_1435_);
if (lean_obj_tag(v___x_1499_) == 1)
{
lean_object* v_val_1500_; lean_object* v_start_1501_; lean_object* v_stop_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v_val_1500_ = lean_ctor_get(v___x_1499_, 0);
lean_inc(v_val_1500_);
lean_dec_ref_known(v___x_1499_, 1);
v_start_1501_ = lean_ctor_get(v_val_1500_, 0);
lean_inc(v_start_1501_);
v_stop_1502_ = lean_ctor_get(v_val_1500_, 1);
lean_inc(v_stop_1502_);
lean_dec(v_val_1500_);
lean_inc_ref_n(v_fileMap_1440_, 2);
v___x_1503_ = l_Lean_FileMap_toPosition(v_fileMap_1440_, v_start_1501_);
lean_dec(v_start_1501_);
v___x_1504_ = l_Lean_FileMap_toPosition(v_fileMap_1440_, v_stop_1502_);
lean_dec(v_stop_1502_);
v___x_1505_ = l___private_Lean_Meta_Basic_0__Lean_Meta_setAllDiagRanges(v_val_1498_, v___x_1503_, v___x_1504_);
v_snap_1483_ = v___x_1505_;
v___y_1484_ = v_a_1424_;
v___y_1485_ = v_a_1425_;
v___y_1486_ = v_a_1426_;
v___y_1487_ = v_a_1427_;
goto v___jp_1482_;
}
else
{
lean_dec(v___x_1499_);
v_snap_1483_ = v_val_1498_;
v___y_1484_ = v_a_1424_;
v___y_1485_ = v_a_1425_;
v___y_1486_ = v_a_1426_;
v___y_1487_ = v_a_1427_;
goto v___jp_1482_;
}
}
else
{
lean_dec(v_snap_x3f_1464_);
v___y_1466_ = v_a_1424_;
v___y_1467_ = v_a_1425_;
v___y_1468_ = v_a_1426_;
v___y_1469_ = v_a_1427_;
goto v___jp_1465_;
}
v___jp_1465_:
{
if (lean_obj_tag(v_res_x3f_1463_) == 0)
{
lean_object* v_a_1470_; lean_object* v___x_1472_; 
lean_dec(v_inst_1420_);
v_a_1470_ = lean_ctor_get(v_res_x3f_1463_, 0);
lean_inc(v_a_1470_);
lean_dec_ref_known(v_res_x3f_1463_, 1);
if (v_isShared_1460_ == 0)
{
lean_ctor_set_tag(v___x_1459_, 1);
lean_ctor_set(v___x_1459_, 0, v_a_1470_);
v___x_1472_ = v___x_1459_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v_a_1470_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
else
{
lean_object* v_a_1474_; lean_object* v___x_1475_; 
v_a_1474_ = lean_ctor_get(v_res_x3f_1463_, 0);
lean_inc(v_a_1474_);
lean_dec_ref_known(v_res_x3f_1463_, 1);
v___x_1475_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1474_, v_inst_1420_);
lean_dec(v_inst_1420_);
lean_dec(v_a_1474_);
if (lean_obj_tag(v___x_1475_) == 0)
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
lean_del_object(v___x_1459_);
v___x_1476_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6);
v___x_1477_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1476_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
return v___x_1477_;
}
else
{
lean_object* v_val_1478_; lean_object* v___x_1480_; 
v_val_1478_ = lean_ctor_get(v___x_1475_, 0);
lean_inc(v_val_1478_);
lean_dec_ref_known(v___x_1475_, 1);
if (v_isShared_1460_ == 0)
{
lean_ctor_set(v___x_1459_, 0, v_val_1478_);
v___x_1480_ = v___x_1459_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_val_1478_);
v___x_1480_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
return v___x_1480_;
}
}
}
}
v___jp_1482_:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_1447_, v_snap_1483_);
v___x_1489_ = l_Lean_Core_logSnapshotTask___redArg(v___x_1488_, v___y_1487_);
if (lean_obj_tag(v___x_1489_) == 0)
{
lean_dec_ref_known(v___x_1489_, 1);
v___y_1466_ = v___y_1484_;
v___y_1467_ = v___y_1485_;
v___y_1468_ = v___y_1486_;
v___y_1469_ = v___y_1487_;
goto v___jp_1465_;
}
else
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1497_; 
lean_dec_ref(v_res_x3f_1463_);
lean_del_object(v___x_1459_);
lean_dec(v_inst_1420_);
v_a_1490_ = lean_ctor_get(v___x_1489_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1489_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1492_ = v___x_1489_;
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v___x_1489_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_a_1490_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
}
else
{
lean_object* v___x_1506_; lean_object* v___x_1507_; 
lean_dec(v___x_1461_);
lean_del_object(v___x_1459_);
lean_dec(v_inst_1420_);
v___x_1506_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7);
v___x_1507_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1506_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_);
return v___x_1507_;
}
}
}
else
{
lean_object* v_a_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1520_; 
lean_dec(v_inst_1420_);
v_a_1509_ = lean_ctor_get(v___x_1456_, 0);
v_isSharedCheck_1520_ = !lean_is_exclusive(v___x_1456_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1511_ = v___x_1456_;
v_isShared_1512_ = v_isSharedCheck_1520_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_a_1509_);
lean_dec(v___x_1456_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1520_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1518_; 
v___x_1513_ = lean_io_error_to_string(v_a_1509_);
v___x_1514_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1513_);
v___x_1515_ = l_Lean_MessageData_ofFormat(v___x_1514_);
lean_inc(v_ref_1438_);
v___x_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1516_, 0, v_ref_1438_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 0, v___x_1516_);
v___x_1518_ = v___x_1511_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v___x_1516_);
v___x_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
return v___x_1518_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___boxed(lean_object* v_inst_1521_, lean_object* v_inst_1522_, lean_object* v_forConst_1523_, lean_object* v_key_1524_, lean_object* v_realize_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1521_, v_inst_1522_, v_forConst_1523_, v_key_1524_, v_realize_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_);
lean_dec(v_a_1529_);
lean_dec_ref(v_a_1528_);
lean_dec(v_a_1527_);
lean_dec_ref(v_a_1526_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(lean_object* v_keys_1532_, lean_object* v_vals_1533_, lean_object* v_i_1534_, lean_object* v_k_1535_){
_start:
{
lean_object* v___x_1536_; uint8_t v___x_1537_; 
v___x_1536_ = lean_array_get_size(v_keys_1532_);
v___x_1537_ = lean_nat_dec_lt(v_i_1534_, v___x_1536_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; 
lean_dec(v_i_1534_);
v___x_1538_ = lean_box(0);
return v___x_1538_;
}
else
{
lean_object* v_k_x27_1539_; uint8_t v___x_1540_; 
v_k_x27_1539_ = lean_array_fget_borrowed(v_keys_1532_, v_i_1534_);
v___x_1540_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_k_1535_, v_k_x27_1539_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1541_ = lean_unsigned_to_nat(1u);
v___x_1542_ = lean_nat_add(v_i_1534_, v___x_1541_);
lean_dec(v_i_1534_);
v_i_1534_ = v___x_1542_;
goto _start;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1544_ = lean_array_fget_borrowed(v_vals_1533_, v_i_1534_);
lean_dec(v_i_1534_);
lean_inc(v___x_1544_);
v___x_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
return v___x_1545_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg___boxed(lean_object* v_keys_1546_, lean_object* v_vals_1547_, lean_object* v_i_1548_, lean_object* v_k_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_1546_, v_vals_1547_, v_i_1548_, v_k_1549_);
lean_dec_ref(v_k_1549_);
lean_dec_ref(v_vals_1547_);
lean_dec_ref(v_keys_1546_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(lean_object* v_x_1551_, size_t v_x_1552_, lean_object* v_x_1553_){
_start:
{
if (lean_obj_tag(v_x_1551_) == 0)
{
lean_object* v_es_1554_; lean_object* v___x_1555_; size_t v___x_1556_; size_t v___x_1557_; lean_object* v_j_1558_; lean_object* v___x_1559_; 
v_es_1554_ = lean_ctor_get(v_x_1551_, 0);
v___x_1555_ = lean_box(2);
v___x_1556_ = ((size_t)31ULL);
v___x_1557_ = lean_usize_land(v_x_1552_, v___x_1556_);
v_j_1558_ = lean_usize_to_nat(v___x_1557_);
v___x_1559_ = lean_array_get_borrowed(v___x_1555_, v_es_1554_, v_j_1558_);
lean_dec(v_j_1558_);
switch(lean_obj_tag(v___x_1559_))
{
case 0:
{
lean_object* v_key_1560_; lean_object* v_val_1561_; uint8_t v___x_1562_; 
v_key_1560_ = lean_ctor_get(v___x_1559_, 0);
v_val_1561_ = lean_ctor_get(v___x_1559_, 1);
v___x_1562_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1553_, v_key_1560_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1563_; 
v___x_1563_ = lean_box(0);
return v___x_1563_;
}
else
{
lean_object* v___x_1564_; 
lean_inc(v_val_1561_);
v___x_1564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1564_, 0, v_val_1561_);
return v___x_1564_;
}
}
case 1:
{
lean_object* v_node_1565_; size_t v___x_1566_; size_t v___x_1567_; 
v_node_1565_ = lean_ctor_get(v___x_1559_, 0);
v___x_1566_ = ((size_t)5ULL);
v___x_1567_ = lean_usize_shift_right(v_x_1552_, v___x_1566_);
v_x_1551_ = v_node_1565_;
v_x_1552_ = v___x_1567_;
goto _start;
}
default: 
{
lean_object* v___x_1569_; 
v___x_1569_ = lean_box(0);
return v___x_1569_;
}
}
}
else
{
lean_object* v_ks_1570_; lean_object* v_vs_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v_ks_1570_ = lean_ctor_get(v_x_1551_, 0);
v_vs_1571_ = lean_ctor_get(v_x_1551_, 1);
v___x_1572_ = lean_unsigned_to_nat(0u);
v___x_1573_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_ks_1570_, v_vs_1571_, v___x_1572_, v_x_1553_);
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg___boxed(lean_object* v_x_1574_, lean_object* v_x_1575_, lean_object* v_x_1576_){
_start:
{
size_t v_x_12528__boxed_1577_; lean_object* v_res_1578_; 
v_x_12528__boxed_1577_ = lean_unbox_usize(v_x_1575_);
lean_dec(v_x_1575_);
v_res_1578_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1574_, v_x_12528__boxed_1577_, v_x_1576_);
lean_dec_ref(v_x_1576_);
lean_dec_ref(v_x_1574_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(lean_object* v_x_1579_, lean_object* v_x_1580_){
_start:
{
uint64_t v_configKey_1581_; lean_object* v_expr_1582_; lean_object* v_nargs_x3f_1583_; uint64_t v___x_1584_; uint64_t v___y_1586_; 
v_configKey_1581_ = lean_ctor_get_uint64(v_x_1580_, sizeof(void*)*2);
v_expr_1582_ = lean_ctor_get(v_x_1580_, 0);
v_nargs_x3f_1583_ = lean_ctor_get(v_x_1580_, 1);
v___x_1584_ = l_Lean_Expr_hash(v_expr_1582_);
if (lean_obj_tag(v_nargs_x3f_1583_) == 0)
{
uint64_t v___x_1591_; 
v___x_1591_ = 11ULL;
v___y_1586_ = v___x_1591_;
goto v___jp_1585_;
}
else
{
lean_object* v_val_1592_; uint64_t v___x_1593_; uint64_t v___x_1594_; uint64_t v___x_1595_; 
v_val_1592_ = lean_ctor_get(v_nargs_x3f_1583_, 0);
v___x_1593_ = lean_uint64_of_nat(v_val_1592_);
v___x_1594_ = 13ULL;
v___x_1595_ = lean_uint64_mix_hash(v___x_1593_, v___x_1594_);
v___y_1586_ = v___x_1595_;
goto v___jp_1585_;
}
v___jp_1585_:
{
uint64_t v___x_1587_; uint64_t v___x_1588_; size_t v___x_1589_; lean_object* v___x_1590_; 
v___x_1587_ = lean_uint64_mix_hash(v___x_1584_, v___y_1586_);
v___x_1588_ = lean_uint64_mix_hash(v_configKey_1581_, v___x_1587_);
v___x_1589_ = lean_uint64_to_usize(v___x_1588_);
v___x_1590_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1579_, v___x_1589_, v_x_1580_);
return v___x_1590_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg___boxed(lean_object* v_x_1596_, lean_object* v_x_1597_){
_start:
{
lean_object* v_res_1598_; 
v_res_1598_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1596_, v_x_1597_);
lean_dec_ref(v_x_1597_);
lean_dec_ref(v_x_1596_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(lean_object* v_x_1599_, lean_object* v_x_1600_, lean_object* v_x_1601_, lean_object* v_x_1602_){
_start:
{
lean_object* v_ks_1603_; lean_object* v_vs_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1628_; 
v_ks_1603_ = lean_ctor_get(v_x_1599_, 0);
v_vs_1604_ = lean_ctor_get(v_x_1599_, 1);
v_isSharedCheck_1628_ = !lean_is_exclusive(v_x_1599_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1606_ = v_x_1599_;
v_isShared_1607_ = v_isSharedCheck_1628_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_vs_1604_);
lean_inc(v_ks_1603_);
lean_dec(v_x_1599_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1628_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1608_ = lean_array_get_size(v_ks_1603_);
v___x_1609_ = lean_nat_dec_lt(v_x_1600_, v___x_1608_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
lean_dec(v_x_1600_);
v___x_1610_ = lean_array_push(v_ks_1603_, v_x_1601_);
v___x_1611_ = lean_array_push(v_vs_1604_, v_x_1602_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 1, v___x_1611_);
lean_ctor_set(v___x_1606_, 0, v___x_1610_);
v___x_1613_ = v___x_1606_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
else
{
lean_object* v_k_x27_1615_; uint8_t v___x_1616_; 
v_k_x27_1615_ = lean_array_fget_borrowed(v_ks_1603_, v_x_1600_);
v___x_1616_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1601_, v_k_x27_1615_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1618_; 
if (v_isShared_1607_ == 0)
{
v___x_1618_ = v___x_1606_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_ks_1603_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_vs_1604_);
v___x_1618_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = lean_unsigned_to_nat(1u);
v___x_1620_ = lean_nat_add(v_x_1600_, v___x_1619_);
lean_dec(v_x_1600_);
v_x_1599_ = v___x_1618_;
v_x_1600_ = v___x_1620_;
goto _start;
}
}
else
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1626_; 
v___x_1623_ = lean_array_fset(v_ks_1603_, v_x_1600_, v_x_1601_);
v___x_1624_ = lean_array_fset(v_vs_1604_, v_x_1600_, v_x_1602_);
lean_dec(v_x_1600_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 1, v___x_1624_);
lean_ctor_set(v___x_1606_, 0, v___x_1623_);
v___x_1626_ = v___x_1606_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v___x_1624_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(lean_object* v_n_1629_, lean_object* v_k_1630_, lean_object* v_v_1631_){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = lean_unsigned_to_nat(0u);
v___x_1633_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_n_1629_, v___x_1632_, v_k_1630_, v_v_1631_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(lean_object* v_x_1634_, size_t v_x_1635_, size_t v_x_1636_, lean_object* v_x_1637_, lean_object* v_x_1638_){
_start:
{
if (lean_obj_tag(v_x_1634_) == 0)
{
lean_object* v_es_1639_; size_t v___x_1640_; size_t v___x_1641_; lean_object* v_j_1642_; lean_object* v___x_1643_; uint8_t v___x_1644_; 
v_es_1639_ = lean_ctor_get(v_x_1634_, 0);
v___x_1640_ = ((size_t)31ULL);
v___x_1641_ = lean_usize_land(v_x_1635_, v___x_1640_);
v_j_1642_ = lean_usize_to_nat(v___x_1641_);
v___x_1643_ = lean_array_get_size(v_es_1639_);
v___x_1644_ = lean_nat_dec_lt(v_j_1642_, v___x_1643_);
if (v___x_1644_ == 0)
{
lean_dec(v_j_1642_);
lean_dec(v_x_1638_);
lean_dec_ref(v_x_1637_);
return v_x_1634_;
}
else
{
lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1683_; 
lean_inc_ref(v_es_1639_);
v_isSharedCheck_1683_ = !lean_is_exclusive(v_x_1634_);
if (v_isSharedCheck_1683_ == 0)
{
lean_object* v_unused_1684_; 
v_unused_1684_ = lean_ctor_get(v_x_1634_, 0);
lean_dec(v_unused_1684_);
v___x_1646_ = v_x_1634_;
v_isShared_1647_ = v_isSharedCheck_1683_;
goto v_resetjp_1645_;
}
else
{
lean_dec(v_x_1634_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1683_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v_v_1648_; lean_object* v___x_1649_; lean_object* v_xs_x27_1650_; lean_object* v___y_1652_; 
v_v_1648_ = lean_array_fget(v_es_1639_, v_j_1642_);
v___x_1649_ = lean_box(0);
v_xs_x27_1650_ = lean_array_fset(v_es_1639_, v_j_1642_, v___x_1649_);
switch(lean_obj_tag(v_v_1648_))
{
case 0:
{
lean_object* v_key_1657_; lean_object* v_val_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1668_; 
v_key_1657_ = lean_ctor_get(v_v_1648_, 0);
v_val_1658_ = lean_ctor_get(v_v_1648_, 1);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_v_1648_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1660_ = v_v_1648_;
v_isShared_1661_ = v_isSharedCheck_1668_;
goto v_resetjp_1659_;
}
else
{
lean_inc(v_val_1658_);
lean_inc(v_key_1657_);
lean_dec(v_v_1648_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1668_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
uint8_t v___x_1662_; 
v___x_1662_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1637_, v_key_1657_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
lean_del_object(v___x_1660_);
v___x_1663_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1657_, v_val_1658_, v_x_1637_, v_x_1638_);
v___x_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
v___y_1652_ = v___x_1664_;
goto v___jp_1651_;
}
else
{
lean_object* v___x_1666_; 
lean_dec(v_val_1658_);
lean_dec(v_key_1657_);
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 1, v_x_1638_);
lean_ctor_set(v___x_1660_, 0, v_x_1637_);
v___x_1666_ = v___x_1660_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_x_1637_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v_x_1638_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
v___y_1652_ = v___x_1666_;
goto v___jp_1651_;
}
}
}
}
case 1:
{
lean_object* v_node_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1681_; 
v_node_1669_ = lean_ctor_get(v_v_1648_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_v_1648_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1671_ = v_v_1648_;
v_isShared_1672_ = v_isSharedCheck_1681_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_node_1669_);
lean_dec(v_v_1648_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1681_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
size_t v___x_1673_; size_t v___x_1674_; size_t v___x_1675_; size_t v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1679_; 
v___x_1673_ = ((size_t)5ULL);
v___x_1674_ = lean_usize_shift_right(v_x_1635_, v___x_1673_);
v___x_1675_ = ((size_t)1ULL);
v___x_1676_ = lean_usize_add(v_x_1636_, v___x_1675_);
v___x_1677_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_node_1669_, v___x_1674_, v___x_1676_, v_x_1637_, v_x_1638_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 0, v___x_1677_);
v___x_1679_ = v___x_1671_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1677_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
v___y_1652_ = v___x_1679_;
goto v___jp_1651_;
}
}
}
default: 
{
lean_object* v___x_1682_; 
v___x_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1682_, 0, v_x_1637_);
lean_ctor_set(v___x_1682_, 1, v_x_1638_);
v___y_1652_ = v___x_1682_;
goto v___jp_1651_;
}
}
v___jp_1651_:
{
lean_object* v___x_1653_; lean_object* v___x_1655_; 
v___x_1653_ = lean_array_fset(v_xs_x27_1650_, v_j_1642_, v___y_1652_);
lean_dec(v_j_1642_);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 0, v___x_1653_);
v___x_1655_ = v___x_1646_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
}
else
{
lean_object* v_ks_1685_; lean_object* v_vs_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1704_; 
v_ks_1685_ = lean_ctor_get(v_x_1634_, 0);
v_vs_1686_ = lean_ctor_get(v_x_1634_, 1);
v_isSharedCheck_1704_ = !lean_is_exclusive(v_x_1634_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1688_ = v_x_1634_;
v_isShared_1689_ = v_isSharedCheck_1704_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_vs_1686_);
lean_inc(v_ks_1685_);
lean_dec(v_x_1634_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1704_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1691_; 
if (v_isShared_1689_ == 0)
{
v___x_1691_ = v___x_1688_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_ks_1685_);
lean_ctor_set(v_reuseFailAlloc_1703_, 1, v_vs_1686_);
v___x_1691_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
lean_object* v_newNode_1692_; size_t v___x_1693_; uint8_t v___x_1694_; 
v_newNode_1692_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v___x_1691_, v_x_1637_, v_x_1638_);
v___x_1693_ = ((size_t)7ULL);
v___x_1694_ = lean_usize_dec_le(v___x_1693_, v_x_1636_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
v___x_1695_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1692_);
v___x_1696_ = lean_unsigned_to_nat(4u);
v___x_1697_ = lean_nat_dec_lt(v___x_1695_, v___x_1696_);
lean_dec(v___x_1695_);
if (v___x_1697_ == 0)
{
lean_object* v_ks_1698_; lean_object* v_vs_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
v_ks_1698_ = lean_ctor_get(v_newNode_1692_, 0);
lean_inc_ref(v_ks_1698_);
v_vs_1699_ = lean_ctor_get(v_newNode_1692_, 1);
lean_inc_ref(v_vs_1699_);
lean_dec_ref(v_newNode_1692_);
v___x_1700_ = lean_unsigned_to_nat(0u);
v___x_1701_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1702_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_x_1636_, v_ks_1698_, v_vs_1699_, v___x_1700_, v___x_1701_);
lean_dec_ref(v_vs_1699_);
lean_dec_ref(v_ks_1698_);
return v___x_1702_;
}
else
{
return v_newNode_1692_;
}
}
else
{
return v_newNode_1692_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(size_t v_depth_1705_, lean_object* v_keys_1706_, lean_object* v_vals_1707_, lean_object* v_i_1708_, lean_object* v_entries_1709_){
_start:
{
lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1710_ = lean_array_get_size(v_keys_1706_);
v___x_1711_ = lean_nat_dec_lt(v_i_1708_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_dec(v_i_1708_);
return v_entries_1709_;
}
else
{
lean_object* v_k_1712_; uint64_t v_configKey_1713_; lean_object* v_expr_1714_; lean_object* v_nargs_x3f_1715_; lean_object* v_v_1716_; uint64_t v___x_1717_; uint64_t v___y_1719_; 
v_k_1712_ = lean_array_fget_borrowed(v_keys_1706_, v_i_1708_);
v_configKey_1713_ = lean_ctor_get_uint64(v_k_1712_, sizeof(void*)*2);
v_expr_1714_ = lean_ctor_get(v_k_1712_, 0);
v_nargs_x3f_1715_ = lean_ctor_get(v_k_1712_, 1);
v_v_1716_ = lean_array_fget_borrowed(v_vals_1707_, v_i_1708_);
v___x_1717_ = l_Lean_Expr_hash(v_expr_1714_);
if (lean_obj_tag(v_nargs_x3f_1715_) == 0)
{
uint64_t v___x_1732_; 
v___x_1732_ = 11ULL;
v___y_1719_ = v___x_1732_;
goto v___jp_1718_;
}
else
{
lean_object* v_val_1733_; uint64_t v___x_1734_; uint64_t v___x_1735_; uint64_t v___x_1736_; 
v_val_1733_ = lean_ctor_get(v_nargs_x3f_1715_, 0);
v___x_1734_ = lean_uint64_of_nat(v_val_1733_);
v___x_1735_ = 13ULL;
v___x_1736_ = lean_uint64_mix_hash(v___x_1734_, v___x_1735_);
v___y_1719_ = v___x_1736_;
goto v___jp_1718_;
}
v___jp_1718_:
{
uint64_t v___x_1720_; uint64_t v___x_1721_; size_t v_h_1722_; size_t v___x_1723_; lean_object* v___x_1724_; size_t v___x_1725_; size_t v___x_1726_; size_t v___x_1727_; size_t v_h_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1720_ = lean_uint64_mix_hash(v___x_1717_, v___y_1719_);
v___x_1721_ = lean_uint64_mix_hash(v_configKey_1713_, v___x_1720_);
v_h_1722_ = lean_uint64_to_usize(v___x_1721_);
v___x_1723_ = ((size_t)5ULL);
v___x_1724_ = lean_unsigned_to_nat(1u);
v___x_1725_ = ((size_t)1ULL);
v___x_1726_ = lean_usize_sub(v_depth_1705_, v___x_1725_);
v___x_1727_ = lean_usize_mul(v___x_1723_, v___x_1726_);
v_h_1728_ = lean_usize_shift_right(v_h_1722_, v___x_1727_);
v___x_1729_ = lean_nat_add(v_i_1708_, v___x_1724_);
lean_dec(v_i_1708_);
lean_inc(v_v_1716_);
lean_inc(v_k_1712_);
v___x_1730_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_entries_1709_, v_h_1728_, v_depth_1705_, v_k_1712_, v_v_1716_);
v_i_1708_ = v___x_1729_;
v_entries_1709_ = v___x_1730_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_depth_1737_, lean_object* v_keys_1738_, lean_object* v_vals_1739_, lean_object* v_i_1740_, lean_object* v_entries_1741_){
_start:
{
size_t v_depth_boxed_1742_; lean_object* v_res_1743_; 
v_depth_boxed_1742_ = lean_unbox_usize(v_depth_1737_);
lean_dec(v_depth_1737_);
v_res_1743_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_boxed_1742_, v_keys_1738_, v_vals_1739_, v_i_1740_, v_entries_1741_);
lean_dec_ref(v_vals_1739_);
lean_dec_ref(v_keys_1738_);
return v_res_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg___boxed(lean_object* v_x_1744_, lean_object* v_x_1745_, lean_object* v_x_1746_, lean_object* v_x_1747_, lean_object* v_x_1748_){
_start:
{
size_t v_x_12698__boxed_1749_; size_t v_x_12699__boxed_1750_; lean_object* v_res_1751_; 
v_x_12698__boxed_1749_ = lean_unbox_usize(v_x_1745_);
lean_dec(v_x_1745_);
v_x_12699__boxed_1750_ = lean_unbox_usize(v_x_1746_);
lean_dec(v_x_1746_);
v_res_1751_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1744_, v_x_12698__boxed_1749_, v_x_12699__boxed_1750_, v_x_1747_, v_x_1748_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(lean_object* v_x_1752_, lean_object* v_x_1753_, lean_object* v_x_1754_){
_start:
{
uint64_t v_configKey_1755_; lean_object* v_expr_1756_; lean_object* v_nargs_x3f_1757_; uint64_t v___x_1758_; uint64_t v___y_1760_; 
v_configKey_1755_ = lean_ctor_get_uint64(v_x_1753_, sizeof(void*)*2);
v_expr_1756_ = lean_ctor_get(v_x_1753_, 0);
v_nargs_x3f_1757_ = lean_ctor_get(v_x_1753_, 1);
v___x_1758_ = l_Lean_Expr_hash(v_expr_1756_);
if (lean_obj_tag(v_nargs_x3f_1757_) == 0)
{
uint64_t v___x_1766_; 
v___x_1766_ = 11ULL;
v___y_1760_ = v___x_1766_;
goto v___jp_1759_;
}
else
{
lean_object* v_val_1767_; uint64_t v___x_1768_; uint64_t v___x_1769_; uint64_t v___x_1770_; 
v_val_1767_ = lean_ctor_get(v_nargs_x3f_1757_, 0);
v___x_1768_ = lean_uint64_of_nat(v_val_1767_);
v___x_1769_ = 13ULL;
v___x_1770_ = lean_uint64_mix_hash(v___x_1768_, v___x_1769_);
v___y_1760_ = v___x_1770_;
goto v___jp_1759_;
}
v___jp_1759_:
{
uint64_t v___x_1761_; uint64_t v___x_1762_; size_t v___x_1763_; size_t v___x_1764_; lean_object* v___x_1765_; 
v___x_1761_ = lean_uint64_mix_hash(v___x_1758_, v___y_1760_);
v___x_1762_ = lean_uint64_mix_hash(v_configKey_1755_, v___x_1761_);
v___x_1763_ = lean_uint64_to_usize(v___x_1762_);
v___x_1764_ = ((size_t)1ULL);
v___x_1765_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1752_, v___x_1763_, v___x_1764_, v_x_1753_, v_x_1754_);
return v___x_1765_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(lean_object* v_x_1771_){
_start:
{
if (lean_obj_tag(v_x_1771_) == 0)
{
uint8_t v___x_1772_; 
v___x_1772_ = 0;
return v___x_1772_;
}
else
{
lean_object* v_head_1773_; lean_object* v_tail_1774_; uint8_t v___x_1775_; 
v_head_1773_ = lean_ctor_get(v_x_1771_, 0);
v_tail_1774_ = lean_ctor_get(v_x_1771_, 1);
v___x_1775_ = l_Lean_Level_hasMVar(v_head_1773_);
if (v___x_1775_ == 0)
{
v_x_1771_ = v_tail_1774_;
goto _start;
}
else
{
return v___x_1775_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8___boxed(lean_object* v_x_1777_){
_start:
{
uint8_t v_res_1778_; lean_object* v_r_1779_; 
v_res_1778_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_x_1777_);
lean_dec(v_x_1777_);
v_r_1779_ = lean_box(v_res_1778_);
return v_r_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(lean_object* v_fn_1782_, lean_object* v_maxArgs_x3f_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v___f_1789_; lean_object* v___f_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___f_1789_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0));
lean_inc_n(v_maxArgs_x3f_1783_, 2);
lean_inc_ref_n(v_fn_1782_, 2);
v___f_1790_ = lean_alloc_closure((void*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed), 8, 3);
lean_closure_set(v___f_1790_, 0, v_fn_1782_);
lean_closure_set(v___f_1790_, 1, v_maxArgs_x3f_1783_);
lean_closure_set(v___f_1790_, 2, v___f_1789_);
v___x_1791_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_));
v___x_1792_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_24_;
v___x_1793_ = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_1782_, v_maxArgs_x3f_1783_, v_a_1784_);
if (lean_obj_tag(v___x_1793_) == 0)
{
lean_object* v_a_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1855_; 
v_a_1794_ = lean_ctor_get(v___x_1793_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___x_1793_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1796_ = v___x_1793_;
v_isShared_1797_ = v_isSharedCheck_1855_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_a_1794_);
lean_dec(v___x_1793_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1855_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v_finfo_1799_; lean_object* v___y_1800_; lean_object* v___x_1833_; lean_object* v_cache_1834_; lean_object* v_funInfo_1835_; lean_object* v___x_1836_; 
v___x_1833_ = lean_st_ref_get(v_a_1785_);
v_cache_1834_ = lean_ctor_get(v___x_1833_, 1);
lean_inc_ref(v_cache_1834_);
lean_dec(v___x_1833_);
v_funInfo_1835_ = lean_ctor_get(v_cache_1834_, 1);
lean_inc_ref(v_funInfo_1835_);
lean_dec_ref(v_cache_1834_);
v___x_1836_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_funInfo_1835_, v_a_1794_);
lean_dec_ref(v_funInfo_1835_);
if (lean_obj_tag(v___x_1836_) == 0)
{
if (lean_obj_tag(v_fn_1782_) == 4)
{
lean_object* v_declName_1837_; lean_object* v_us_1838_; uint8_t v___x_1839_; 
v_declName_1837_ = lean_ctor_get(v_fn_1782_, 0);
v_us_1838_ = lean_ctor_get(v_fn_1782_, 1);
v___x_1839_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_us_1838_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
lean_inc(v_us_1838_);
lean_inc_n(v_declName_1837_, 2);
lean_dec_ref_known(v_fn_1782_, 2);
v___x_1840_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1840_, 0, v_declName_1837_);
lean_ctor_set(v___x_1840_, 1, v_us_1838_);
lean_ctor_set(v___x_1840_, 2, v_maxArgs_x3f_1783_);
v___x_1841_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v___x_1791_, v___x_1792_, v_declName_1837_, v___x_1840_, v___f_1790_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_);
if (lean_obj_tag(v___x_1841_) == 0)
{
lean_object* v_a_1842_; 
v_a_1842_ = lean_ctor_get(v___x_1841_, 0);
lean_inc(v_a_1842_);
lean_dec_ref_known(v___x_1841_, 1);
v_finfo_1799_ = v_a_1842_;
v___y_1800_ = v_a_1785_;
goto v___jp_1798_;
}
else
{
lean_del_object(v___x_1796_);
lean_dec(v_a_1794_);
return v___x_1841_;
}
}
else
{
lean_object* v___x_1843_; 
lean_dec_ref(v___f_1790_);
lean_inc(v_a_1787_);
lean_inc_ref(v_a_1786_);
lean_inc(v_a_1785_);
lean_inc_ref(v_a_1784_);
v___x_1843_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1782_, v_maxArgs_x3f_1783_, v___f_1789_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_);
if (lean_obj_tag(v___x_1843_) == 0)
{
lean_object* v_a_1844_; 
v_a_1844_ = lean_ctor_get(v___x_1843_, 0);
lean_inc(v_a_1844_);
lean_dec_ref_known(v___x_1843_, 1);
v_finfo_1799_ = v_a_1844_;
v___y_1800_ = v_a_1785_;
goto v___jp_1798_;
}
else
{
lean_del_object(v___x_1796_);
lean_dec(v_a_1794_);
return v___x_1843_;
}
}
}
else
{
lean_object* v___x_1845_; 
lean_dec_ref(v___f_1790_);
lean_inc(v_a_1787_);
lean_inc_ref(v_a_1786_);
lean_inc(v_a_1785_);
lean_inc_ref(v_a_1784_);
v___x_1845_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1782_, v_maxArgs_x3f_1783_, v___f_1789_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_);
if (lean_obj_tag(v___x_1845_) == 0)
{
lean_object* v_a_1846_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
v_finfo_1799_ = v_a_1846_;
v___y_1800_ = v_a_1785_;
goto v___jp_1798_;
}
else
{
lean_del_object(v___x_1796_);
lean_dec(v_a_1794_);
return v___x_1845_;
}
}
}
else
{
lean_object* v_val_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
lean_del_object(v___x_1796_);
lean_dec(v_a_1794_);
lean_dec_ref(v___f_1790_);
lean_dec(v_maxArgs_x3f_1783_);
lean_dec_ref(v_fn_1782_);
v_val_1847_ = lean_ctor_get(v___x_1836_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1836_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1836_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_val_1847_);
lean_dec(v___x_1836_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
lean_ctor_set_tag(v___x_1849_, 0);
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_val_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
v___jp_1798_:
{
lean_object* v___x_1801_; lean_object* v_cache_1802_; lean_object* v_mctx_1803_; lean_object* v_zetaDeltaFVarIds_1804_; lean_object* v_postponed_1805_; lean_object* v_diag_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1832_; 
v___x_1801_ = lean_st_ref_take(v___y_1800_);
v_cache_1802_ = lean_ctor_get(v___x_1801_, 1);
v_mctx_1803_ = lean_ctor_get(v___x_1801_, 0);
v_zetaDeltaFVarIds_1804_ = lean_ctor_get(v___x_1801_, 2);
v_postponed_1805_ = lean_ctor_get(v___x_1801_, 3);
v_diag_1806_ = lean_ctor_get(v___x_1801_, 4);
v_isSharedCheck_1832_ = !lean_is_exclusive(v___x_1801_);
if (v_isSharedCheck_1832_ == 0)
{
v___x_1808_ = v___x_1801_;
v_isShared_1809_ = v_isSharedCheck_1832_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_diag_1806_);
lean_inc(v_postponed_1805_);
lean_inc(v_zetaDeltaFVarIds_1804_);
lean_inc(v_cache_1802_);
lean_inc(v_mctx_1803_);
lean_dec(v___x_1801_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1832_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v_inferType_1810_; lean_object* v_funInfo_1811_; lean_object* v_synthInstance_1812_; lean_object* v_whnf_1813_; lean_object* v_defEqTrans_1814_; lean_object* v_defEqPerm_1815_; lean_object* v_unfold_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1831_; 
v_inferType_1810_ = lean_ctor_get(v_cache_1802_, 0);
v_funInfo_1811_ = lean_ctor_get(v_cache_1802_, 1);
v_synthInstance_1812_ = lean_ctor_get(v_cache_1802_, 2);
v_whnf_1813_ = lean_ctor_get(v_cache_1802_, 3);
v_defEqTrans_1814_ = lean_ctor_get(v_cache_1802_, 4);
v_defEqPerm_1815_ = lean_ctor_get(v_cache_1802_, 5);
v_unfold_1816_ = lean_ctor_get(v_cache_1802_, 6);
v_isSharedCheck_1831_ = !lean_is_exclusive(v_cache_1802_);
if (v_isSharedCheck_1831_ == 0)
{
v___x_1818_ = v_cache_1802_;
v_isShared_1819_ = v_isSharedCheck_1831_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_unfold_1816_);
lean_inc(v_defEqPerm_1815_);
lean_inc(v_defEqTrans_1814_);
lean_inc(v_whnf_1813_);
lean_inc(v_synthInstance_1812_);
lean_inc(v_funInfo_1811_);
lean_inc(v_inferType_1810_);
lean_dec(v_cache_1802_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1831_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
lean_object* v___x_1820_; lean_object* v___x_1822_; 
lean_inc_ref(v_finfo_1799_);
v___x_1820_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_funInfo_1811_, v_a_1794_, v_finfo_1799_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 1, v___x_1820_);
v___x_1822_ = v___x_1818_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_inferType_1810_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1830_, 2, v_synthInstance_1812_);
lean_ctor_set(v_reuseFailAlloc_1830_, 3, v_whnf_1813_);
lean_ctor_set(v_reuseFailAlloc_1830_, 4, v_defEqTrans_1814_);
lean_ctor_set(v_reuseFailAlloc_1830_, 5, v_defEqPerm_1815_);
lean_ctor_set(v_reuseFailAlloc_1830_, 6, v_unfold_1816_);
v___x_1822_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1824_; 
if (v_isShared_1809_ == 0)
{
lean_ctor_set(v___x_1808_, 1, v___x_1822_);
v___x_1824_ = v___x_1808_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v_mctx_1803_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1829_, 2, v_zetaDeltaFVarIds_1804_);
lean_ctor_set(v_reuseFailAlloc_1829_, 3, v_postponed_1805_);
lean_ctor_set(v_reuseFailAlloc_1829_, 4, v_diag_1806_);
v___x_1824_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1825_; lean_object* v___x_1827_; 
v___x_1825_ = lean_st_ref_put(v___y_1800_, v___x_1824_);
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 0, v_finfo_1799_);
v___x_1827_ = v___x_1796_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_finfo_1799_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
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
lean_object* v_a_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1863_; 
lean_dec_ref(v___f_1790_);
lean_dec(v_maxArgs_x3f_1783_);
lean_dec_ref(v_fn_1782_);
v_a_1856_ = lean_ctor_get(v___x_1793_, 0);
v_isSharedCheck_1863_ = !lean_is_exclusive(v___x_1793_);
if (v_isSharedCheck_1863_ == 0)
{
v___x_1858_ = v___x_1793_;
v_isShared_1859_ = v_isSharedCheck_1863_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_a_1856_);
lean_dec(v___x_1793_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1863_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v___x_1861_; 
if (v_isShared_1859_ == 0)
{
v___x_1861_ = v___x_1858_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_a_1856_);
v___x_1861_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
return v___x_1861_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___boxed(lean_object* v_fn_1864_, lean_object* v_maxArgs_x3f_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v_res_1871_; 
v_res_1871_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_1864_, v_maxArgs_x3f_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_);
lean_dec(v_a_1869_);
lean_dec_ref(v_a_1868_);
lean_dec(v_a_1867_);
lean_dec_ref(v_a_1866_);
return v_res_1871_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(lean_object* v_upperBound_1872_, lean_object* v_val_1873_, lean_object* v___x_1874_, lean_object* v_fvars_1875_, lean_object* v_next_1876_, lean_object* v_upperBound_1877_, lean_object* v_inst_1878_, lean_object* v_R_1879_, lean_object* v_a_1880_, lean_object* v_b_1881_, lean_object* v_c_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_1872_, v_val_1873_, v___x_1874_, v_fvars_1875_, v_next_1876_, v_upperBound_1877_, v_a_1880_, v_b_1881_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___boxed(lean_object* v_upperBound_1889_, lean_object* v_val_1890_, lean_object* v___x_1891_, lean_object* v_fvars_1892_, lean_object* v_next_1893_, lean_object* v_upperBound_1894_, lean_object* v_inst_1895_, lean_object* v_R_1896_, lean_object* v_a_1897_, lean_object* v_b_1898_, lean_object* v_c_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
v_res_1905_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(v_upperBound_1889_, v_val_1890_, v___x_1891_, v_fvars_1892_, v_next_1893_, v_upperBound_1894_, v_inst_1895_, v_R_1896_, v_a_1897_, v_b_1898_, v_c_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v_upperBound_1894_);
lean_dec(v_next_1893_);
lean_dec_ref(v_fvars_1892_);
lean_dec_ref(v___x_1891_);
lean_dec_ref(v_val_1890_);
lean_dec(v_upperBound_1889_);
return v_res_1905_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(lean_object* v_upperBound_1906_, lean_object* v_fvars_1907_, lean_object* v_inst_1908_, lean_object* v_R_1909_, lean_object* v_a_1910_, lean_object* v_b_1911_, lean_object* v_c_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
lean_object* v___x_1918_; 
v___x_1918_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_1906_, v_fvars_1907_, v_a_1910_, v_b_1911_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___boxed(lean_object* v_upperBound_1919_, lean_object* v_fvars_1920_, lean_object* v_inst_1921_, lean_object* v_R_1922_, lean_object* v_a_1923_, lean_object* v_b_1924_, lean_object* v_c_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_){
_start:
{
lean_object* v_res_1931_; 
v_res_1931_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(v_upperBound_1919_, v_fvars_1920_, v_inst_1921_, v_R_1922_, v_a_1923_, v_b_1924_, v_c_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
lean_dec(v___y_1927_);
lean_dec_ref(v___y_1926_);
lean_dec_ref(v_fvars_1920_);
lean_dec(v_upperBound_1919_);
return v_res_1931_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6(lean_object* v_00_u03b2_1932_, lean_object* v_x_1933_, lean_object* v_x_1934_, lean_object* v_x_1935_){
_start:
{
lean_object* v___x_1936_; 
v___x_1936_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_x_1933_, v_x_1934_, v_x_1935_);
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(lean_object* v_00_u03b2_1937_, lean_object* v_x_1938_, lean_object* v_x_1939_){
_start:
{
lean_object* v___x_1940_; 
v___x_1940_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1938_, v_x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___boxed(lean_object* v_00_u03b2_1941_, lean_object* v_x_1942_, lean_object* v_x_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(v_00_u03b2_1941_, v_x_1942_, v_x_1943_);
lean_dec_ref(v_x_1943_);
lean_dec_ref(v_x_1942_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(lean_object* v_00_u03b2_1945_, lean_object* v_msg_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v___x_1952_; 
v___x_1952_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1953_, lean_object* v_msg_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v_res_1960_; 
v_res_1960_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(v_00_u03b2_1953_, v_msg_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(lean_object* v_00_u03b2_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_forConst_1964_, lean_object* v_key_1965_, lean_object* v_realize_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_){
_start:
{
lean_object* v___x_1972_; 
v___x_1972_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1962_, v_inst_1963_, v_forConst_1964_, v_key_1965_, v_realize_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___boxed(lean_object* v_00_u03b2_1973_, lean_object* v_inst_1974_, lean_object* v_inst_1975_, lean_object* v_forConst_1976_, lean_object* v_key_1977_, lean_object* v_realize_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(v_00_u03b2_1973_, v_inst_1974_, v_inst_1975_, v_forConst_1976_, v_key_1977_, v_realize_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_);
lean_dec(v_a_1982_);
lean_dec_ref(v_a_1981_);
lean_dec(v_a_1980_);
lean_dec_ref(v_a_1979_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(lean_object* v_00_u03b2_1985_, lean_object* v_x_1986_, size_t v_x_1987_, size_t v_x_1988_, lean_object* v_x_1989_, lean_object* v_x_1990_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1986_, v_x_1987_, v_x_1988_, v_x_1989_, v_x_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1992_, lean_object* v_x_1993_, lean_object* v_x_1994_, lean_object* v_x_1995_, lean_object* v_x_1996_, lean_object* v_x_1997_){
_start:
{
size_t v_x_13143__boxed_1998_; size_t v_x_13144__boxed_1999_; lean_object* v_res_2000_; 
v_x_13143__boxed_1998_ = lean_unbox_usize(v_x_1994_);
lean_dec(v_x_1994_);
v_x_13144__boxed_1999_ = lean_unbox_usize(v_x_1995_);
lean_dec(v_x_1995_);
v_res_2000_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(v_00_u03b2_1992_, v_x_1993_, v_x_13143__boxed_1998_, v_x_13144__boxed_1999_, v_x_1996_, v_x_1997_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(lean_object* v_00_u03b2_2001_, lean_object* v_x_2002_, size_t v_x_2003_, lean_object* v_x_2004_){
_start:
{
lean_object* v___x_2005_; 
v___x_2005_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_2002_, v_x_2003_, v_x_2004_);
return v___x_2005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___boxed(lean_object* v_00_u03b2_2006_, lean_object* v_x_2007_, lean_object* v_x_2008_, lean_object* v_x_2009_){
_start:
{
size_t v_x_13160__boxed_2010_; lean_object* v_res_2011_; 
v_x_13160__boxed_2010_ = lean_unbox_usize(v_x_2008_);
lean_dec(v_x_2008_);
v_res_2011_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(v_00_u03b2_2006_, v_x_2007_, v_x_13160__boxed_2010_, v_x_2009_);
lean_dec_ref(v_x_2009_);
lean_dec_ref(v_x_2007_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9(lean_object* v_00_u03b2_2012_, lean_object* v_n_2013_, lean_object* v_k_2014_, lean_object* v_v_2015_){
_start:
{
lean_object* v___x_2016_; 
v___x_2016_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v_n_2013_, v_k_2014_, v_v_2015_);
return v___x_2016_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(lean_object* v_00_u03b2_2017_, size_t v_depth_2018_, lean_object* v_keys_2019_, lean_object* v_vals_2020_, lean_object* v_heq_2021_, lean_object* v_i_2022_, lean_object* v_entries_2023_){
_start:
{
lean_object* v___x_2024_; 
v___x_2024_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_2018_, v_keys_2019_, v_vals_2020_, v_i_2022_, v_entries_2023_);
return v___x_2024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b2_2025_, lean_object* v_depth_2026_, lean_object* v_keys_2027_, lean_object* v_vals_2028_, lean_object* v_heq_2029_, lean_object* v_i_2030_, lean_object* v_entries_2031_){
_start:
{
size_t v_depth_boxed_2032_; lean_object* v_res_2033_; 
v_depth_boxed_2032_ = lean_unbox_usize(v_depth_2026_);
lean_dec(v_depth_2026_);
v_res_2033_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(v_00_u03b2_2025_, v_depth_boxed_2032_, v_keys_2027_, v_vals_2028_, v_heq_2029_, v_i_2030_, v_entries_2031_);
lean_dec_ref(v_vals_2028_);
lean_dec_ref(v_keys_2027_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(lean_object* v_00_u03b2_2034_, lean_object* v_keys_2035_, lean_object* v_vals_2036_, lean_object* v_heq_2037_, lean_object* v_i_2038_, lean_object* v_k_2039_){
_start:
{
lean_object* v___x_2040_; 
v___x_2040_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_2035_, v_vals_2036_, v_i_2038_, v_k_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___boxed(lean_object* v_00_u03b2_2041_, lean_object* v_keys_2042_, lean_object* v_vals_2043_, lean_object* v_heq_2044_, lean_object* v_i_2045_, lean_object* v_k_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(v_00_u03b2_2041_, v_keys_2042_, v_vals_2043_, v_heq_2044_, v_i_2045_, v_k_2046_);
lean_dec_ref(v_k_2046_);
lean_dec_ref(v_vals_2043_);
lean_dec_ref(v_keys_2042_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(lean_object* v_00_u03b2_2048_, lean_object* v_x_2049_, lean_object* v_x_2050_){
_start:
{
lean_object* v___x_2051_; 
v___x_2051_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_2049_, v_x_2050_);
return v___x_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___boxed(lean_object* v_00_u03b2_2052_, lean_object* v_x_2053_, lean_object* v_x_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(v_00_u03b2_2052_, v_x_2053_, v_x_2054_);
lean_dec_ref(v_x_2054_);
lean_dec_ref(v_x_2053_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18(lean_object* v_00_u03b2_2056_, lean_object* v_x_2057_, lean_object* v_x_2058_, lean_object* v_x_2059_){
_start:
{
lean_object* v___x_2060_; 
v___x_2060_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v_x_2057_, v_x_2058_, v_x_2059_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14(lean_object* v_00_u03b2_2061_, lean_object* v_x_2062_, lean_object* v_x_2063_, lean_object* v_x_2064_, lean_object* v_x_2065_){
_start:
{
lean_object* v___x_2066_; 
v___x_2066_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_x_2062_, v_x_2063_, v_x_2064_, v_x_2065_);
return v___x_2066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(lean_object* v_00_u03b2_2067_, lean_object* v_x_2068_, size_t v_x_2069_, lean_object* v_x_2070_){
_start:
{
lean_object* v___x_2071_; 
v___x_2071_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_2068_, v_x_2069_, v_x_2070_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___boxed(lean_object* v_00_u03b2_2072_, lean_object* v_x_2073_, lean_object* v_x_2074_, lean_object* v_x_2075_){
_start:
{
size_t v_x_13203__boxed_2076_; lean_object* v_res_2077_; 
v_x_13203__boxed_2076_ = lean_unbox_usize(v_x_2074_);
lean_dec(v_x_2074_);
v_res_2077_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(v_00_u03b2_2072_, v_x_2073_, v_x_13203__boxed_2076_, v_x_2075_);
lean_dec_ref(v_x_2075_);
lean_dec_ref(v_x_2073_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(lean_object* v_00_u03b2_2078_, lean_object* v_x_2079_, size_t v_x_2080_, size_t v_x_2081_, lean_object* v_x_2082_, lean_object* v_x_2083_){
_start:
{
lean_object* v___x_2084_; 
v___x_2084_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_2079_, v_x_2080_, v_x_2081_, v_x_2082_, v_x_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___boxed(lean_object* v_00_u03b2_2085_, lean_object* v_x_2086_, lean_object* v_x_2087_, lean_object* v_x_2088_, lean_object* v_x_2089_, lean_object* v_x_2090_){
_start:
{
size_t v_x_13214__boxed_2091_; size_t v_x_13215__boxed_2092_; lean_object* v_res_2093_; 
v_x_13214__boxed_2091_ = lean_unbox_usize(v_x_2087_);
lean_dec(v_x_2087_);
v_x_13215__boxed_2092_ = lean_unbox_usize(v_x_2088_);
lean_dec(v_x_2088_);
v_res_2093_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(v_00_u03b2_2085_, v_x_2086_, v_x_13214__boxed_2091_, v_x_13215__boxed_2092_, v_x_2089_, v_x_2090_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(lean_object* v_00_u03b2_2094_, lean_object* v_keys_2095_, lean_object* v_vals_2096_, lean_object* v_heq_2097_, lean_object* v_i_2098_, lean_object* v_k_2099_){
_start:
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_2095_, v_vals_2096_, v_i_2098_, v_k_2099_);
return v___x_2100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___boxed(lean_object* v_00_u03b2_2101_, lean_object* v_keys_2102_, lean_object* v_vals_2103_, lean_object* v_heq_2104_, lean_object* v_i_2105_, lean_object* v_k_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(v_00_u03b2_2101_, v_keys_2102_, v_vals_2103_, v_heq_2104_, v_i_2105_, v_k_2106_);
lean_dec_ref(v_k_2106_);
lean_dec_ref(v_vals_2103_);
lean_dec_ref(v_keys_2102_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24(lean_object* v_00_u03b2_2108_, lean_object* v_n_2109_, lean_object* v_k_2110_, lean_object* v_v_2111_){
_start:
{
lean_object* v___x_2112_; 
v___x_2112_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v_n_2109_, v_k_2110_, v_v_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(lean_object* v_00_u03b2_2113_, size_t v_depth_2114_, lean_object* v_keys_2115_, lean_object* v_vals_2116_, lean_object* v_heq_2117_, lean_object* v_i_2118_, lean_object* v_entries_2119_){
_start:
{
lean_object* v___x_2120_; 
v___x_2120_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_2114_, v_keys_2115_, v_vals_2116_, v_i_2118_, v_entries_2119_);
return v___x_2120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___boxed(lean_object* v_00_u03b2_2121_, lean_object* v_depth_2122_, lean_object* v_keys_2123_, lean_object* v_vals_2124_, lean_object* v_heq_2125_, lean_object* v_i_2126_, lean_object* v_entries_2127_){
_start:
{
size_t v_depth_boxed_2128_; lean_object* v_res_2129_; 
v_depth_boxed_2128_ = lean_unbox_usize(v_depth_2122_);
lean_dec(v_depth_2122_);
v_res_2129_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(v_00_u03b2_2121_, v_depth_boxed_2128_, v_keys_2123_, v_vals_2124_, v_heq_2125_, v_i_2126_, v_entries_2127_);
lean_dec_ref(v_vals_2124_);
lean_dec_ref(v_keys_2123_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25(lean_object* v_00_u03b2_2130_, lean_object* v_x_2131_, lean_object* v_x_2132_, lean_object* v_x_2133_, lean_object* v_x_2134_){
_start:
{
lean_object* v___x_2135_; 
v___x_2135_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_x_2131_, v_x_2132_, v_x_2133_, v_x_2134_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo(lean_object* v_fn_2136_, lean_object* v_maxArgs_x3f_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_2136_, v_maxArgs_x3f_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object* v_fn_2144_, lean_object* v_maxArgs_x3f_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_){
_start:
{
lean_object* v_res_2151_; 
v_res_2151_ = l_Lean_Meta_getFunInfo(v_fn_2144_, v_maxArgs_x3f_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
lean_dec(v_a_2149_);
lean_dec_ref(v_a_2148_);
lean_dec(v_a_2147_);
lean_dec_ref(v_a_2146_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object* v_fn_2152_, lean_object* v_nargs_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2159_, 0, v_nargs_2153_);
v___x_2160_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_2152_, v___x_2159_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object* v_fn_2161_, lean_object* v_nargs_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_){
_start:
{
lean_object* v_res_2168_; 
v_res_2168_ = l_Lean_Meta_getFunInfoNArgs(v_fn_2161_, v_nargs_2162_, v_a_2163_, v_a_2164_, v_a_2165_, v_a_2166_);
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
lean_dec(v_a_2164_);
lean_dec_ref(v_a_2163_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity(lean_object* v_info_2169_){
_start:
{
lean_object* v_paramInfo_2170_; lean_object* v___x_2171_; 
v_paramInfo_2170_ = lean_ctor_get(v_info_2169_, 0);
v___x_2171_ = lean_array_get_size(v_paramInfo_2170_);
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity___boxed(lean_object* v_info_2172_){
_start:
{
lean_object* v_res_2173_; 
v_res_2173_ = l_Lean_Meta_FunInfo_getArity(v_info_2172_);
lean_dec_ref(v_info_2172_);
return v_res_2173_;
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
