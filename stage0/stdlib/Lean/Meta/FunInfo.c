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
lean_object* v_a_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_193_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_193_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_193_ == 0)
{
v___x_132_ = v___x_129_;
v_isShared_133_ = v_isSharedCheck_193_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_a_130_);
lean_dec(v___x_129_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_193_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v_finfo_135_; lean_object* v___y_136_; lean_object* v___x_171_; lean_object* v_cache_172_; lean_object* v_funInfo_173_; lean_object* v___x_174_; 
v___x_171_ = lean_st_ref_get(v_a_118_);
v_cache_172_ = lean_ctor_get(v___x_171_, 1);
lean_inc_ref(v_cache_172_);
lean_dec(v___x_171_);
v_funInfo_173_ = lean_ctor_get(v_cache_172_, 1);
lean_inc_ref(v_funInfo_173_);
lean_dec_ref(v_cache_172_);
lean_inc(v_a_130_);
v___x_174_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_123_, v___x_124_, v_funInfo_173_, v_a_130_);
lean_dec_ref(v_funInfo_173_);
if (lean_obj_tag(v___x_174_) == 0)
{
if (lean_obj_tag(v_fn_114_) == 4)
{
lean_object* v_declName_175_; lean_object* v_us_176_; uint8_t v___x_177_; 
v_declName_175_ = lean_ctor_get(v_fn_114_, 0);
lean_inc(v_declName_175_);
v_us_176_ = lean_ctor_get(v_fn_114_, 1);
lean_inc_n(v_us_176_, 2);
lean_dec_ref_known(v_fn_114_, 2);
v___x_177_ = l_List_any___redArg(v_us_176_, v___f_122_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; lean_object* v___x_179_; 
lean_inc(v_declName_175_);
v___x_178_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_178_, 0, v_declName_175_);
lean_ctor_set(v___x_178_, 1, v_us_176_);
lean_ctor_set(v___x_178_, 2, v_maxArgs_x3f_115_);
v___x_179_ = l_Lean_Meta_realizeValue___redArg(v___x_125_, v___x_126_, v___x_127_, v___x_128_, v_declName_175_, v___x_178_, v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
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
else
{
lean_object* v___x_181_; 
lean_dec(v_us_176_);
lean_dec(v_declName_175_);
lean_dec(v_maxArgs_x3f_115_);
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
lean_object* v___x_183_; 
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_183_ = lean_apply_5(v_k_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
if (lean_obj_tag(v___x_183_) == 0)
{
lean_object* v_a_184_; 
v_a_184_ = lean_ctor_get(v___x_183_, 0);
lean_inc(v_a_184_);
lean_dec_ref_known(v___x_183_, 1);
v_finfo_135_ = v_a_184_;
v___y_136_ = v_a_118_;
goto v___jp_134_;
}
else
{
lean_del_object(v___x_132_);
lean_dec(v_a_130_);
return v___x_183_;
}
}
}
else
{
lean_object* v_val_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_192_; 
lean_del_object(v___x_132_);
lean_dec(v_a_130_);
lean_dec_ref(v_k_116_);
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
v_val_185_ = lean_ctor_get(v___x_174_, 0);
v_isSharedCheck_192_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_192_ == 0)
{
v___x_187_ = v___x_174_;
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_val_185_);
lean_dec(v___x_174_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
lean_ctor_set_tag(v___x_187_, 0);
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_val_185_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return v___x_190_;
}
}
}
v___jp_134_:
{
lean_object* v___x_137_; lean_object* v_cache_138_; lean_object* v_mctx_139_; lean_object* v_zetaDeltaFVarIds_140_; lean_object* v_postponed_141_; lean_object* v_diag_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_170_; 
v___x_137_ = lean_st_ref_take(v___y_136_);
v_cache_138_ = lean_ctor_get(v___x_137_, 1);
v_mctx_139_ = lean_ctor_get(v___x_137_, 0);
v_zetaDeltaFVarIds_140_ = lean_ctor_get(v___x_137_, 2);
v_postponed_141_ = lean_ctor_get(v___x_137_, 3);
v_diag_142_ = lean_ctor_get(v___x_137_, 4);
v_isSharedCheck_170_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_170_ == 0)
{
v___x_144_ = v___x_137_;
v_isShared_145_ = v_isSharedCheck_170_;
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
v_isShared_145_ = v_isSharedCheck_170_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v_inferType_146_; lean_object* v_funInfo_147_; lean_object* v_synthInstance_148_; lean_object* v_whnf_149_; lean_object* v_defEqTrans_150_; lean_object* v_defEqPerm_151_; lean_object* v_unfold_152_; lean_object* v_noIota_153_; lean_object* v_noSmartUnfolding_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_169_; 
v_inferType_146_ = lean_ctor_get(v_cache_138_, 0);
v_funInfo_147_ = lean_ctor_get(v_cache_138_, 1);
v_synthInstance_148_ = lean_ctor_get(v_cache_138_, 2);
v_whnf_149_ = lean_ctor_get(v_cache_138_, 3);
v_defEqTrans_150_ = lean_ctor_get(v_cache_138_, 4);
v_defEqPerm_151_ = lean_ctor_get(v_cache_138_, 5);
v_unfold_152_ = lean_ctor_get(v_cache_138_, 6);
v_noIota_153_ = lean_ctor_get(v_cache_138_, 7);
v_noSmartUnfolding_154_ = lean_ctor_get(v_cache_138_, 8);
v_isSharedCheck_169_ = !lean_is_exclusive(v_cache_138_);
if (v_isSharedCheck_169_ == 0)
{
v___x_156_ = v_cache_138_;
v_isShared_157_ = v_isSharedCheck_169_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_noSmartUnfolding_154_);
lean_inc(v_noIota_153_);
lean_inc(v_unfold_152_);
lean_inc(v_defEqPerm_151_);
lean_inc(v_defEqTrans_150_);
lean_inc(v_whnf_149_);
lean_inc(v_synthInstance_148_);
lean_inc(v_funInfo_147_);
lean_inc(v_inferType_146_);
lean_dec(v_cache_138_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_169_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_158_; lean_object* v___x_160_; 
lean_inc_ref(v_finfo_135_);
v___x_158_ = l_Lean_PersistentHashMap_insert___redArg(v___x_123_, v___x_124_, v_funInfo_147_, v_a_130_, v_finfo_135_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 1, v___x_158_);
v___x_160_ = v___x_156_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_inferType_146_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v_synthInstance_148_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_whnf_149_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v_defEqTrans_150_);
lean_ctor_set(v_reuseFailAlloc_168_, 5, v_defEqPerm_151_);
lean_ctor_set(v_reuseFailAlloc_168_, 6, v_unfold_152_);
lean_ctor_set(v_reuseFailAlloc_168_, 7, v_noIota_153_);
lean_ctor_set(v_reuseFailAlloc_168_, 8, v_noSmartUnfolding_154_);
v___x_160_ = v_reuseFailAlloc_168_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
lean_object* v___x_162_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 1, v___x_160_);
v___x_162_ = v___x_144_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_mctx_139_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_167_, 2, v_zetaDeltaFVarIds_140_);
lean_ctor_set(v_reuseFailAlloc_167_, 3, v_postponed_141_);
lean_ctor_set(v_reuseFailAlloc_167_, 4, v_diag_142_);
v___x_162_ = v_reuseFailAlloc_167_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_163_ = lean_st_ref_put(v___y_136_, v___x_162_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 0, v_finfo_135_);
v___x_165_ = v___x_132_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_finfo_135_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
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
lean_object* v_a_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_201_; 
lean_dec_ref(v_k_116_);
lean_dec(v_maxArgs_x3f_115_);
lean_dec_ref(v_fn_114_);
v_a_194_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_201_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_201_ == 0)
{
v___x_196_ = v___x_129_;
v_isShared_197_ = v_isSharedCheck_201_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_a_194_);
lean_dec(v___x_129_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_201_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v___x_199_; 
if (v_isShared_197_ == 0)
{
v___x_199_ = v___x_196_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_a_194_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___boxed(lean_object* v_fn_202_, lean_object* v_maxArgs_x3f_203_, lean_object* v_k_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(v_fn_202_, v_maxArgs_x3f_203_, v_k_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
return v_res_210_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(lean_object* v_k_211_, lean_object* v_t_212_){
_start:
{
if (lean_obj_tag(v_t_212_) == 0)
{
lean_object* v_k_213_; lean_object* v_l_214_; lean_object* v_r_215_; uint8_t v___x_216_; 
v_k_213_ = lean_ctor_get(v_t_212_, 1);
v_l_214_ = lean_ctor_get(v_t_212_, 3);
v_r_215_ = lean_ctor_get(v_t_212_, 4);
v___x_216_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_211_, v_k_213_);
switch(v___x_216_)
{
case 0:
{
v_t_212_ = v_l_214_;
goto _start;
}
case 1:
{
uint8_t v___x_218_; 
v___x_218_ = 1;
return v___x_218_;
}
default: 
{
v_t_212_ = v_r_215_;
goto _start;
}
}
}
else
{
uint8_t v___x_220_; 
v___x_220_ = 0;
return v___x_220_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg___boxed(lean_object* v_k_221_, lean_object* v_t_222_){
_start:
{
uint8_t v_res_223_; lean_object* v_r_224_; 
v_res_223_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v_k_221_, v_t_222_);
lean_dec(v_t_222_);
lean_dec(v_k_221_);
v_r_224_ = lean_box(v_res_223_);
return v_r_224_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(lean_object* v_fvars_225_, lean_object* v_fvarSet_226_, lean_object* v_as_227_, size_t v_i_228_, size_t v_stop_229_, lean_object* v_b_230_){
_start:
{
lean_object* v___y_232_; uint8_t v___x_236_; 
v___x_236_ = lean_usize_dec_eq(v_i_228_, v_stop_229_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_237_ = l_Lean_instInhabitedExpr;
v___x_238_ = lean_array_uget_borrowed(v_as_227_, v_i_228_);
v___x_239_ = lean_array_get_borrowed(v___x_237_, v_fvars_225_, v___x_238_);
v___x_240_ = l_Lean_Expr_fvarId_x21(v___x_239_);
v___x_241_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v___x_240_, v_fvarSet_226_);
lean_dec(v___x_240_);
if (v___x_241_ == 0)
{
v___y_232_ = v_b_230_;
goto v___jp_231_;
}
else
{
lean_object* v___x_242_; 
lean_inc(v___x_238_);
v___x_242_ = lean_array_push(v_b_230_, v___x_238_);
v___y_232_ = v___x_242_;
goto v___jp_231_;
}
}
else
{
return v_b_230_;
}
v___jp_231_:
{
size_t v___x_233_; size_t v___x_234_; 
v___x_233_ = ((size_t)1ULL);
v___x_234_ = lean_usize_add(v_i_228_, v___x_233_);
v_i_228_ = v___x_234_;
v_b_230_ = v___y_232_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1___boxed(lean_object* v_fvars_243_, lean_object* v_fvarSet_244_, lean_object* v_as_245_, lean_object* v_i_246_, lean_object* v_stop_247_, lean_object* v_b_248_){
_start:
{
size_t v_i_boxed_249_; size_t v_stop_boxed_250_; lean_object* v_res_251_; 
v_i_boxed_249_ = lean_unbox_usize(v_i_246_);
lean_dec(v_i_246_);
v_stop_boxed_250_ = lean_unbox_usize(v_stop_247_);
lean_dec(v_stop_247_);
v_res_251_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(v_fvars_243_, v_fvarSet_244_, v_as_245_, v_i_boxed_249_, v_stop_boxed_250_, v_b_248_);
lean_dec_ref(v_as_245_);
lean_dec(v_fvarSet_244_);
lean_dec_ref(v_fvars_243_);
return v_res_251_;
}
}
static lean_object* _init_l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_254_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0));
v___x_255_ = lean_box(1);
v___x_256_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_255_, v___x_254_);
return v___x_256_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(lean_object* v_fvars_257_, lean_object* v_e_258_){
_start:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_259_ = lean_array_get_size(v_fvars_257_);
v___x_260_ = l_Array_range(v___x_259_);
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = lean_array_get_size(v___x_260_);
v___x_263_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__0));
v___x_264_ = lean_nat_dec_lt(v___x_261_, v___x_262_);
if (v___x_264_ == 0)
{
lean_dec_ref(v___x_260_);
lean_dec_ref(v_e_258_);
return v___x_263_;
}
else
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v_fvarSet_267_; size_t v___x_268_; size_t v___x_269_; lean_object* v___x_270_; 
v___x_265_ = lean_obj_once(&l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1, &l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1_once, _init_l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___closed__1);
v___x_266_ = l_Lean_collectFVars(v___x_265_, v_e_258_);
v_fvarSet_267_ = lean_ctor_get(v___x_266_, 1);
lean_inc(v_fvarSet_267_);
lean_dec_ref(v___x_266_);
v___x_268_ = ((size_t)0ULL);
v___x_269_ = lean_usize_of_nat(v___x_262_);
v___x_270_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__1(v_fvars_257_, v_fvarSet_267_, v___x_260_, v___x_268_, v___x_269_, v___x_263_);
lean_dec_ref(v___x_260_);
lean_dec(v_fvarSet_267_);
return v___x_270_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps___boxed(lean_object* v_fvars_271_, lean_object* v_e_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_271_, v_e_272_);
lean_dec_ref(v_fvars_271_);
return v_res_273_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(lean_object* v_00_u03b2_274_, lean_object* v_k_275_, lean_object* v_t_276_){
_start:
{
uint8_t v___x_277_; 
v___x_277_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v_k_275_, v_t_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___boxed(lean_object* v_00_u03b2_278_, lean_object* v_k_279_, lean_object* v_t_280_){
_start:
{
uint8_t v_res_281_; lean_object* v_r_282_; 
v_res_281_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0(v_00_u03b2_278_, v_k_279_, v_t_280_);
lean_dec(v_t_280_);
lean_dec(v_k_279_);
v_r_282_ = lean_box(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(lean_object* v_a_283_, lean_object* v_as_284_, size_t v_i_285_, size_t v_stop_286_){
_start:
{
uint8_t v___x_287_; 
v___x_287_ = lean_usize_dec_eq(v_i_285_, v_stop_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; uint8_t v___x_289_; 
v___x_288_ = lean_array_uget_borrowed(v_as_284_, v_i_285_);
v___x_289_ = lean_nat_dec_eq(v_a_283_, v___x_288_);
if (v___x_289_ == 0)
{
size_t v___x_290_; size_t v___x_291_; 
v___x_290_ = ((size_t)1ULL);
v___x_291_ = lean_usize_add(v_i_285_, v___x_290_);
v_i_285_ = v___x_291_;
goto _start;
}
else
{
return v___x_289_;
}
}
else
{
uint8_t v___x_293_; 
v___x_293_ = 0;
return v___x_293_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0___boxed(lean_object* v_a_294_, lean_object* v_as_295_, lean_object* v_i_296_, lean_object* v_stop_297_){
_start:
{
size_t v_i_boxed_298_; size_t v_stop_boxed_299_; uint8_t v_res_300_; lean_object* v_r_301_; 
v_i_boxed_298_ = lean_unbox_usize(v_i_296_);
lean_dec(v_i_296_);
v_stop_boxed_299_ = lean_unbox_usize(v_stop_297_);
lean_dec(v_stop_297_);
v_res_300_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(v_a_294_, v_as_295_, v_i_boxed_298_, v_stop_boxed_299_);
lean_dec_ref(v_as_295_);
lean_dec(v_a_294_);
v_r_301_ = lean_box(v_res_300_);
return v_r_301_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(lean_object* v_as_302_, lean_object* v_a_303_){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_304_ = lean_unsigned_to_nat(0u);
v___x_305_ = lean_array_get_size(v_as_302_);
v___x_306_ = lean_nat_dec_lt(v___x_304_, v___x_305_);
if (v___x_306_ == 0)
{
return v___x_306_;
}
else
{
size_t v___x_307_; size_t v___x_308_; uint8_t v___x_309_; 
v___x_307_ = ((size_t)0ULL);
v___x_308_ = lean_usize_of_nat(v___x_305_);
v___x_309_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0_spec__0(v_a_303_, v_as_302_, v___x_307_, v___x_308_);
return v___x_309_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0___boxed(lean_object* v_as_310_, lean_object* v_a_311_){
_start:
{
uint8_t v_res_312_; lean_object* v_r_313_; 
v_res_312_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_as_310_, v_a_311_);
lean_dec(v_a_311_);
lean_dec_ref(v_as_310_);
v_r_313_ = lean_box(v_res_312_);
return v_r_313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(lean_object* v_backDeps_314_, size_t v_sz_315_, size_t v_i_316_, lean_object* v_bs_317_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = lean_usize_dec_lt(v_i_316_, v_sz_315_);
if (v___x_318_ == 0)
{
return v_bs_317_;
}
else
{
lean_object* v_v_319_; uint8_t v_binderInfo_320_; uint8_t v_hasFwdDeps_321_; lean_object* v_backDeps_322_; uint8_t v_isProp_323_; uint8_t v_isDecInst_324_; uint8_t v_isInstance_325_; uint8_t v_higherOrderOutParam_326_; uint8_t v_dependsOnHigherOrderOutParam_327_; lean_object* v___x_328_; lean_object* v_bs_x27_329_; lean_object* v___y_331_; 
v_v_319_ = lean_array_uget(v_bs_317_, v_i_316_);
v_binderInfo_320_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1);
v_hasFwdDeps_321_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1 + 1);
v_backDeps_322_ = lean_ctor_get(v_v_319_, 0);
v_isProp_323_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1 + 2);
v_isDecInst_324_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1 + 3);
v_isInstance_325_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1 + 4);
v_higherOrderOutParam_326_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1 + 5);
v_dependsOnHigherOrderOutParam_327_ = lean_ctor_get_uint8(v_v_319_, sizeof(void*)*1 + 6);
v___x_328_ = lean_unsigned_to_nat(0u);
v_bs_x27_329_ = lean_array_uset(v_bs_317_, v_i_316_, v___x_328_);
if (v_hasFwdDeps_321_ == 0)
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = lean_usize_to_nat(v_i_316_);
v___x_337_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_backDeps_314_, v___x_336_);
lean_dec(v___x_336_);
if (v___x_337_ == 0)
{
v___y_331_ = v_v_319_;
goto v___jp_330_;
}
else
{
lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_344_; 
lean_inc_ref(v_backDeps_322_);
v_isSharedCheck_344_ = !lean_is_exclusive(v_v_319_);
if (v_isSharedCheck_344_ == 0)
{
lean_object* v_unused_345_; 
v_unused_345_ = lean_ctor_get(v_v_319_, 0);
lean_dec(v_unused_345_);
v___x_339_ = v_v_319_;
v_isShared_340_ = v_isSharedCheck_344_;
goto v_resetjp_338_;
}
else
{
lean_dec(v_v_319_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_344_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v___x_342_; 
if (v_isShared_340_ == 0)
{
v___x_342_ = v___x_339_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_backDeps_322_);
lean_ctor_set_uint8(v_reuseFailAlloc_343_, sizeof(void*)*1, v_binderInfo_320_);
lean_ctor_set_uint8(v_reuseFailAlloc_343_, sizeof(void*)*1 + 2, v_isProp_323_);
lean_ctor_set_uint8(v_reuseFailAlloc_343_, sizeof(void*)*1 + 3, v_isDecInst_324_);
lean_ctor_set_uint8(v_reuseFailAlloc_343_, sizeof(void*)*1 + 4, v_isInstance_325_);
lean_ctor_set_uint8(v_reuseFailAlloc_343_, sizeof(void*)*1 + 5, v_higherOrderOutParam_326_);
lean_ctor_set_uint8(v_reuseFailAlloc_343_, sizeof(void*)*1 + 6, v_dependsOnHigherOrderOutParam_327_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
lean_ctor_set_uint8(v___x_342_, sizeof(void*)*1 + 1, v___x_337_);
v___y_331_ = v___x_342_;
goto v___jp_330_;
}
}
}
}
else
{
v___y_331_ = v_v_319_;
goto v___jp_330_;
}
v___jp_330_:
{
size_t v___x_332_; size_t v___x_333_; lean_object* v___x_334_; 
v___x_332_ = ((size_t)1ULL);
v___x_333_ = lean_usize_add(v_i_316_, v___x_332_);
v___x_334_ = lean_array_uset(v_bs_x27_329_, v_i_316_, v___y_331_);
v_i_316_ = v___x_333_;
v_bs_317_ = v___x_334_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg___boxed(lean_object* v_backDeps_346_, lean_object* v_sz_347_, lean_object* v_i_348_, lean_object* v_bs_349_){
_start:
{
size_t v_sz_boxed_350_; size_t v_i_boxed_351_; lean_object* v_res_352_; 
v_sz_boxed_350_ = lean_unbox_usize(v_sz_347_);
lean_dec(v_sz_347_);
v_i_boxed_351_ = lean_unbox_usize(v_i_348_);
lean_dec(v_i_348_);
v_res_352_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_346_, v_sz_boxed_350_, v_i_boxed_351_, v_bs_349_);
lean_dec_ref(v_backDeps_346_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(lean_object* v_pinfo_353_, lean_object* v_backDeps_354_){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_355_ = lean_array_get_size(v_backDeps_354_);
v___x_356_ = lean_unsigned_to_nat(0u);
v___x_357_ = lean_nat_dec_eq(v___x_355_, v___x_356_);
if (v___x_357_ == 0)
{
size_t v_sz_358_; size_t v___x_359_; lean_object* v___x_360_; 
v_sz_358_ = lean_array_size(v_pinfo_353_);
v___x_359_ = ((size_t)0ULL);
v___x_360_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_354_, v_sz_358_, v___x_359_, v_pinfo_353_);
return v___x_360_;
}
else
{
return v_pinfo_353_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps___boxed(lean_object* v_pinfo_361_, lean_object* v_backDeps_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_pinfo_361_, v_backDeps_362_);
lean_dec_ref(v_backDeps_362_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(lean_object* v_backDeps_364_, lean_object* v_as_365_, size_t v_sz_366_, size_t v_i_367_, lean_object* v_bs_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___redArg(v_backDeps_364_, v_sz_366_, v_i_367_, v_bs_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1___boxed(lean_object* v_backDeps_370_, lean_object* v_as_371_, lean_object* v_sz_372_, lean_object* v_i_373_, lean_object* v_bs_374_){
_start:
{
size_t v_sz_boxed_375_; size_t v_i_boxed_376_; lean_object* v_res_377_; 
v_sz_boxed_375_ = lean_unbox_usize(v_sz_372_);
lean_dec(v_sz_372_);
v_i_boxed_376_ = lean_unbox_usize(v_i_373_);
lean_dec(v_i_373_);
v_res_377_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__1(v_backDeps_370_, v_as_371_, v_sz_boxed_375_, v_i_boxed_376_, v_bs_374_);
lean_dec_ref(v_as_371_);
lean_dec_ref(v_backDeps_370_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(lean_object* v_k_378_, lean_object* v_b_379_, lean_object* v_c_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___x_386_; 
lean_inc(v___y_384_);
lean_inc_ref(v___y_383_);
lean_inc(v___y_382_);
lean_inc_ref(v___y_381_);
v___x_386_ = lean_apply_7(v_k_378_, v_b_379_, v_c_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, lean_box(0));
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed(lean_object* v_k_387_, lean_object* v_b_388_, lean_object* v_c_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0(v_k_387_, v_b_388_, v_c_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(lean_object* v_type_396_, lean_object* v_k_397_, uint8_t v_cleanupAnnotations_398_, uint8_t v_whnfType_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v___f_405_; lean_object* v___x_406_; 
v___f_405_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_405_, 0, v_k_397_);
v___x_406_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_396_, v___f_405_, v_cleanupAnnotations_398_, v_whnfType_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
if (lean_obj_tag(v___x_406_) == 0)
{
lean_object* v_a_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_414_; 
v_a_407_ = lean_ctor_get(v___x_406_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_414_ == 0)
{
v___x_409_ = v___x_406_;
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_a_407_);
lean_dec(v___x_406_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_412_; 
if (v_isShared_410_ == 0)
{
v___x_412_ = v___x_409_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_a_407_);
v___x_412_ = v_reuseFailAlloc_413_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
return v___x_412_;
}
}
}
else
{
lean_object* v_a_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_422_; 
v_a_415_ = lean_ctor_get(v___x_406_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_422_ == 0)
{
v___x_417_ = v___x_406_;
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_a_415_);
lean_dec(v___x_406_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_420_; 
if (v_isShared_418_ == 0)
{
v___x_420_ = v___x_417_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_a_415_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
return v___x_420_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___boxed(lean_object* v_type_423_, lean_object* v_k_424_, lean_object* v_cleanupAnnotations_425_, lean_object* v_whnfType_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_432_; uint8_t v_whnfType_boxed_433_; lean_object* v_res_434_; 
v_cleanupAnnotations_boxed_432_ = lean_unbox(v_cleanupAnnotations_425_);
v_whnfType_boxed_433_ = lean_unbox(v_whnfType_426_);
v_res_434_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v_type_423_, v_k_424_, v_cleanupAnnotations_boxed_432_, v_whnfType_boxed_433_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(lean_object* v_00_u03b1_435_, lean_object* v_type_436_, lean_object* v_k_437_, uint8_t v_cleanupAnnotations_438_, uint8_t v_whnfType_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v_type_436_, v_k_437_, v_cleanupAnnotations_438_, v_whnfType_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___boxed(lean_object* v_00_u03b1_446_, lean_object* v_type_447_, lean_object* v_k_448_, lean_object* v_cleanupAnnotations_449_, lean_object* v_whnfType_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_456_; uint8_t v_whnfType_boxed_457_; lean_object* v_res_458_; 
v_cleanupAnnotations_boxed_456_ = lean_unbox(v_cleanupAnnotations_449_);
v_whnfType_boxed_457_ = lean_unbox(v_whnfType_450_);
v_res_458_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0(v_00_u03b1_446_, v_type_447_, v_k_448_, v_cleanupAnnotations_boxed_456_, v_whnfType_boxed_457_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(lean_object* v_msg_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v___f_466_; lean_object* v___x_8495__overap_467_; lean_object* v___x_468_; 
v___f_466_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_8495__overap_467_ = lean_panic_fn_borrowed(v___f_466_, v_msg_460_);
lean_inc(v___y_464_);
lean_inc_ref(v___y_463_);
lean_inc(v___y_462_);
lean_inc_ref(v___y_461_);
v___x_468_ = lean_apply_5(v___x_8495__overap_467_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, lean_box(0));
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___boxed(lean_object* v_msg_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v_msg_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(lean_object* v_type_476_, lean_object* v_maxFVars_x3f_477_, lean_object* v_k_478_, uint8_t v_cleanupAnnotations_479_, uint8_t v_whnfType_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v___f_486_; lean_object* v___x_487_; 
v___f_486_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_486_, 0, v_k_478_);
v___x_487_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_476_, v_maxFVars_x3f_477_, v___f_486_, v_cleanupAnnotations_479_, v_whnfType_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
if (lean_obj_tag(v___x_487_) == 0)
{
lean_object* v_a_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_495_; 
v_a_488_ = lean_ctor_get(v___x_487_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_487_);
if (v_isSharedCheck_495_ == 0)
{
v___x_490_ = v___x_487_;
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_a_488_);
lean_dec(v___x_487_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_493_; 
if (v_isShared_491_ == 0)
{
v___x_493_ = v___x_490_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_a_488_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
else
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_503_; 
v_a_496_ = lean_ctor_get(v___x_487_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_487_);
if (v_isSharedCheck_503_ == 0)
{
v___x_498_ = v___x_487_;
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_487_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_501_; 
if (v_isShared_499_ == 0)
{
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_496_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg___boxed(lean_object* v_type_504_, lean_object* v_maxFVars_x3f_505_, lean_object* v_k_506_, lean_object* v_cleanupAnnotations_507_, lean_object* v_whnfType_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_514_; uint8_t v_whnfType_boxed_515_; lean_object* v_res_516_; 
v_cleanupAnnotations_boxed_514_ = lean_unbox(v_cleanupAnnotations_507_);
v_whnfType_boxed_515_ = lean_unbox(v_whnfType_508_);
v_res_516_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_type_504_, v_maxFVars_x3f_505_, v_k_506_, v_cleanupAnnotations_boxed_514_, v_whnfType_boxed_515_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(lean_object* v_00_u03b1_517_, lean_object* v_type_518_, lean_object* v_maxFVars_x3f_519_, lean_object* v_k_520_, uint8_t v_cleanupAnnotations_521_, uint8_t v_whnfType_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_type_518_, v_maxFVars_x3f_519_, v_k_520_, v_cleanupAnnotations_521_, v_whnfType_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___boxed(lean_object* v_00_u03b1_529_, lean_object* v_type_530_, lean_object* v_maxFVars_x3f_531_, lean_object* v_k_532_, lean_object* v_cleanupAnnotations_533_, lean_object* v_whnfType_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_540_; uint8_t v_whnfType_boxed_541_; lean_object* v_res_542_; 
v_cleanupAnnotations_boxed_540_ = lean_unbox(v_cleanupAnnotations_533_);
v_whnfType_boxed_541_ = lean_unbox(v_whnfType_534_);
v_res_542_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5(v_00_u03b1_529_, v_type_530_, v_maxFVars_x3f_531_, v_k_532_, v_cleanupAnnotations_boxed_540_, v_whnfType_boxed_541_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(lean_object* v_xs_543_, lean_object* v_v_544_, lean_object* v_i_545_){
_start:
{
lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_546_ = lean_array_get_size(v_xs_543_);
v___x_547_ = lean_nat_dec_lt(v_i_545_, v___x_546_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; 
lean_dec(v_i_545_);
v___x_548_ = lean_box(0);
return v___x_548_;
}
else
{
lean_object* v___x_549_; uint8_t v___x_550_; 
v___x_549_ = lean_array_fget_borrowed(v_xs_543_, v_i_545_);
v___x_550_ = lean_expr_eqv(v___x_549_, v_v_544_);
if (v___x_550_ == 0)
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_unsigned_to_nat(1u);
v___x_552_ = lean_nat_add(v_i_545_, v___x_551_);
lean_dec(v_i_545_);
v_i_545_ = v___x_552_;
goto _start;
}
else
{
lean_object* v___x_554_; 
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v_i_545_);
return v___x_554_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4___boxed(lean_object* v_xs_555_, lean_object* v_v_556_, lean_object* v_i_557_){
_start:
{
lean_object* v_res_558_; 
v_res_558_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(v_xs_555_, v_v_556_, v_i_557_);
lean_dec_ref(v_v_556_);
lean_dec_ref(v_xs_555_);
return v_res_558_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(lean_object* v_xs_559_, lean_object* v_v_560_){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = lean_unsigned_to_nat(0u);
v___x_562_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1_spec__4(v_xs_559_, v_v_560_, v___x_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1___boxed(lean_object* v_xs_563_, lean_object* v_v_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(v_xs_563_, v_v_564_);
lean_dec_ref(v_v_564_);
lean_dec_ref(v_xs_563_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(lean_object* v_xs_566_, lean_object* v_v_567_){
_start:
{
lean_object* v___x_568_; 
v___x_568_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1_spec__1(v_xs_566_, v_v_567_);
if (lean_obj_tag(v___x_568_) == 0)
{
lean_object* v___x_569_; 
v___x_569_ = lean_box(0);
return v___x_569_;
}
else
{
lean_object* v_val_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_577_; 
v_val_570_ = lean_ctor_get(v___x_568_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_568_);
if (v_isSharedCheck_577_ == 0)
{
v___x_572_ = v___x_568_;
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_val_570_);
lean_dec(v___x_568_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_575_; 
if (v_isShared_573_ == 0)
{
v___x_575_ = v___x_572_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_val_570_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1___boxed(lean_object* v_xs_578_, lean_object* v_v_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(v_xs_578_, v_v_579_);
lean_dec_ref(v_v_579_);
lean_dec_ref(v_xs_578_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(lean_object* v_upperBound_581_, lean_object* v_val_582_, lean_object* v___x_583_, lean_object* v_fvars_584_, lean_object* v_next_585_, lean_object* v_upperBound_586_, lean_object* v_a_587_, lean_object* v_b_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
lean_object* v_a_595_; uint8_t v___x_599_; 
v___x_599_ = lean_nat_dec_lt(v_a_587_, v_upperBound_581_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; 
lean_dec(v_a_587_);
v___x_600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_600_, 0, v_b_588_);
return v___x_600_;
}
else
{
lean_object* v_fst_601_; lean_object* v_snd_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_666_; 
v_fst_601_ = lean_ctor_get(v_b_588_, 0);
v_snd_602_ = lean_ctor_get(v_b_588_, 1);
v_isSharedCheck_666_ = !lean_is_exclusive(v_b_588_);
if (v_isSharedCheck_666_ == 0)
{
v___x_604_ = v_b_588_;
v_isShared_605_ = v_isSharedCheck_666_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_snd_602_);
lean_inc(v_fst_601_);
lean_dec(v_b_588_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_666_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
uint8_t v___x_606_; 
v___x_606_ = l_Array_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps_spec__0(v_val_582_, v_a_587_);
if (v___x_606_ == 0)
{
lean_object* v___x_608_; 
if (v_isShared_605_ == 0)
{
v___x_608_ = v___x_604_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_fst_601_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_snd_602_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
v_a_595_ = v___x_608_;
goto v___jp_594_;
}
}
else
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = lean_array_fget_borrowed(v___x_583_, v_a_587_);
v___x_611_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__1(v_fvars_584_, v___x_610_);
if (lean_obj_tag(v___x_611_) == 1)
{
lean_object* v_val_612_; uint8_t v___x_613_; lean_object* v___x_614_; 
v_val_612_ = lean_ctor_get(v___x_611_, 0);
lean_inc(v_val_612_);
lean_dec_ref_known(v___x_611_, 1);
v___x_613_ = lean_nat_dec_lt(v_next_585_, v_upperBound_586_);
lean_inc(v___x_610_);
v___x_614_ = lean_infer_type(v___x_610_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
if (lean_obj_tag(v___x_614_) == 0)
{
lean_object* v_a_615_; lean_object* v___x_616_; 
v_a_615_ = lean_ctor_get(v___x_614_, 0);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_614_, 1);
v___x_616_ = lean_whnf(v_a_615_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
if (lean_obj_tag(v___x_616_) == 0)
{
lean_object* v_a_617_; lean_object* v___y_619_; uint8_t v___x_625_; 
v_a_617_ = lean_ctor_get(v___x_616_, 0);
lean_inc(v_a_617_);
lean_dec_ref_known(v___x_616_, 1);
v___x_625_ = l_Lean_Expr_isForall(v_a_617_);
lean_dec(v_a_617_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; 
lean_dec(v_val_612_);
lean_del_object(v___x_604_);
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v_fst_601_);
lean_ctor_set(v___x_626_, 1, v_snd_602_);
v_a_595_ = v___x_626_;
goto v___jp_594_;
}
else
{
lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_627_ = lean_array_get_size(v_fst_601_);
v___x_628_ = lean_nat_dec_lt(v_val_612_, v___x_627_);
if (v___x_628_ == 0)
{
lean_dec(v_val_612_);
v___y_619_ = v_fst_601_;
goto v___jp_618_;
}
else
{
lean_object* v_v_629_; uint8_t v_binderInfo_630_; uint8_t v_hasFwdDeps_631_; lean_object* v_backDeps_632_; uint8_t v_isProp_633_; uint8_t v_isDecInst_634_; uint8_t v_isInstance_635_; uint8_t v_dependsOnHigherOrderOutParam_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_646_; 
v_v_629_ = lean_array_fget(v_fst_601_, v_val_612_);
v_binderInfo_630_ = lean_ctor_get_uint8(v_v_629_, sizeof(void*)*1);
v_hasFwdDeps_631_ = lean_ctor_get_uint8(v_v_629_, sizeof(void*)*1 + 1);
v_backDeps_632_ = lean_ctor_get(v_v_629_, 0);
v_isProp_633_ = lean_ctor_get_uint8(v_v_629_, sizeof(void*)*1 + 2);
v_isDecInst_634_ = lean_ctor_get_uint8(v_v_629_, sizeof(void*)*1 + 3);
v_isInstance_635_ = lean_ctor_get_uint8(v_v_629_, sizeof(void*)*1 + 4);
v_dependsOnHigherOrderOutParam_636_ = lean_ctor_get_uint8(v_v_629_, sizeof(void*)*1 + 6);
v_isSharedCheck_646_ = !lean_is_exclusive(v_v_629_);
if (v_isSharedCheck_646_ == 0)
{
v___x_638_ = v_v_629_;
v_isShared_639_ = v_isSharedCheck_646_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_backDeps_632_);
lean_dec(v_v_629_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_646_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; lean_object* v_xs_x27_641_; lean_object* v___x_643_; 
v___x_640_ = lean_box(0);
v_xs_x27_641_ = lean_array_fset(v_fst_601_, v_val_612_, v___x_640_);
if (v_isShared_639_ == 0)
{
v___x_643_ = v___x_638_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v_backDeps_632_);
lean_ctor_set_uint8(v_reuseFailAlloc_645_, sizeof(void*)*1, v_binderInfo_630_);
lean_ctor_set_uint8(v_reuseFailAlloc_645_, sizeof(void*)*1 + 1, v_hasFwdDeps_631_);
lean_ctor_set_uint8(v_reuseFailAlloc_645_, sizeof(void*)*1 + 2, v_isProp_633_);
lean_ctor_set_uint8(v_reuseFailAlloc_645_, sizeof(void*)*1 + 3, v_isDecInst_634_);
lean_ctor_set_uint8(v_reuseFailAlloc_645_, sizeof(void*)*1 + 4, v_isInstance_635_);
lean_ctor_set_uint8(v_reuseFailAlloc_645_, sizeof(void*)*1 + 6, v_dependsOnHigherOrderOutParam_636_);
v___x_643_ = v_reuseFailAlloc_645_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_644_; 
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*1 + 5, v___x_613_);
v___x_644_ = lean_array_fset(v_xs_x27_641_, v_val_612_, v___x_643_);
lean_dec(v_val_612_);
v___y_619_ = v___x_644_;
goto v___jp_618_;
}
}
}
}
v___jp_618_:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_623_; 
v___x_620_ = l_Lean_Expr_fvarId_x21(v___x_610_);
v___x_621_ = l_Lean_FVarIdSet_insert(v_snd_602_, v___x_620_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 1, v___x_621_);
lean_ctor_set(v___x_604_, 0, v___y_619_);
v___x_623_ = v___x_604_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v___y_619_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v___x_621_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
v_a_595_ = v___x_623_;
goto v___jp_594_;
}
}
}
else
{
lean_object* v_a_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_654_; 
lean_dec(v_val_612_);
lean_del_object(v___x_604_);
lean_dec(v_snd_602_);
lean_dec(v_fst_601_);
lean_dec(v_a_587_);
v_a_647_ = lean_ctor_get(v___x_616_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_654_ == 0)
{
v___x_649_ = v___x_616_;
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_a_647_);
lean_dec(v___x_616_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_652_; 
if (v_isShared_650_ == 0)
{
v___x_652_ = v___x_649_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_a_647_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
}
else
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec(v_val_612_);
lean_del_object(v___x_604_);
lean_dec(v_snd_602_);
lean_dec(v_fst_601_);
lean_dec(v_a_587_);
v_a_655_ = lean_ctor_get(v___x_614_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_614_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v___x_614_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_614_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_a_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
else
{
lean_object* v___x_664_; 
lean_dec(v___x_611_);
if (v_isShared_605_ == 0)
{
v___x_664_ = v___x_604_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_fst_601_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_snd_602_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
v_a_595_ = v___x_664_;
goto v___jp_594_;
}
}
}
}
}
v___jp_594_:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = lean_unsigned_to_nat(1u);
v___x_597_ = lean_nat_add(v_a_587_, v___x_596_);
lean_dec(v_a_587_);
v_a_587_ = v___x_597_;
v_b_588_ = v_a_595_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg___boxed(lean_object* v_upperBound_667_, lean_object* v_val_668_, lean_object* v___x_669_, lean_object* v_fvars_670_, lean_object* v_next_671_, lean_object* v_upperBound_672_, lean_object* v_a_673_, lean_object* v_b_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_667_, v_val_668_, v___x_669_, v_fvars_670_, v_next_671_, v_upperBound_672_, v_a_673_, v_b_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_);
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v_upperBound_672_);
lean_dec(v_next_671_);
lean_dec_ref(v_fvars_670_);
lean_dec_ref(v___x_669_);
lean_dec_ref(v_val_668_);
lean_dec(v_upperBound_667_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(lean_object* v_x_684_, lean_object* v_type_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
lean_object* v___x_691_; uint8_t v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_691_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___closed__1));
v___x_692_ = l_Lean_Expr_isAppOf(v_type_685_, v___x_691_);
v___x_693_ = lean_box(v___x_692_);
v___x_694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0___boxed(lean_object* v_x_695_, lean_object* v_type_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__0(v_x_695_, v_type_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec_ref(v_type_696_);
lean_dec_ref(v_x_695_);
return v_res_702_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(lean_object* v_snd_703_, lean_object* v_e_704_){
_start:
{
uint8_t v___x_705_; 
v___x_705_ = l_Lean_Expr_isFVar(v_e_704_);
if (v___x_705_ == 0)
{
return v___x_705_;
}
else
{
lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_706_ = l_Lean_Expr_fvarId_x21(v_e_704_);
v___x_707_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps_spec__0___redArg(v___x_706_, v_snd_703_);
lean_dec(v___x_706_);
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed(lean_object* v_snd_708_, lean_object* v_e_709_){
_start:
{
uint8_t v_res_710_; lean_object* v_r_711_; 
v_res_710_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1(v_snd_708_, v_e_709_);
lean_dec_ref(v_e_709_);
lean_dec(v_snd_708_);
v_r_711_ = lean_box(v_res_710_);
return v_r_711_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_713_; lean_object* v_dummy_714_; 
v___x_713_ = lean_box(0);
v_dummy_714_ = l_Lean_Expr_sort___override(v___x_713_);
return v_dummy_714_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_718_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_719_ = lean_unsigned_to_nat(47u);
v___x_720_ = lean_unsigned_to_nat(107u);
v___x_721_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__3));
v___x_722_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__2));
v___x_723_ = l_mkPanicMessageWithDecl(v___x_722_, v___x_721_, v___x_720_, v___x_719_, v___x_718_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(lean_object* v_upperBound_724_, lean_object* v_fvars_725_, lean_object* v_a_726_, lean_object* v_b_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_){
_start:
{
lean_object* v_a_734_; uint8_t v___x_738_; 
v___x_738_ = lean_nat_dec_lt(v_a_726_, v_upperBound_724_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
lean_dec(v_a_726_);
v___x_739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_739_, 0, v_b_727_);
return v___x_739_;
}
else
{
lean_object* v_fst_740_; lean_object* v_snd_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_861_; 
v_fst_740_ = lean_ctor_get(v_b_727_, 0);
v_snd_741_ = lean_ctor_get(v_b_727_, 1);
v_isSharedCheck_861_ = !lean_is_exclusive(v_b_727_);
if (v_isSharedCheck_861_ == 0)
{
v___x_743_ = v_b_727_;
v_isShared_744_ = v_isSharedCheck_861_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_snd_741_);
lean_inc(v_fst_740_);
lean_dec(v_b_727_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_861_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___f_745_; lean_object* v___f_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___f_745_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0));
lean_inc(v_snd_741_);
v___f_746_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_746_, 0, v_snd_741_);
v___x_747_ = lean_array_fget_borrowed(v_fvars_725_, v_a_726_);
v___x_748_ = l_Lean_Meta_getFVarLocalDecl___redArg(v___x_747_, v___y_728_, v___y_730_, v___y_731_);
if (lean_obj_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___y_753_; uint8_t v___y_754_; uint8_t v___y_755_; uint8_t v___y_835_; 
v_a_749_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_a_749_);
lean_dec_ref_known(v___x_748_, 1);
v___x_750_ = l_Lean_LocalDecl_type(v_a_749_);
lean_inc_ref(v___x_750_);
v___x_751_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_725_, v___x_750_);
if (lean_obj_tag(v_snd_741_) == 0)
{
lean_object* v___x_850_; 
v___x_850_ = lean_find_expr(v___f_746_, v___x_750_);
lean_dec_ref(v___f_746_);
if (lean_obj_tag(v___x_850_) == 0)
{
uint8_t v___x_851_; 
v___x_851_ = 0;
v___y_835_ = v___x_851_;
goto v___jp_834_;
}
else
{
lean_dec_ref_known(v___x_850_, 1);
v___y_835_ = v___x_738_;
goto v___jp_834_;
}
}
else
{
uint8_t v___x_852_; 
lean_dec_ref(v___f_746_);
v___x_852_ = 0;
v___y_835_ = v___x_852_;
goto v___jp_834_;
}
v___jp_752_:
{
lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_756_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_740_, v___x_751_);
lean_inc_ref(v___x_750_);
v___x_757_ = l_Lean_Meta_isProp(v___x_750_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_obj_tag(v___x_757_) == 0)
{
lean_object* v_a_758_; uint8_t v___x_759_; lean_object* v___x_760_; 
v_a_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_a_758_);
lean_dec_ref_known(v___x_757_, 1);
v___x_759_ = 0;
lean_inc_ref(v___x_750_);
v___x_760_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v___x_750_, v___f_745_, v___x_759_, v___x_759_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_obj_tag(v___x_760_) == 0)
{
lean_object* v_a_761_; uint8_t v___x_762_; lean_object* v___x_763_; uint8_t v___x_764_; uint8_t v___x_765_; lean_object* v___x_766_; 
v_a_761_ = lean_ctor_get(v___x_760_, 0);
lean_inc(v_a_761_);
lean_dec_ref_known(v___x_760_, 1);
v___x_762_ = l_Lean_LocalDecl_binderInfo(v_a_749_);
lean_dec(v_a_749_);
v___x_763_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v___x_763_, 0, v___x_751_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1, v___x_762_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1 + 1, v___x_759_);
v___x_764_ = lean_unbox(v_a_758_);
lean_dec(v_a_758_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1 + 2, v___x_764_);
v___x_765_ = lean_unbox(v_a_761_);
lean_dec(v_a_761_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1 + 3, v___x_765_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1 + 4, v___y_755_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1 + 5, v___x_759_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*1 + 6, v___y_754_);
v___x_766_ = lean_array_push(v___x_756_, v___x_763_);
if (v___y_755_ == 0)
{
lean_object* v___x_768_; 
lean_dec(v___y_753_);
lean_dec_ref(v___x_750_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_766_);
v___x_768_ = v___x_743_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_snd_741_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
v_a_734_ = v___x_768_;
goto v___jp_733_;
}
}
else
{
if (lean_obj_tag(v___y_753_) == 1)
{
lean_object* v_val_770_; lean_object* v___x_771_; lean_object* v_env_772_; lean_object* v___x_773_; 
v_val_770_ = lean_ctor_get(v___y_753_, 0);
lean_inc(v_val_770_);
lean_dec_ref_known(v___y_753_, 1);
v___x_771_ = lean_st_ref_get(v___y_731_);
v_env_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc_ref(v_env_772_);
lean_dec(v___x_771_);
v___x_773_ = l_Lean_getOutParamPositions_x3f(v_env_772_, v_val_770_);
lean_dec(v_val_770_);
if (lean_obj_tag(v___x_773_) == 1)
{
lean_object* v_val_774_; lean_object* v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; 
v_val_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_val_774_);
lean_dec_ref_known(v___x_773_, 1);
v___x_775_ = lean_array_get_size(v_val_774_);
v___x_776_ = lean_unsigned_to_nat(0u);
v___x_777_ = lean_nat_dec_eq(v___x_775_, v___x_776_);
if (v___x_777_ == 0)
{
lean_object* v_dummy_778_; lean_object* v_nargs_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_786_; 
v_dummy_778_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1);
v_nargs_779_ = l_Lean_Expr_getAppNumArgs(v___x_750_);
lean_inc(v_nargs_779_);
v___x_780_ = lean_mk_array(v_nargs_779_, v_dummy_778_);
v___x_781_ = lean_unsigned_to_nat(1u);
v___x_782_ = lean_nat_sub(v_nargs_779_, v___x_781_);
lean_dec(v_nargs_779_);
v___x_783_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_750_, v___x_780_, v___x_782_);
v___x_784_ = lean_array_get_size(v___x_783_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_766_);
v___x_786_ = v___x_743_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v_snd_741_);
v___x_786_ = v_reuseFailAlloc_798_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
lean_object* v___x_787_; 
v___x_787_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v___x_784_, v_val_774_, v___x_783_, v_fvars_725_, v_a_726_, v_upperBound_724_, v___x_776_, v___x_786_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
lean_dec_ref(v___x_783_);
lean_dec(v_val_774_);
if (lean_obj_tag(v___x_787_) == 0)
{
lean_object* v_a_788_; lean_object* v_fst_789_; lean_object* v_snd_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_797_; 
v_a_788_ = lean_ctor_get(v___x_787_, 0);
lean_inc(v_a_788_);
lean_dec_ref_known(v___x_787_, 1);
v_fst_789_ = lean_ctor_get(v_a_788_, 0);
v_snd_790_ = lean_ctor_get(v_a_788_, 1);
v_isSharedCheck_797_ = !lean_is_exclusive(v_a_788_);
if (v_isSharedCheck_797_ == 0)
{
v___x_792_ = v_a_788_;
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_snd_790_);
lean_inc(v_fst_789_);
lean_dec(v_a_788_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_795_; 
if (v_isShared_793_ == 0)
{
v___x_795_ = v___x_792_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_fst_789_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_snd_790_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
v_a_734_ = v___x_795_;
goto v___jp_733_;
}
}
}
else
{
lean_dec(v_a_726_);
return v___x_787_;
}
}
}
else
{
lean_object* v___x_800_; 
lean_dec(v_val_774_);
lean_dec_ref(v___x_750_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_766_);
v___x_800_ = v___x_743_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_snd_741_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
v_a_734_ = v___x_800_;
goto v___jp_733_;
}
}
}
else
{
lean_object* v___x_803_; 
lean_dec(v___x_773_);
lean_dec_ref(v___x_750_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_766_);
v___x_803_ = v___x_743_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_snd_741_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
v_a_734_ = v___x_803_;
goto v___jp_733_;
}
}
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; 
lean_dec(v___y_753_);
lean_dec_ref(v___x_750_);
v___x_805_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5);
v___x_806_ = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v___x_805_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_obj_tag(v___x_806_) == 0)
{
lean_object* v___x_808_; 
lean_dec_ref_known(v___x_806_, 1);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_766_);
v___x_808_ = v___x_743_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_snd_741_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
v_a_734_ = v___x_808_;
goto v___jp_733_;
}
}
else
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_817_; 
lean_dec_ref(v___x_766_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_a_726_);
v_a_810_ = lean_ctor_get(v___x_806_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_817_ == 0)
{
v___x_812_ = v___x_806_;
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_806_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_815_; 
if (v_isShared_813_ == 0)
{
v___x_815_ = v___x_812_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_a_810_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
}
}
}
}
else
{
lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_825_; 
lean_dec(v_a_758_);
lean_dec_ref(v___x_756_);
lean_dec(v___y_753_);
lean_dec_ref(v___x_751_);
lean_dec_ref(v___x_750_);
lean_dec(v_a_749_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_a_726_);
v_a_818_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_825_ == 0)
{
v___x_820_ = v___x_760_;
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_dec(v___x_760_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___x_823_; 
if (v_isShared_821_ == 0)
{
v___x_823_ = v___x_820_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_a_818_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
}
else
{
lean_object* v_a_826_; lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_833_; 
lean_dec_ref(v___x_756_);
lean_dec(v___y_753_);
lean_dec_ref(v___x_751_);
lean_dec_ref(v___x_750_);
lean_dec(v_a_749_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_a_726_);
v_a_826_ = lean_ctor_get(v___x_757_, 0);
v_isSharedCheck_833_ = !lean_is_exclusive(v___x_757_);
if (v_isSharedCheck_833_ == 0)
{
v___x_828_ = v___x_757_;
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
else
{
lean_inc(v_a_826_);
lean_dec(v___x_757_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v___x_831_; 
if (v_isShared_829_ == 0)
{
v___x_831_ = v___x_828_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_a_826_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
}
}
v___jp_834_:
{
lean_object* v___x_836_; 
lean_inc_ref(v___x_750_);
v___x_836_ = l_Lean_Meta_isClass_x3f(v___x_750_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_obj_tag(v___x_836_) == 0)
{
lean_object* v_a_837_; 
v_a_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_837_);
lean_dec_ref_known(v___x_836_, 1);
if (lean_obj_tag(v_a_837_) == 0)
{
uint8_t v___x_838_; 
v___x_838_ = 0;
v___y_753_ = v_a_837_;
v___y_754_ = v___y_835_;
v___y_755_ = v___x_838_;
goto v___jp_752_;
}
else
{
uint8_t v___x_839_; uint8_t v___x_840_; 
v___x_839_ = l_Lean_LocalDecl_binderInfo(v_a_749_);
v___x_840_ = l_Lean_BinderInfo_isExplicit(v___x_839_);
if (v___x_840_ == 0)
{
v___y_753_ = v_a_837_;
v___y_754_ = v___y_835_;
v___y_755_ = v___x_738_;
goto v___jp_752_;
}
else
{
uint8_t v___x_841_; 
v___x_841_ = 0;
v___y_753_ = v_a_837_;
v___y_754_ = v___y_835_;
v___y_755_ = v___x_841_;
goto v___jp_752_;
}
}
}
else
{
lean_object* v_a_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_849_; 
lean_dec_ref(v___x_751_);
lean_dec_ref(v___x_750_);
lean_dec(v_a_749_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_fst_740_);
lean_dec(v_a_726_);
v_a_842_ = lean_ctor_get(v___x_836_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_849_ == 0)
{
v___x_844_ = v___x_836_;
v_isShared_845_ = v_isSharedCheck_849_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_a_842_);
lean_dec(v___x_836_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_849_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_847_; 
if (v_isShared_845_ == 0)
{
v___x_847_ = v___x_844_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_a_842_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
}
}
else
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_860_; 
lean_dec_ref(v___f_746_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_fst_740_);
lean_dec(v_a_726_);
v_a_853_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_860_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_860_ == 0)
{
v___x_855_ = v___x_748_;
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_748_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v___x_858_; 
if (v_isShared_856_ == 0)
{
v___x_858_ = v___x_855_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v_a_853_);
v___x_858_ = v_reuseFailAlloc_859_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
return v___x_858_;
}
}
}
}
}
v___jp_733_:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_unsigned_to_nat(1u);
v___x_736_ = lean_nat_add(v_a_726_, v___x_735_);
lean_dec(v_a_726_);
v_a_726_ = v___x_736_;
v_b_727_ = v_a_734_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___boxed(lean_object* v_upperBound_862_, lean_object* v_fvars_863_, lean_object* v_a_864_, lean_object* v_b_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_862_, v_fvars_863_, v_a_864_, v_b_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec_ref(v_fvars_863_);
lean_dec(v_upperBound_862_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(lean_object* v___x_874_, lean_object* v_fvars_875_, lean_object* v_type_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_882_ = lean_array_get_size(v_fvars_875_);
v___x_883_ = lean_unsigned_to_nat(0u);
v___x_884_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0));
v___x_885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_885_, 0, v___x_884_);
lean_ctor_set(v___x_885_, 1, v___x_874_);
v___x_886_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v___x_882_, v_fvars_875_, v___x_883_, v___x_885_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
if (lean_obj_tag(v___x_886_) == 0)
{
lean_object* v_a_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_905_; 
v_a_887_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_905_ == 0)
{
v___x_889_ = v___x_886_;
v_isShared_890_ = v_isSharedCheck_905_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_a_887_);
lean_dec(v___x_886_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_905_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v_fst_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_903_; 
v_fst_891_ = lean_ctor_get(v_a_887_, 0);
v_isSharedCheck_903_ = !lean_is_exclusive(v_a_887_);
if (v_isSharedCheck_903_ == 0)
{
lean_object* v_unused_904_; 
v_unused_904_ = lean_ctor_get(v_a_887_, 1);
lean_dec(v_unused_904_);
v___x_893_ = v_a_887_;
v_isShared_894_ = v_isSharedCheck_903_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_fst_891_);
lean_dec(v_a_887_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_903_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_898_; 
v___x_895_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_875_, v_type_876_);
v___x_896_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_891_, v___x_895_);
if (v_isShared_894_ == 0)
{
lean_ctor_set(v___x_893_, 1, v___x_895_);
lean_ctor_set(v___x_893_, 0, v___x_896_);
v___x_898_ = v___x_893_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_896_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v___x_895_);
v___x_898_ = v_reuseFailAlloc_902_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_900_; 
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v___x_898_);
v___x_900_ = v___x_889_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v___x_898_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
}
else
{
lean_object* v_a_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_913_; 
lean_dec_ref(v_type_876_);
v_a_906_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_913_ == 0)
{
v___x_908_ = v___x_886_;
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_a_906_);
lean_dec(v___x_886_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_911_; 
if (v_isShared_909_ == 0)
{
v___x_911_ = v___x_908_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_a_906_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed(lean_object* v___x_914_, lean_object* v_fvars_915_, lean_object* v_type_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(v___x_914_, v_fvars_915_, v_type_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
lean_dec_ref(v_fvars_915_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(lean_object* v_fn_923_, lean_object* v_maxArgs_x3f_924_, lean_object* v___f_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
lean_object* v___y_932_; lean_object* v___x_949_; 
v___x_949_ = lean_infer_type(v_fn_923_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
if (lean_obj_tag(v___x_949_) == 0)
{
lean_object* v_a_950_; lean_object* v___x_951_; uint8_t v_transparency_952_; uint8_t v___x_953_; uint8_t v___x_954_; uint8_t v___x_955_; 
v_a_950_ = lean_ctor_get(v___x_949_, 0);
lean_inc(v_a_950_);
lean_dec_ref_known(v___x_949_, 1);
v___x_951_ = l_Lean_Meta_Context_config(v___y_926_);
v_transparency_952_ = lean_ctor_get_uint8(v___x_951_, 9);
lean_dec_ref(v___x_951_);
v___x_953_ = 1;
v___x_954_ = 0;
v___x_955_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_952_, v___x_953_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; 
v___x_956_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_950_, v_maxArgs_x3f_924_, v___f_925_, v___x_954_, v___x_954_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
lean_dec_ref(v___y_926_);
v___y_932_ = v___x_956_;
goto v___jp_931_;
}
else
{
lean_object* v_keyedConfig_957_; uint8_t v_trackZetaDelta_958_; lean_object* v_zetaDeltaSet_959_; lean_object* v_lctx_960_; lean_object* v_localInstances_961_; lean_object* v_defEqCtx_x3f_962_; lean_object* v_synthPendingDepth_963_; lean_object* v_customCanUnfoldPredicate_x3f_964_; uint8_t v_univApprox_965_; uint8_t v_inTypeClassResolution_966_; uint8_t v_cacheInferType_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_976_; 
v_keyedConfig_957_ = lean_ctor_get(v___y_926_, 0);
v_trackZetaDelta_958_ = lean_ctor_get_uint8(v___y_926_, sizeof(void*)*7);
v_zetaDeltaSet_959_ = lean_ctor_get(v___y_926_, 1);
v_lctx_960_ = lean_ctor_get(v___y_926_, 2);
v_localInstances_961_ = lean_ctor_get(v___y_926_, 3);
v_defEqCtx_x3f_962_ = lean_ctor_get(v___y_926_, 4);
v_synthPendingDepth_963_ = lean_ctor_get(v___y_926_, 5);
v_customCanUnfoldPredicate_x3f_964_ = lean_ctor_get(v___y_926_, 6);
v_univApprox_965_ = lean_ctor_get_uint8(v___y_926_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_966_ = lean_ctor_get_uint8(v___y_926_, sizeof(void*)*7 + 2);
v_cacheInferType_967_ = lean_ctor_get_uint8(v___y_926_, sizeof(void*)*7 + 3);
v_isSharedCheck_976_ = !lean_is_exclusive(v___y_926_);
if (v_isSharedCheck_976_ == 0)
{
v___x_969_ = v___y_926_;
v_isShared_970_ = v_isSharedCheck_976_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_964_);
lean_inc(v_synthPendingDepth_963_);
lean_inc(v_defEqCtx_x3f_962_);
lean_inc(v_localInstances_961_);
lean_inc(v_lctx_960_);
lean_inc(v_zetaDeltaSet_959_);
lean_inc(v_keyedConfig_957_);
lean_dec(v___y_926_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_976_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_971_; lean_object* v___x_973_; 
v___x_971_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_953_, v_keyedConfig_957_);
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 0, v___x_971_);
v___x_973_ = v___x_969_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v___x_971_);
lean_ctor_set(v_reuseFailAlloc_975_, 1, v_zetaDeltaSet_959_);
lean_ctor_set(v_reuseFailAlloc_975_, 2, v_lctx_960_);
lean_ctor_set(v_reuseFailAlloc_975_, 3, v_localInstances_961_);
lean_ctor_set(v_reuseFailAlloc_975_, 4, v_defEqCtx_x3f_962_);
lean_ctor_set(v_reuseFailAlloc_975_, 5, v_synthPendingDepth_963_);
lean_ctor_set(v_reuseFailAlloc_975_, 6, v_customCanUnfoldPredicate_x3f_964_);
lean_ctor_set_uint8(v_reuseFailAlloc_975_, sizeof(void*)*7, v_trackZetaDelta_958_);
lean_ctor_set_uint8(v_reuseFailAlloc_975_, sizeof(void*)*7 + 1, v_univApprox_965_);
lean_ctor_set_uint8(v_reuseFailAlloc_975_, sizeof(void*)*7 + 2, v_inTypeClassResolution_966_);
lean_ctor_set_uint8(v_reuseFailAlloc_975_, sizeof(void*)*7 + 3, v_cacheInferType_967_);
v___x_973_ = v_reuseFailAlloc_975_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
lean_object* v___x_974_; 
v___x_974_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_950_, v_maxArgs_x3f_924_, v___f_925_, v___x_954_, v___x_954_, v___x_973_, v___y_927_, v___y_928_, v___y_929_);
lean_dec_ref(v___x_973_);
v___y_932_ = v___x_974_;
goto v___jp_931_;
}
}
}
}
else
{
lean_object* v_a_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_984_; 
lean_dec_ref(v___y_926_);
lean_dec_ref(v___f_925_);
lean_dec(v_maxArgs_x3f_924_);
v_a_977_ = lean_ctor_get(v___x_949_, 0);
v_isSharedCheck_984_ = !lean_is_exclusive(v___x_949_);
if (v_isSharedCheck_984_ == 0)
{
v___x_979_ = v___x_949_;
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_a_977_);
lean_dec(v___x_949_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_982_; 
if (v_isShared_980_ == 0)
{
v___x_982_ = v___x_979_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v_a_977_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
return v___x_982_;
}
}
}
v___jp_931_:
{
if (lean_obj_tag(v___y_932_) == 0)
{
lean_object* v_a_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_940_; 
v_a_933_ = lean_ctor_get(v___y_932_, 0);
v_isSharedCheck_940_ = !lean_is_exclusive(v___y_932_);
if (v_isSharedCheck_940_ == 0)
{
v___x_935_ = v___y_932_;
v_isShared_936_ = v_isSharedCheck_940_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_a_933_);
lean_dec(v___y_932_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_940_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_938_; 
if (v_isShared_936_ == 0)
{
v___x_938_ = v___x_935_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_a_933_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
}
else
{
lean_object* v_a_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_948_; 
v_a_941_ = lean_ctor_get(v___y_932_, 0);
v_isSharedCheck_948_ = !lean_is_exclusive(v___y_932_);
if (v_isSharedCheck_948_ == 0)
{
v___x_943_ = v___y_932_;
v_isShared_944_ = v_isSharedCheck_948_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_a_941_);
lean_dec(v___y_932_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_948_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_946_; 
if (v_isShared_944_ == 0)
{
v___x_946_ = v___x_943_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_a_941_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed(lean_object* v_fn_985_, lean_object* v_maxArgs_x3f_986_, lean_object* v___f_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_985_, v_maxArgs_x3f_986_, v___f_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_989_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(lean_object* v_x_994_, lean_object* v_x_995_, lean_object* v_x_996_, lean_object* v_x_997_){
_start:
{
lean_object* v_ks_998_; lean_object* v_vs_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1023_; 
v_ks_998_ = lean_ctor_get(v_x_994_, 0);
v_vs_999_ = lean_ctor_get(v_x_994_, 1);
v_isSharedCheck_1023_ = !lean_is_exclusive(v_x_994_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1001_ = v_x_994_;
v_isShared_1002_ = v_isSharedCheck_1023_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_vs_999_);
lean_inc(v_ks_998_);
lean_dec(v_x_994_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1023_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1003_ = lean_array_get_size(v_ks_998_);
v___x_1004_ = lean_nat_dec_lt(v_x_995_, v___x_1003_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1008_; 
lean_dec(v_x_995_);
v___x_1005_ = lean_array_push(v_ks_998_, v_x_996_);
v___x_1006_ = lean_array_push(v_vs_999_, v_x_997_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 1, v___x_1006_);
lean_ctor_set(v___x_1001_, 0, v___x_1005_);
v___x_1008_ = v___x_1001_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_1005_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
else
{
lean_object* v_k_x27_1010_; uint8_t v___x_1011_; 
v_k_x27_1010_ = lean_array_fget_borrowed(v_ks_998_, v_x_995_);
v___x_1011_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_996_, v_k_x27_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1013_; 
if (v_isShared_1002_ == 0)
{
v___x_1013_ = v___x_1001_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_ks_998_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v_vs_999_);
v___x_1013_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1014_ = lean_unsigned_to_nat(1u);
v___x_1015_ = lean_nat_add(v_x_995_, v___x_1014_);
lean_dec(v_x_995_);
v_x_994_ = v___x_1013_;
v_x_995_ = v___x_1015_;
goto _start;
}
}
else
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1018_ = lean_array_fset(v_ks_998_, v_x_995_, v_x_996_);
v___x_1019_ = lean_array_fset(v_vs_999_, v_x_995_, v_x_997_);
lean_dec(v_x_995_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 1, v___x_1019_);
lean_ctor_set(v___x_1001_, 0, v___x_1018_);
v___x_1021_ = v___x_1001_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1022_, 1, v___x_1019_);
v___x_1021_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
return v___x_1021_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(lean_object* v_n_1024_, lean_object* v_k_1025_, lean_object* v_v_1026_){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = lean_unsigned_to_nat(0u);
v___x_1028_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_n_1024_, v___x_1027_, v_k_1025_, v_v_1026_);
return v___x_1028_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0(void){
_start:
{
lean_object* v___x_1029_; 
v___x_1029_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(lean_object* v_x_1030_, size_t v_x_1031_, size_t v_x_1032_, lean_object* v_x_1033_, lean_object* v_x_1034_){
_start:
{
if (lean_obj_tag(v_x_1030_) == 0)
{
lean_object* v_es_1035_; size_t v___x_1036_; size_t v___x_1037_; lean_object* v_j_1038_; lean_object* v___x_1039_; uint8_t v___x_1040_; 
v_es_1035_ = lean_ctor_get(v_x_1030_, 0);
v___x_1036_ = ((size_t)31ULL);
v___x_1037_ = lean_usize_land(v_x_1031_, v___x_1036_);
v_j_1038_ = lean_usize_to_nat(v___x_1037_);
v___x_1039_ = lean_array_get_size(v_es_1035_);
v___x_1040_ = lean_nat_dec_lt(v_j_1038_, v___x_1039_);
if (v___x_1040_ == 0)
{
lean_dec(v_j_1038_);
lean_dec(v_x_1034_);
lean_dec_ref(v_x_1033_);
return v_x_1030_;
}
else
{
lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1079_; 
lean_inc_ref(v_es_1035_);
v_isSharedCheck_1079_ = !lean_is_exclusive(v_x_1030_);
if (v_isSharedCheck_1079_ == 0)
{
lean_object* v_unused_1080_; 
v_unused_1080_ = lean_ctor_get(v_x_1030_, 0);
lean_dec(v_unused_1080_);
v___x_1042_ = v_x_1030_;
v_isShared_1043_ = v_isSharedCheck_1079_;
goto v_resetjp_1041_;
}
else
{
lean_dec(v_x_1030_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1079_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v_v_1044_; lean_object* v___x_1045_; lean_object* v_xs_x27_1046_; lean_object* v___y_1048_; 
v_v_1044_ = lean_array_fget(v_es_1035_, v_j_1038_);
v___x_1045_ = lean_box(0);
v_xs_x27_1046_ = lean_array_fset(v_es_1035_, v_j_1038_, v___x_1045_);
switch(lean_obj_tag(v_v_1044_))
{
case 0:
{
lean_object* v_key_1053_; lean_object* v_val_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1064_; 
v_key_1053_ = lean_ctor_get(v_v_1044_, 0);
v_val_1054_ = lean_ctor_get(v_v_1044_, 1);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_v_1044_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1056_ = v_v_1044_;
v_isShared_1057_ = v_isSharedCheck_1064_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_val_1054_);
lean_inc(v_key_1053_);
lean_dec(v_v_1044_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1064_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
uint8_t v___x_1058_; 
v___x_1058_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_1033_, v_key_1053_);
if (v___x_1058_ == 0)
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
lean_del_object(v___x_1056_);
v___x_1059_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1053_, v_val_1054_, v_x_1033_, v_x_1034_);
v___x_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
v___y_1048_ = v___x_1060_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1062_; 
lean_dec(v_val_1054_);
lean_dec(v_key_1053_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v_x_1034_);
lean_ctor_set(v___x_1056_, 0, v_x_1033_);
v___x_1062_ = v___x_1056_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_x_1033_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v_x_1034_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
v___y_1048_ = v___x_1062_;
goto v___jp_1047_;
}
}
}
}
case 1:
{
lean_object* v_node_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1077_; 
v_node_1065_ = lean_ctor_get(v_v_1044_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v_v_1044_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1067_ = v_v_1044_;
v_isShared_1068_ = v_isSharedCheck_1077_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_node_1065_);
lean_dec(v_v_1044_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1077_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
size_t v___x_1069_; size_t v___x_1070_; size_t v___x_1071_; size_t v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1075_; 
v___x_1069_ = ((size_t)5ULL);
v___x_1070_ = lean_usize_shift_right(v_x_1031_, v___x_1069_);
v___x_1071_ = ((size_t)1ULL);
v___x_1072_ = lean_usize_add(v_x_1032_, v___x_1071_);
v___x_1073_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_node_1065_, v___x_1070_, v___x_1072_, v_x_1033_, v_x_1034_);
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 0, v___x_1073_);
v___x_1075_ = v___x_1067_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v___x_1073_);
v___x_1075_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
v___y_1048_ = v___x_1075_;
goto v___jp_1047_;
}
}
}
default: 
{
lean_object* v___x_1078_; 
v___x_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1078_, 0, v_x_1033_);
lean_ctor_set(v___x_1078_, 1, v_x_1034_);
v___y_1048_ = v___x_1078_;
goto v___jp_1047_;
}
}
v___jp_1047_:
{
lean_object* v___x_1049_; lean_object* v___x_1051_; 
v___x_1049_ = lean_array_fset(v_xs_x27_1046_, v_j_1038_, v___y_1048_);
lean_dec(v_j_1038_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1049_);
v___x_1051_ = v___x_1042_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
}
}
else
{
lean_object* v_ks_1081_; lean_object* v_vs_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1100_; 
v_ks_1081_ = lean_ctor_get(v_x_1030_, 0);
v_vs_1082_ = lean_ctor_get(v_x_1030_, 1);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_x_1030_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1084_ = v_x_1030_;
v_isShared_1085_ = v_isSharedCheck_1100_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_vs_1082_);
lean_inc(v_ks_1081_);
lean_dec(v_x_1030_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1100_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1087_; 
if (v_isShared_1085_ == 0)
{
v___x_1087_ = v___x_1084_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_ks_1081_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_vs_1082_);
v___x_1087_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v_newNode_1088_; size_t v___x_1089_; uint8_t v___x_1090_; 
v_newNode_1088_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v___x_1087_, v_x_1033_, v_x_1034_);
v___x_1089_ = ((size_t)7ULL);
v___x_1090_ = lean_usize_dec_le(v___x_1089_, v_x_1032_);
if (v___x_1090_ == 0)
{
lean_object* v___x_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; 
v___x_1091_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1088_);
v___x_1092_ = lean_unsigned_to_nat(4u);
v___x_1093_ = lean_nat_dec_lt(v___x_1091_, v___x_1092_);
lean_dec(v___x_1091_);
if (v___x_1093_ == 0)
{
lean_object* v_ks_1094_; lean_object* v_vs_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v_ks_1094_ = lean_ctor_get(v_newNode_1088_, 0);
lean_inc_ref(v_ks_1094_);
v_vs_1095_ = lean_ctor_get(v_newNode_1088_, 1);
lean_inc_ref(v_vs_1095_);
lean_dec_ref(v_newNode_1088_);
v___x_1096_ = lean_unsigned_to_nat(0u);
v___x_1097_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1098_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_x_1032_, v_ks_1094_, v_vs_1095_, v___x_1096_, v___x_1097_);
lean_dec_ref(v_vs_1095_);
lean_dec_ref(v_ks_1094_);
return v___x_1098_;
}
else
{
return v_newNode_1088_;
}
}
else
{
return v_newNode_1088_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(size_t v_depth_1101_, lean_object* v_keys_1102_, lean_object* v_vals_1103_, lean_object* v_i_1104_, lean_object* v_entries_1105_){
_start:
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = lean_array_get_size(v_keys_1102_);
v___x_1107_ = lean_nat_dec_lt(v_i_1104_, v___x_1106_);
if (v___x_1107_ == 0)
{
lean_dec(v_i_1104_);
return v_entries_1105_;
}
else
{
lean_object* v_k_1108_; lean_object* v_v_1109_; uint64_t v___x_1110_; size_t v_h_1111_; size_t v___x_1112_; lean_object* v___x_1113_; size_t v___x_1114_; size_t v___x_1115_; size_t v___x_1116_; size_t v_h_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v_k_1108_ = lean_array_fget_borrowed(v_keys_1102_, v_i_1104_);
v_v_1109_ = lean_array_fget_borrowed(v_vals_1103_, v_i_1104_);
v___x_1110_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_k_1108_);
v_h_1111_ = lean_uint64_to_usize(v___x_1110_);
v___x_1112_ = ((size_t)5ULL);
v___x_1113_ = lean_unsigned_to_nat(1u);
v___x_1114_ = ((size_t)1ULL);
v___x_1115_ = lean_usize_sub(v_depth_1101_, v___x_1114_);
v___x_1116_ = lean_usize_mul(v___x_1112_, v___x_1115_);
v_h_1117_ = lean_usize_shift_right(v_h_1111_, v___x_1116_);
v___x_1118_ = lean_nat_add(v_i_1104_, v___x_1113_);
lean_dec(v_i_1104_);
lean_inc(v_v_1109_);
lean_inc(v_k_1108_);
v___x_1119_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_entries_1105_, v_h_1117_, v_depth_1101_, v_k_1108_, v_v_1109_);
v_i_1104_ = v___x_1118_;
v_entries_1105_ = v___x_1119_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg___boxed(lean_object* v_depth_1121_, lean_object* v_keys_1122_, lean_object* v_vals_1123_, lean_object* v_i_1124_, lean_object* v_entries_1125_){
_start:
{
size_t v_depth_boxed_1126_; lean_object* v_res_1127_; 
v_depth_boxed_1126_ = lean_unbox_usize(v_depth_1121_);
lean_dec(v_depth_1121_);
v_res_1127_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_boxed_1126_, v_keys_1122_, v_vals_1123_, v_i_1124_, v_entries_1125_);
lean_dec_ref(v_vals_1123_);
lean_dec_ref(v_keys_1122_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___boxed(lean_object* v_x_1128_, lean_object* v_x_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_, lean_object* v_x_1132_){
_start:
{
size_t v_x_11736__boxed_1133_; size_t v_x_11737__boxed_1134_; lean_object* v_res_1135_; 
v_x_11736__boxed_1133_ = lean_unbox_usize(v_x_1129_);
lean_dec(v_x_1129_);
v_x_11737__boxed_1134_ = lean_unbox_usize(v_x_1130_);
lean_dec(v_x_1130_);
v_res_1135_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1128_, v_x_11736__boxed_1133_, v_x_11737__boxed_1134_, v_x_1131_, v_x_1132_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(lean_object* v_x_1136_, lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
uint64_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; lean_object* v___x_1142_; 
v___x_1139_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1137_);
v___x_1140_ = lean_uint64_to_usize(v___x_1139_);
v___x_1141_ = ((size_t)1ULL);
v___x_1142_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1136_, v___x_1140_, v___x_1141_, v_x_1137_, v_x_1138_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(lean_object* v_keys_1143_, lean_object* v_vals_1144_, lean_object* v_i_1145_, lean_object* v_k_1146_){
_start:
{
lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1147_ = lean_array_get_size(v_keys_1143_);
v___x_1148_ = lean_nat_dec_lt(v_i_1145_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; 
lean_dec(v_i_1145_);
v___x_1149_ = lean_box(0);
return v___x_1149_;
}
else
{
lean_object* v_k_x27_1150_; uint8_t v___x_1151_; 
v_k_x27_1150_ = lean_array_fget_borrowed(v_keys_1143_, v_i_1145_);
v___x_1151_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_k_1146_, v_k_x27_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = lean_unsigned_to_nat(1u);
v___x_1153_ = lean_nat_add(v_i_1145_, v___x_1152_);
lean_dec(v_i_1145_);
v_i_1145_ = v___x_1153_;
goto _start;
}
else
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_array_fget_borrowed(v_vals_1144_, v_i_1145_);
lean_dec(v_i_1145_);
lean_inc(v___x_1155_);
v___x_1156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
return v___x_1156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg___boxed(lean_object* v_keys_1157_, lean_object* v_vals_1158_, lean_object* v_i_1159_, lean_object* v_k_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_1157_, v_vals_1158_, v_i_1159_, v_k_1160_);
lean_dec_ref(v_k_1160_);
lean_dec_ref(v_vals_1158_);
lean_dec_ref(v_keys_1157_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(lean_object* v_x_1162_, size_t v_x_1163_, lean_object* v_x_1164_){
_start:
{
if (lean_obj_tag(v_x_1162_) == 0)
{
lean_object* v_es_1165_; lean_object* v___x_1166_; size_t v___x_1167_; size_t v___x_1168_; lean_object* v_j_1169_; lean_object* v___x_1170_; 
v_es_1165_ = lean_ctor_get(v_x_1162_, 0);
v___x_1166_ = lean_box(2);
v___x_1167_ = ((size_t)31ULL);
v___x_1168_ = lean_usize_land(v_x_1163_, v___x_1167_);
v_j_1169_ = lean_usize_to_nat(v___x_1168_);
v___x_1170_ = lean_array_get_borrowed(v___x_1166_, v_es_1165_, v_j_1169_);
lean_dec(v_j_1169_);
switch(lean_obj_tag(v___x_1170_))
{
case 0:
{
lean_object* v_key_1171_; lean_object* v_val_1172_; uint8_t v___x_1173_; 
v_key_1171_ = lean_ctor_get(v___x_1170_, 0);
v_val_1172_ = lean_ctor_get(v___x_1170_, 1);
v___x_1173_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_1164_, v_key_1171_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; 
v___x_1174_ = lean_box(0);
return v___x_1174_;
}
else
{
lean_object* v___x_1175_; 
lean_inc(v_val_1172_);
v___x_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1175_, 0, v_val_1172_);
return v___x_1175_;
}
}
case 1:
{
lean_object* v_node_1176_; size_t v___x_1177_; size_t v___x_1178_; 
v_node_1176_ = lean_ctor_get(v___x_1170_, 0);
v___x_1177_ = ((size_t)5ULL);
v___x_1178_ = lean_usize_shift_right(v_x_1163_, v___x_1177_);
v_x_1162_ = v_node_1176_;
v_x_1163_ = v___x_1178_;
goto _start;
}
default: 
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_box(0);
return v___x_1180_;
}
}
}
else
{
lean_object* v_ks_1181_; lean_object* v_vs_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v_ks_1181_ = lean_ctor_get(v_x_1162_, 0);
v_vs_1182_ = lean_ctor_get(v_x_1162_, 1);
v___x_1183_ = lean_unsigned_to_nat(0u);
v___x_1184_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_ks_1181_, v_vs_1182_, v___x_1183_, v_x_1164_);
return v___x_1184_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg___boxed(lean_object* v_x_1185_, lean_object* v_x_1186_, lean_object* v_x_1187_){
_start:
{
size_t v_x_11920__boxed_1188_; lean_object* v_res_1189_; 
v_x_11920__boxed_1188_ = lean_unbox_usize(v_x_1186_);
lean_dec(v_x_1186_);
v_res_1189_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1185_, v_x_11920__boxed_1188_, v_x_1187_);
lean_dec_ref(v_x_1187_);
lean_dec_ref(v_x_1185_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
uint64_t v___x_1192_; size_t v___x_1193_; lean_object* v___x_1194_; 
v___x_1192_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1191_);
v___x_1193_ = lean_uint64_to_usize(v___x_1192_);
v___x_1194_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1190_, v___x_1193_, v_x_1191_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg___boxed(lean_object* v_x_1195_, lean_object* v_x_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_1195_, v_x_1196_);
lean_dec_ref(v_x_1196_);
lean_dec_ref(v_x_1195_);
return v_res_1197_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1198_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1199_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0);
v___x_1200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(lean_object* v_realizeMapRef_1201_, lean_object* v_env_1202_, lean_object* v_env_1203_, lean_object* v_forConst_1204_, lean_object* v_ctx_1205_, lean_object* v_realize_1206_, lean_object* v_opts_1207_, lean_object* v_key_1208_, lean_object* v_inst_1209_, lean_object* v_____r_1210_){
_start:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v_fst_1215_; lean_object* v_snd_1216_; lean_object* v___y_1266_; lean_object* v___x_1271_; 
v___x_1212_ = lean_io_promise_new();
v___x_1213_ = lean_st_ref_take(v_realizeMapRef_1201_);
v___x_1271_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1213_, v_inst_1209_);
if (lean_obj_tag(v___x_1271_) == 0)
{
lean_object* v___x_1272_; 
v___x_1272_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1);
v___y_1266_ = v___x_1272_;
goto v___jp_1265_;
}
else
{
lean_object* v_val_1273_; 
v_val_1273_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_val_1273_);
lean_dec_ref_known(v___x_1271_, 1);
v___y_1266_ = v_val_1273_;
goto v___jp_1265_;
}
v___jp_1214_:
{
lean_object* v___x_1217_; 
v___x_1217_ = lean_st_ref_put(v_realizeMapRef_1201_, v_snd_1216_);
if (lean_obj_tag(v_fst_1215_) == 1)
{
lean_object* v_val_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1226_; 
lean_dec(v___x_1212_);
lean_dec_ref(v_opts_1207_);
lean_dec_ref(v_realize_1206_);
lean_dec_ref(v_ctx_1205_);
lean_dec(v_forConst_1204_);
lean_dec_ref(v_env_1203_);
lean_dec(v_env_1202_);
v_val_1218_ = lean_ctor_get(v_fst_1215_, 0);
v_isSharedCheck_1226_ = !lean_is_exclusive(v_fst_1215_);
if (v_isSharedCheck_1226_ == 0)
{
v___x_1220_ = v_fst_1215_;
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_val_1218_);
lean_dec(v_fst_1215_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1222_; lean_object* v___x_1224_; 
v___x_1222_ = lean_task_get_own(v_val_1218_);
if (v_isShared_1221_ == 0)
{
lean_ctor_set_tag(v___x_1220_, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1222_);
v___x_1224_ = v___x_1220_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v___x_1222_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
else
{
lean_object* v_base_1227_; lean_object* v_serverBaseExts_1228_; lean_object* v_checked_1229_; lean_object* v_asyncConstsMap_1230_; lean_object* v_asyncCtx_x3f_1231_; lean_object* v_localRealizationCtxMap_1232_; lean_object* v_allRealizations_1233_; uint8_t v_isExporting_1234_; uint8_t v_isRecordingDeps_1235_; lean_object* v_synthCacheRaw_x3f_1236_; lean_object* v_declChangeLog_1237_; lean_object* v_recordingConstGen_1238_; lean_object* v_constAddedGens_1239_; lean_object* v_constGen_1240_; lean_object* v_importRealizationCtx_x3f_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1252_; 
lean_dec(v_fst_1215_);
v_base_1227_ = lean_ctor_get(v_env_1202_, 0);
lean_inc_ref(v_base_1227_);
v_serverBaseExts_1228_ = lean_ctor_get(v_env_1202_, 1);
lean_inc_ref(v_serverBaseExts_1228_);
v_checked_1229_ = lean_ctor_get(v_env_1202_, 2);
lean_inc_ref(v_checked_1229_);
v_asyncConstsMap_1230_ = lean_ctor_get(v_env_1202_, 3);
lean_inc_ref(v_asyncConstsMap_1230_);
v_asyncCtx_x3f_1231_ = lean_ctor_get(v_env_1202_, 4);
lean_inc(v_asyncCtx_x3f_1231_);
v_localRealizationCtxMap_1232_ = lean_ctor_get(v_env_1202_, 6);
lean_inc(v_localRealizationCtxMap_1232_);
v_allRealizations_1233_ = lean_ctor_get(v_env_1202_, 7);
lean_inc_ref(v_allRealizations_1233_);
v_isExporting_1234_ = lean_ctor_get_uint8(v_env_1202_, sizeof(void*)*13);
v_isRecordingDeps_1235_ = lean_ctor_get_uint8(v_env_1202_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_1236_ = lean_ctor_get(v_env_1202_, 8);
lean_inc(v_synthCacheRaw_x3f_1236_);
v_declChangeLog_1237_ = lean_ctor_get(v_env_1202_, 9);
lean_inc_ref(v_declChangeLog_1237_);
v_recordingConstGen_1238_ = lean_ctor_get(v_env_1202_, 10);
lean_inc(v_recordingConstGen_1238_);
v_constAddedGens_1239_ = lean_ctor_get(v_env_1202_, 11);
lean_inc_ref(v_constAddedGens_1239_);
v_constGen_1240_ = lean_ctor_get(v_env_1202_, 12);
lean_inc(v_constGen_1240_);
lean_dec(v_env_1202_);
v_importRealizationCtx_x3f_1241_ = lean_ctor_get(v_env_1203_, 5);
v_isSharedCheck_1252_ = !lean_is_exclusive(v_env_1203_);
if (v_isSharedCheck_1252_ == 0)
{
lean_object* v_unused_1253_; lean_object* v_unused_1254_; lean_object* v_unused_1255_; lean_object* v_unused_1256_; lean_object* v_unused_1257_; lean_object* v_unused_1258_; lean_object* v_unused_1259_; lean_object* v_unused_1260_; lean_object* v_unused_1261_; lean_object* v_unused_1262_; lean_object* v_unused_1263_; lean_object* v_unused_1264_; 
v_unused_1253_ = lean_ctor_get(v_env_1203_, 12);
lean_dec(v_unused_1253_);
v_unused_1254_ = lean_ctor_get(v_env_1203_, 11);
lean_dec(v_unused_1254_);
v_unused_1255_ = lean_ctor_get(v_env_1203_, 10);
lean_dec(v_unused_1255_);
v_unused_1256_ = lean_ctor_get(v_env_1203_, 9);
lean_dec(v_unused_1256_);
v_unused_1257_ = lean_ctor_get(v_env_1203_, 8);
lean_dec(v_unused_1257_);
v_unused_1258_ = lean_ctor_get(v_env_1203_, 7);
lean_dec(v_unused_1258_);
v_unused_1259_ = lean_ctor_get(v_env_1203_, 6);
lean_dec(v_unused_1259_);
v_unused_1260_ = lean_ctor_get(v_env_1203_, 4);
lean_dec(v_unused_1260_);
v_unused_1261_ = lean_ctor_get(v_env_1203_, 3);
lean_dec(v_unused_1261_);
v_unused_1262_ = lean_ctor_get(v_env_1203_, 2);
lean_dec(v_unused_1262_);
v_unused_1263_ = lean_ctor_get(v_env_1203_, 1);
lean_dec(v_unused_1263_);
v_unused_1264_ = lean_ctor_get(v_env_1203_, 0);
lean_dec(v_unused_1264_);
v___x_1243_ = v_env_1203_;
v_isShared_1244_ = v_isSharedCheck_1252_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_importRealizationCtx_x3f_1241_);
lean_dec(v_env_1203_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1252_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1245_; lean_object* v___x_1247_; 
v___x_1245_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_forConst_1204_, v_ctx_1205_, v_localRealizationCtxMap_1232_);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 12, v_constGen_1240_);
lean_ctor_set(v___x_1243_, 11, v_constAddedGens_1239_);
lean_ctor_set(v___x_1243_, 10, v_recordingConstGen_1238_);
lean_ctor_set(v___x_1243_, 9, v_declChangeLog_1237_);
lean_ctor_set(v___x_1243_, 8, v_synthCacheRaw_x3f_1236_);
lean_ctor_set(v___x_1243_, 7, v_allRealizations_1233_);
lean_ctor_set(v___x_1243_, 6, v___x_1245_);
lean_ctor_set(v___x_1243_, 4, v_asyncCtx_x3f_1231_);
lean_ctor_set(v___x_1243_, 3, v_asyncConstsMap_1230_);
lean_ctor_set(v___x_1243_, 2, v_checked_1229_);
lean_ctor_set(v___x_1243_, 1, v_serverBaseExts_1228_);
lean_ctor_set(v___x_1243_, 0, v_base_1227_);
v___x_1247_ = v___x_1243_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_base_1227_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v_serverBaseExts_1228_);
lean_ctor_set(v_reuseFailAlloc_1251_, 2, v_checked_1229_);
lean_ctor_set(v_reuseFailAlloc_1251_, 3, v_asyncConstsMap_1230_);
lean_ctor_set(v_reuseFailAlloc_1251_, 4, v_asyncCtx_x3f_1231_);
lean_ctor_set(v_reuseFailAlloc_1251_, 5, v_importRealizationCtx_x3f_1241_);
lean_ctor_set(v_reuseFailAlloc_1251_, 6, v___x_1245_);
lean_ctor_set(v_reuseFailAlloc_1251_, 7, v_allRealizations_1233_);
lean_ctor_set(v_reuseFailAlloc_1251_, 8, v_synthCacheRaw_x3f_1236_);
lean_ctor_set(v_reuseFailAlloc_1251_, 9, v_declChangeLog_1237_);
lean_ctor_set(v_reuseFailAlloc_1251_, 10, v_recordingConstGen_1238_);
lean_ctor_set(v_reuseFailAlloc_1251_, 11, v_constAddedGens_1239_);
lean_ctor_set(v_reuseFailAlloc_1251_, 12, v_constGen_1240_);
v___x_1247_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
lean_ctor_set_uint8(v___x_1247_, sizeof(void*)*13, v_isExporting_1234_);
lean_ctor_set_uint8(v___x_1247_, sizeof(void*)*13 + 1, v_isRecordingDeps_1235_);
v___x_1248_ = lean_apply_3(v_realize_1206_, v___x_1247_, v_opts_1207_, lean_box(0));
lean_inc(v___x_1248_);
v___x_1249_ = lean_io_promise_resolve(v___x_1248_, v___x_1212_);
lean_dec(v___x_1212_);
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1248_);
return v___x_1250_;
}
}
}
}
v___jp_1265_:
{
lean_object* v___x_1267_; 
v___x_1267_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v___y_1266_, v_key_1208_);
if (lean_obj_tag(v___x_1267_) == 0)
{
lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1268_ = l_IO_Promise_result_x21___redArg(v___x_1212_);
v___x_1269_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v___y_1266_, v_key_1208_, v___x_1268_);
v___x_1270_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_inst_1209_, v___x_1269_, v___x_1213_);
v_fst_1215_ = v___x_1267_;
v_snd_1216_ = v___x_1270_;
goto v___jp_1214_;
}
else
{
lean_dec_ref(v___y_1266_);
lean_dec(v_inst_1209_);
lean_dec_ref(v_key_1208_);
v_fst_1215_ = v___x_1267_;
v_snd_1216_ = v___x_1213_;
goto v___jp_1214_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___boxed(lean_object* v_realizeMapRef_1274_, lean_object* v_env_1275_, lean_object* v_env_1276_, lean_object* v_forConst_1277_, lean_object* v_ctx_1278_, lean_object* v_realize_1279_, lean_object* v_opts_1280_, lean_object* v_key_1281_, lean_object* v_inst_1282_, lean_object* v_____r_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_res_1285_; 
v_res_1285_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1274_, v_env_1275_, v_env_1276_, v_forConst_1277_, v_ctx_1278_, v_realize_1279_, v_opts_1280_, v_key_1281_, v_inst_1282_, v_____r_1283_);
lean_dec(v_realizeMapRef_1274_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(lean_object* v_inst_1292_, lean_object* v_env_1293_, lean_object* v_forConst_1294_, lean_object* v_key_1295_, lean_object* v_realize_1296_){
_start:
{
lean_object* v___x_1298_; lean_object* v_a_1300_; lean_object* v___y_1304_; lean_object* v_ctx_1307_; uint8_t v___x_1321_; 
v___x_1298_ = lean_io_get_num_heartbeats();
v___x_1321_ = l_Lean_Environment_isImportedConst(v_env_1293_, v_forConst_1294_);
if (v___x_1321_ == 0)
{
lean_object* v_localRealizationCtxMap_1322_; lean_object* v___x_1323_; 
v_localRealizationCtxMap_1322_ = lean_ctor_get(v_env_1293_, 6);
v___x_1323_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localRealizationCtxMap_1322_, v_forConst_1294_);
if (lean_obj_tag(v___x_1323_) == 0)
{
lean_object* v___x_1324_; uint8_t v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
lean_dec(v___x_1298_);
lean_dec_ref(v_realize_1296_);
lean_dec_ref(v_key_1295_);
lean_dec_ref(v_env_1293_);
v___x_1324_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0));
v___x_1325_ = 1;
v___x_1326_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_inst_1292_, v___x_1325_);
v___x_1327_ = lean_string_append(v___x_1324_, v___x_1326_);
lean_dec_ref(v___x_1326_);
v___x_1328_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1));
v___x_1329_ = lean_string_append(v___x_1327_, v___x_1328_);
v___x_1330_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_forConst_1294_, v___x_1325_);
v___x_1331_ = lean_string_append(v___x_1329_, v___x_1330_);
lean_dec_ref(v___x_1330_);
v___x_1332_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2));
v___x_1333_ = lean_string_append(v___x_1331_, v___x_1332_);
v___x_1334_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1333_);
v___x_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1334_);
return v___x_1335_;
}
else
{
lean_object* v_val_1336_; 
v_val_1336_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_val_1336_);
lean_dec_ref_known(v___x_1323_, 1);
v_ctx_1307_ = v_val_1336_;
goto v___jp_1306_;
}
}
else
{
lean_object* v_importRealizationCtx_x3f_1337_; 
v_importRealizationCtx_x3f_1337_ = lean_ctor_get(v_env_1293_, 5);
if (lean_obj_tag(v_importRealizationCtx_x3f_1337_) == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
lean_dec(v___x_1298_);
lean_dec_ref(v_realize_1296_);
lean_dec_ref(v_key_1295_);
lean_dec(v_forConst_1294_);
lean_dec_ref(v_env_1293_);
lean_dec(v_inst_1292_);
v___x_1338_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4));
v___x_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
return v___x_1339_;
}
else
{
lean_object* v_val_1340_; 
v_val_1340_ = lean_ctor_get(v_importRealizationCtx_x3f_1337_, 0);
lean_inc(v_val_1340_);
v_ctx_1307_ = v_val_1340_;
goto v___jp_1306_;
}
}
v___jp_1299_:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1301_ = lean_io_set_heartbeats(v___x_1298_);
v___x_1302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1302_, 0, v_a_1300_);
return v___x_1302_;
}
v___jp_1303_:
{
lean_object* v_a_1305_; 
v_a_1305_ = lean_ctor_get(v___y_1304_, 0);
lean_inc(v_a_1305_);
lean_dec_ref(v___y_1304_);
v_a_1300_ = v_a_1305_;
goto v___jp_1299_;
}
v___jp_1306_:
{
lean_object* v_env_1308_; lean_object* v_opts_1309_; lean_object* v_realizeMapRef_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v_env_1308_ = lean_ctor_get(v_ctx_1307_, 0);
lean_inc(v_env_1308_);
v_opts_1309_ = lean_ctor_get(v_ctx_1307_, 1);
lean_inc_ref(v_opts_1309_);
v_realizeMapRef_1310_ = lean_ctor_get(v_ctx_1307_, 2);
lean_inc(v_realizeMapRef_1310_);
v___x_1311_ = lean_st_ref_get(v_realizeMapRef_1310_);
v___x_1312_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1311_, v_inst_1292_);
lean_dec(v___x_1311_);
if (lean_obj_tag(v___x_1312_) == 1)
{
lean_object* v_val_1313_; lean_object* v___x_1314_; 
v_val_1313_ = lean_ctor_get(v___x_1312_, 0);
lean_inc(v_val_1313_);
lean_dec_ref_known(v___x_1312_, 1);
v___x_1314_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_val_1313_, v_key_1295_);
lean_dec(v_val_1313_);
if (lean_obj_tag(v___x_1314_) == 1)
{
lean_object* v_val_1315_; lean_object* v___x_1316_; 
lean_dec(v_realizeMapRef_1310_);
lean_dec_ref(v_opts_1309_);
lean_dec(v_env_1308_);
lean_dec_ref(v_ctx_1307_);
lean_dec_ref(v_realize_1296_);
lean_dec_ref(v_key_1295_);
lean_dec(v_forConst_1294_);
lean_dec_ref(v_env_1293_);
lean_dec(v_inst_1292_);
v_val_1315_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_val_1315_);
lean_dec_ref_known(v___x_1314_, 1);
v___x_1316_ = lean_task_get_own(v_val_1315_);
v_a_1300_ = v___x_1316_;
goto v___jp_1299_;
}
else
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
lean_dec(v___x_1314_);
v___x_1317_ = lean_box(0);
v___x_1318_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1310_, v_env_1308_, v_env_1293_, v_forConst_1294_, v_ctx_1307_, v_realize_1296_, v_opts_1309_, v_key_1295_, v_inst_1292_, v___x_1317_);
lean_dec(v_realizeMapRef_1310_);
v___y_1304_ = v___x_1318_;
goto v___jp_1303_;
}
}
else
{
lean_object* v___x_1319_; lean_object* v___x_1320_; 
lean_dec(v___x_1312_);
v___x_1319_ = lean_box(0);
v___x_1320_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1310_, v_env_1308_, v_env_1293_, v_forConst_1294_, v_ctx_1307_, v_realize_1296_, v_opts_1309_, v_key_1295_, v_inst_1292_, v___x_1319_);
lean_dec(v_realizeMapRef_1310_);
v___y_1304_ = v___x_1320_;
goto v___jp_1303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___boxed(lean_object* v_inst_1341_, lean_object* v_env_1342_, lean_object* v_forConst_1343_, lean_object* v_key_1344_, lean_object* v_realize_1345_, lean_object* v_a_1346_){
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1341_, v_env_1342_, v_forConst_1343_, v_key_1344_, v_realize_1345_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(lean_object* v_msg_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_){
_start:
{
lean_object* v___f_1354_; lean_object* v___x_9952__overap_1355_; lean_object* v___x_1356_; 
v___f_1354_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_9952__overap_1355_ = lean_panic_fn_borrowed(v___f_1354_, v_msg_1348_);
lean_inc(v___y_1352_);
lean_inc_ref(v___y_1351_);
lean_inc(v___y_1350_);
lean_inc_ref(v___y_1349_);
v___x_1356_ = lean_apply_5(v___x_9952__overap_1355_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, lean_box(0));
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg___boxed(lean_object* v_msg_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(lean_object* v_realize_1364_, lean_object* v_inst_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_){
_start:
{
lean_object* v___x_1371_; 
lean_inc(v___y_1369_);
lean_inc_ref(v___y_1368_);
lean_inc(v___y_1367_);
v___x_1371_ = lean_apply_5(v_realize_1364_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, lean_box(0));
if (lean_obj_tag(v___x_1371_) == 0)
{
lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1380_; 
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1374_ = v___x_1371_;
v_isShared_1375_ = v_isSharedCheck_1380_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v___x_1371_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1380_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1376_; lean_object* v___x_1378_; 
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v_inst_1365_);
lean_ctor_set(v___x_1376_, 1, v_a_1372_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 0, v___x_1376_);
v___x_1378_ = v___x_1374_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1376_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
else
{
lean_object* v_a_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1388_; 
lean_dec(v_inst_1365_);
v_a_1381_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1383_ = v___x_1371_;
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_a_1381_);
lean_dec(v___x_1371_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1386_; 
if (v_isShared_1384_ == 0)
{
v___x_1386_ = v___x_1383_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v_a_1381_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed(lean_object* v_realize_1389_, lean_object* v_inst_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(v_realize_1389_, v_inst_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
return v_res_1396_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1397_ = l_Lean_Options_empty;
v___x_1398_ = l_Lean_Core_getMaxHeartbeats(v___x_1397_);
return v___x_1398_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; 
v___x_1399_ = lean_box(0);
v___x_1400_ = lean_unsigned_to_nat(16u);
v___x_1401_ = lean_mk_array(v___x_1400_, v___x_1399_);
return v___x_1401_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1402_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1);
v___x_1403_ = lean_unsigned_to_nat(0u);
v___x_1404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
lean_ctor_set(v___x_1404_, 1, v___x_1402_);
return v___x_1404_;
}
}
static uint16_t _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_1405_; uint16_t v___x_1406_; 
v___x_1405_ = l_Lean_Options_empty;
v___x_1406_ = l_Lean_OptionFlags_ofOptions(v___x_1405_);
return v___x_1406_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1409_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1410_ = lean_unsigned_to_nat(36u);
v___x_1411_ = lean_unsigned_to_nat(2941u);
v___x_1412_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1413_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1414_ = l_mkPanicMessageWithDecl(v___x_1413_, v___x_1412_, v___x_1411_, v___x_1410_, v___x_1409_);
return v___x_1414_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1415_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1416_ = lean_unsigned_to_nat(48u);
v___x_1417_ = lean_unsigned_to_nat(2932u);
v___x_1418_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1419_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1420_ = l_mkPanicMessageWithDecl(v___x_1419_, v___x_1418_, v___x_1417_, v___x_1416_, v___x_1415_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(lean_object* v_inst_1421_, lean_object* v_inst_1422_, lean_object* v_forConst_1423_, lean_object* v_key_1424_, lean_object* v_realize_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_){
_start:
{
lean_object* v___f_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v_env_1434_; uint8_t v___x_1435_; 
lean_inc(v_inst_1422_);
lean_inc_ref(v_realize_1425_);
v___f_1431_ = lean_alloc_closure((void*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1431_, 0, v_realize_1425_);
lean_closure_set(v___f_1431_, 1, v_inst_1422_);
v___x_1432_ = l___private_Lean_Meta_Basic_0__Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_373817412____hygCtx___hyg_13_;
v___x_1433_ = lean_st_ref_get(v_a_1429_);
v_env_1434_ = lean_ctor_get(v___x_1433_, 0);
lean_inc_ref(v_env_1434_);
lean_dec(v___x_1433_);
v___x_1435_ = l_Lean_Environment_areRealizationsEnabledForConst(v_env_1434_, v_forConst_1423_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; 
lean_dec_ref(v_env_1434_);
lean_dec_ref(v___f_1431_);
lean_dec_ref(v_key_1424_);
lean_dec(v_forConst_1423_);
lean_dec(v_inst_1422_);
lean_dec(v_inst_1421_);
lean_inc(v_a_1429_);
lean_inc_ref(v_a_1428_);
lean_inc(v_a_1427_);
lean_inc_ref(v_a_1426_);
v___x_1436_ = lean_apply_5(v_realize_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, lean_box(0));
return v___x_1436_;
}
else
{
uint8_t v___x_1437_; lean_object* v___x_1438_; lean_object* v_toCold_1439_; lean_object* v_ref_1440_; lean_object* v_fileName_1441_; lean_object* v_fileMap_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; uint16_t v___x_1454_; uint8_t v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
lean_dec_ref(v_realize_1425_);
v___x_1437_ = 0;
v___x_1438_ = lean_io_get_num_heartbeats();
v_toCold_1439_ = lean_ctor_get(v_a_1428_, 0);
v_ref_1440_ = lean_ctor_get(v_a_1428_, 2);
v_fileName_1441_ = lean_ctor_get(v_toCold_1439_, 0);
v_fileMap_1442_ = lean_ctor_get(v_toCold_1439_, 1);
v___x_1443_ = l_Lean_Options_empty;
v___x_1444_ = lean_unsigned_to_nat(1000u);
v___x_1445_ = lean_box(0);
v___x_1446_ = lean_box(0);
v___x_1447_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0);
v___x_1448_ = l_Lean_firstFrontendMacroScope;
v___x_1449_ = lean_box(0);
v___x_1450_ = lean_unsigned_to_nat(0u);
v___x_1451_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2);
lean_inc_ref(v_fileMap_1442_);
lean_inc_ref(v_fileName_1441_);
v___x_1452_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1452_, 0, v_fileName_1441_);
lean_ctor_set(v___x_1452_, 1, v_fileMap_1442_);
lean_ctor_set(v___x_1452_, 2, v___x_1443_);
lean_ctor_set(v___x_1452_, 3, v___x_1444_);
lean_ctor_set(v___x_1452_, 4, v___x_1445_);
lean_ctor_set(v___x_1452_, 5, v___x_1446_);
lean_ctor_set(v___x_1452_, 6, v___x_1438_);
lean_ctor_set(v___x_1452_, 7, v___x_1447_);
lean_ctor_set(v___x_1452_, 8, v___x_1445_);
lean_ctor_set(v___x_1452_, 9, v___x_1448_);
lean_ctor_set(v___x_1452_, 10, v___x_1449_);
lean_ctor_set(v___x_1452_, 11, v___x_1451_);
v___x_1453_ = lean_box(0);
v___x_1454_ = lean_uint16_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3);
v___x_1455_ = 0;
v___x_1456_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1456_, 0, v___x_1452_);
lean_ctor_set(v___x_1456_, 1, v___x_1450_);
lean_ctor_set(v___x_1456_, 2, v___x_1453_);
lean_ctor_set_uint16(v___x_1456_, sizeof(void*)*3, v___x_1454_);
lean_ctor_set_uint8(v___x_1456_, sizeof(void*)*3 + 2, v___x_1437_);
lean_ctor_set_uint8(v___x_1456_, sizeof(void*)*3 + 3, v___x_1455_);
lean_ctor_set_uint8(v___x_1456_, sizeof(void*)*3 + 4, v___x_1437_);
v___x_1457_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_realizeValue_realizeAndReport___boxed), 5, 2);
lean_closure_set(v___x_1457_, 0, v___f_1431_);
lean_closure_set(v___x_1457_, 1, v___x_1456_);
v___x_1458_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1421_, v_env_1434_, v_forConst_1423_, v_key_1424_, v___x_1457_);
if (lean_obj_tag(v___x_1458_) == 0)
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1510_; 
v_a_1459_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1510_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1510_ == 0)
{
v___x_1461_ = v___x_1458_;
v_isShared_1462_ = v_isSharedCheck_1510_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1458_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1510_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1463_; 
v___x_1463_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1459_, v___x_1432_);
lean_dec(v_a_1459_);
if (lean_obj_tag(v___x_1463_) == 1)
{
lean_object* v_val_1464_; lean_object* v_res_x3f_1465_; lean_object* v_snap_x3f_1466_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v_snap_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1489_; 
v_val_1464_ = lean_ctor_get(v___x_1463_, 0);
lean_inc(v_val_1464_);
lean_dec_ref_known(v___x_1463_, 1);
v_res_x3f_1465_ = lean_ctor_get(v_val_1464_, 0);
lean_inc_ref(v_res_x3f_1465_);
v_snap_x3f_1466_ = lean_ctor_get(v_val_1464_, 1);
lean_inc(v_snap_x3f_1466_);
lean_dec(v_val_1464_);
if (lean_obj_tag(v_snap_x3f_1466_) == 1)
{
lean_object* v_val_1500_; lean_object* v___x_1501_; 
v_val_1500_ = lean_ctor_get(v_snap_x3f_1466_, 0);
lean_inc(v_val_1500_);
lean_dec_ref_known(v_snap_x3f_1466_, 1);
v___x_1501_ = l_Lean_Syntax_getRange_x3f(v_ref_1440_, v___x_1437_);
if (lean_obj_tag(v___x_1501_) == 1)
{
lean_object* v_val_1502_; lean_object* v_start_1503_; lean_object* v_stop_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v_val_1502_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_val_1502_);
lean_dec_ref_known(v___x_1501_, 1);
v_start_1503_ = lean_ctor_get(v_val_1502_, 0);
lean_inc(v_start_1503_);
v_stop_1504_ = lean_ctor_get(v_val_1502_, 1);
lean_inc(v_stop_1504_);
lean_dec(v_val_1502_);
lean_inc_ref_n(v_fileMap_1442_, 2);
v___x_1505_ = l_Lean_FileMap_toPosition(v_fileMap_1442_, v_start_1503_);
lean_dec(v_start_1503_);
v___x_1506_ = l_Lean_FileMap_toPosition(v_fileMap_1442_, v_stop_1504_);
lean_dec(v_stop_1504_);
v___x_1507_ = l___private_Lean_Meta_Basic_0__Lean_Meta_setAllDiagRanges(v_val_1500_, v___x_1505_, v___x_1506_);
v_snap_1485_ = v___x_1507_;
v___y_1486_ = v_a_1426_;
v___y_1487_ = v_a_1427_;
v___y_1488_ = v_a_1428_;
v___y_1489_ = v_a_1429_;
goto v___jp_1484_;
}
else
{
lean_dec(v___x_1501_);
v_snap_1485_ = v_val_1500_;
v___y_1486_ = v_a_1426_;
v___y_1487_ = v_a_1427_;
v___y_1488_ = v_a_1428_;
v___y_1489_ = v_a_1429_;
goto v___jp_1484_;
}
}
else
{
lean_dec(v_snap_x3f_1466_);
v___y_1468_ = v_a_1426_;
v___y_1469_ = v_a_1427_;
v___y_1470_ = v_a_1428_;
v___y_1471_ = v_a_1429_;
goto v___jp_1467_;
}
v___jp_1467_:
{
if (lean_obj_tag(v_res_x3f_1465_) == 0)
{
lean_object* v_a_1472_; lean_object* v___x_1474_; 
lean_dec(v_inst_1422_);
v_a_1472_ = lean_ctor_get(v_res_x3f_1465_, 0);
lean_inc(v_a_1472_);
lean_dec_ref_known(v_res_x3f_1465_, 1);
if (v_isShared_1462_ == 0)
{
lean_ctor_set_tag(v___x_1461_, 1);
lean_ctor_set(v___x_1461_, 0, v_a_1472_);
v___x_1474_ = v___x_1461_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v_a_1472_);
v___x_1474_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
return v___x_1474_;
}
}
else
{
lean_object* v_a_1476_; lean_object* v___x_1477_; 
v_a_1476_ = lean_ctor_get(v_res_x3f_1465_, 0);
lean_inc(v_a_1476_);
lean_dec_ref_known(v_res_x3f_1465_, 1);
v___x_1477_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1476_, v_inst_1422_);
lean_dec(v_inst_1422_);
lean_dec(v_a_1476_);
if (lean_obj_tag(v___x_1477_) == 0)
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_del_object(v___x_1461_);
v___x_1478_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6);
v___x_1479_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1478_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
return v___x_1479_;
}
else
{
lean_object* v_val_1480_; lean_object* v___x_1482_; 
v_val_1480_ = lean_ctor_get(v___x_1477_, 0);
lean_inc(v_val_1480_);
lean_dec_ref_known(v___x_1477_, 1);
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 0, v_val_1480_);
v___x_1482_ = v___x_1461_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_val_1480_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
}
}
v___jp_1484_:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1490_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_1449_, v_snap_1485_);
v___x_1491_ = l_Lean_Core_logSnapshotTask___redArg(v___x_1490_, v___y_1489_);
if (lean_obj_tag(v___x_1491_) == 0)
{
lean_dec_ref_known(v___x_1491_, 1);
v___y_1468_ = v___y_1486_;
v___y_1469_ = v___y_1487_;
v___y_1470_ = v___y_1488_;
v___y_1471_ = v___y_1489_;
goto v___jp_1467_;
}
else
{
lean_object* v_a_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1499_; 
lean_dec_ref(v_res_x3f_1465_);
lean_del_object(v___x_1461_);
lean_dec(v_inst_1422_);
v_a_1492_ = lean_ctor_get(v___x_1491_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1491_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1494_ = v___x_1491_;
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_a_1492_);
lean_dec(v___x_1491_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1497_; 
if (v_isShared_1495_ == 0)
{
v___x_1497_ = v___x_1494_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_a_1492_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
}
}
else
{
lean_object* v___x_1508_; lean_object* v___x_1509_; 
lean_dec(v___x_1463_);
lean_del_object(v___x_1461_);
lean_dec(v_inst_1422_);
v___x_1508_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7);
v___x_1509_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1508_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_);
return v___x_1509_;
}
}
}
else
{
lean_object* v_a_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1522_; 
lean_dec(v_inst_1422_);
v_a_1511_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1522_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1513_ = v___x_1458_;
v_isShared_1514_ = v_isSharedCheck_1522_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_a_1511_);
lean_dec(v___x_1458_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1522_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1520_; 
v___x_1515_ = lean_io_error_to_string(v_a_1511_);
v___x_1516_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1515_);
v___x_1517_ = l_Lean_MessageData_ofFormat(v___x_1516_);
lean_inc(v_ref_1440_);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v_ref_1440_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 0, v___x_1518_);
v___x_1520_ = v___x_1513_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1518_);
v___x_1520_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
return v___x_1520_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___boxed(lean_object* v_inst_1523_, lean_object* v_inst_1524_, lean_object* v_forConst_1525_, lean_object* v_key_1526_, lean_object* v_realize_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1523_, v_inst_1524_, v_forConst_1525_, v_key_1526_, v_realize_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
lean_dec(v_a_1531_);
lean_dec_ref(v_a_1530_);
lean_dec(v_a_1529_);
lean_dec_ref(v_a_1528_);
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(lean_object* v_keys_1534_, lean_object* v_vals_1535_, lean_object* v_i_1536_, lean_object* v_k_1537_){
_start:
{
lean_object* v___x_1538_; uint8_t v___x_1539_; 
v___x_1538_ = lean_array_get_size(v_keys_1534_);
v___x_1539_ = lean_nat_dec_lt(v_i_1536_, v___x_1538_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1540_; 
lean_dec(v_i_1536_);
v___x_1540_ = lean_box(0);
return v___x_1540_;
}
else
{
lean_object* v_k_x27_1541_; uint8_t v___x_1542_; 
v_k_x27_1541_ = lean_array_fget_borrowed(v_keys_1534_, v_i_1536_);
v___x_1542_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_k_1537_, v_k_x27_1541_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1543_ = lean_unsigned_to_nat(1u);
v___x_1544_ = lean_nat_add(v_i_1536_, v___x_1543_);
lean_dec(v_i_1536_);
v_i_1536_ = v___x_1544_;
goto _start;
}
else
{
lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1546_ = lean_array_fget_borrowed(v_vals_1535_, v_i_1536_);
lean_dec(v_i_1536_);
lean_inc(v___x_1546_);
v___x_1547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
return v___x_1547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg___boxed(lean_object* v_keys_1548_, lean_object* v_vals_1549_, lean_object* v_i_1550_, lean_object* v_k_1551_){
_start:
{
lean_object* v_res_1552_; 
v_res_1552_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_1548_, v_vals_1549_, v_i_1550_, v_k_1551_);
lean_dec_ref(v_k_1551_);
lean_dec_ref(v_vals_1549_);
lean_dec_ref(v_keys_1548_);
return v_res_1552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(lean_object* v_x_1553_, size_t v_x_1554_, lean_object* v_x_1555_){
_start:
{
if (lean_obj_tag(v_x_1553_) == 0)
{
lean_object* v_es_1556_; lean_object* v___x_1557_; size_t v___x_1558_; size_t v___x_1559_; lean_object* v_j_1560_; lean_object* v___x_1561_; 
v_es_1556_ = lean_ctor_get(v_x_1553_, 0);
v___x_1557_ = lean_box(2);
v___x_1558_ = ((size_t)31ULL);
v___x_1559_ = lean_usize_land(v_x_1554_, v___x_1558_);
v_j_1560_ = lean_usize_to_nat(v___x_1559_);
v___x_1561_ = lean_array_get_borrowed(v___x_1557_, v_es_1556_, v_j_1560_);
lean_dec(v_j_1560_);
switch(lean_obj_tag(v___x_1561_))
{
case 0:
{
lean_object* v_key_1562_; lean_object* v_val_1563_; uint8_t v___x_1564_; 
v_key_1562_ = lean_ctor_get(v___x_1561_, 0);
v_val_1563_ = lean_ctor_get(v___x_1561_, 1);
v___x_1564_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1555_, v_key_1562_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_box(0);
return v___x_1565_;
}
else
{
lean_object* v___x_1566_; 
lean_inc(v_val_1563_);
v___x_1566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1566_, 0, v_val_1563_);
return v___x_1566_;
}
}
case 1:
{
lean_object* v_node_1567_; size_t v___x_1568_; size_t v___x_1569_; 
v_node_1567_ = lean_ctor_get(v___x_1561_, 0);
v___x_1568_ = ((size_t)5ULL);
v___x_1569_ = lean_usize_shift_right(v_x_1554_, v___x_1568_);
v_x_1553_ = v_node_1567_;
v_x_1554_ = v___x_1569_;
goto _start;
}
default: 
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_box(0);
return v___x_1571_;
}
}
}
else
{
lean_object* v_ks_1572_; lean_object* v_vs_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v_ks_1572_ = lean_ctor_get(v_x_1553_, 0);
v_vs_1573_ = lean_ctor_get(v_x_1553_, 1);
v___x_1574_ = lean_unsigned_to_nat(0u);
v___x_1575_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_ks_1572_, v_vs_1573_, v___x_1574_, v_x_1555_);
return v___x_1575_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg___boxed(lean_object* v_x_1576_, lean_object* v_x_1577_, lean_object* v_x_1578_){
_start:
{
size_t v_x_12533__boxed_1579_; lean_object* v_res_1580_; 
v_x_12533__boxed_1579_ = lean_unbox_usize(v_x_1577_);
lean_dec(v_x_1577_);
v_res_1580_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1576_, v_x_12533__boxed_1579_, v_x_1578_);
lean_dec_ref(v_x_1578_);
lean_dec_ref(v_x_1576_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(lean_object* v_x_1581_, lean_object* v_x_1582_){
_start:
{
uint64_t v_configKey_1583_; lean_object* v_expr_1584_; lean_object* v_nargs_x3f_1585_; uint64_t v___x_1586_; uint64_t v___y_1588_; 
v_configKey_1583_ = lean_ctor_get_uint64(v_x_1582_, sizeof(void*)*2);
v_expr_1584_ = lean_ctor_get(v_x_1582_, 0);
v_nargs_x3f_1585_ = lean_ctor_get(v_x_1582_, 1);
v___x_1586_ = l_Lean_Expr_hash(v_expr_1584_);
if (lean_obj_tag(v_nargs_x3f_1585_) == 0)
{
uint64_t v___x_1593_; 
v___x_1593_ = 11ULL;
v___y_1588_ = v___x_1593_;
goto v___jp_1587_;
}
else
{
lean_object* v_val_1594_; uint64_t v___x_1595_; uint64_t v___x_1596_; uint64_t v___x_1597_; 
v_val_1594_ = lean_ctor_get(v_nargs_x3f_1585_, 0);
v___x_1595_ = lean_uint64_of_nat(v_val_1594_);
v___x_1596_ = 13ULL;
v___x_1597_ = lean_uint64_mix_hash(v___x_1595_, v___x_1596_);
v___y_1588_ = v___x_1597_;
goto v___jp_1587_;
}
v___jp_1587_:
{
uint64_t v___x_1589_; uint64_t v___x_1590_; size_t v___x_1591_; lean_object* v___x_1592_; 
v___x_1589_ = lean_uint64_mix_hash(v___x_1586_, v___y_1588_);
v___x_1590_ = lean_uint64_mix_hash(v_configKey_1583_, v___x_1589_);
v___x_1591_ = lean_uint64_to_usize(v___x_1590_);
v___x_1592_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1581_, v___x_1591_, v_x_1582_);
return v___x_1592_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg___boxed(lean_object* v_x_1598_, lean_object* v_x_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1598_, v_x_1599_);
lean_dec_ref(v_x_1599_);
lean_dec_ref(v_x_1598_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(lean_object* v_x_1601_, lean_object* v_x_1602_, lean_object* v_x_1603_, lean_object* v_x_1604_){
_start:
{
lean_object* v_ks_1605_; lean_object* v_vs_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1630_; 
v_ks_1605_ = lean_ctor_get(v_x_1601_, 0);
v_vs_1606_ = lean_ctor_get(v_x_1601_, 1);
v_isSharedCheck_1630_ = !lean_is_exclusive(v_x_1601_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1608_ = v_x_1601_;
v_isShared_1609_ = v_isSharedCheck_1630_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_vs_1606_);
lean_inc(v_ks_1605_);
lean_dec(v_x_1601_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1630_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; uint8_t v___x_1611_; 
v___x_1610_ = lean_array_get_size(v_ks_1605_);
v___x_1611_ = lean_nat_dec_lt(v_x_1602_, v___x_1610_);
if (v___x_1611_ == 0)
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
lean_dec(v_x_1602_);
v___x_1612_ = lean_array_push(v_ks_1605_, v_x_1603_);
v___x_1613_ = lean_array_push(v_vs_1606_, v_x_1604_);
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 1, v___x_1613_);
lean_ctor_set(v___x_1608_, 0, v___x_1612_);
v___x_1615_ = v___x_1608_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1612_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
else
{
lean_object* v_k_x27_1617_; uint8_t v___x_1618_; 
v_k_x27_1617_ = lean_array_fget_borrowed(v_ks_1605_, v_x_1602_);
v___x_1618_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1603_, v_k_x27_1617_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1620_; 
if (v_isShared_1609_ == 0)
{
v___x_1620_ = v___x_1608_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_ks_1605_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_vs_1606_);
v___x_1620_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1621_ = lean_unsigned_to_nat(1u);
v___x_1622_ = lean_nat_add(v_x_1602_, v___x_1621_);
lean_dec(v_x_1602_);
v_x_1601_ = v___x_1620_;
v_x_1602_ = v___x_1622_;
goto _start;
}
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1628_; 
v___x_1625_ = lean_array_fset(v_ks_1605_, v_x_1602_, v_x_1603_);
v___x_1626_ = lean_array_fset(v_vs_1606_, v_x_1602_, v_x_1604_);
lean_dec(v_x_1602_);
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 1, v___x_1626_);
lean_ctor_set(v___x_1608_, 0, v___x_1625_);
v___x_1628_ = v___x_1608_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1625_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(lean_object* v_n_1631_, lean_object* v_k_1632_, lean_object* v_v_1633_){
_start:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_n_1631_, v___x_1634_, v_k_1632_, v_v_1633_);
return v___x_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(lean_object* v_x_1636_, size_t v_x_1637_, size_t v_x_1638_, lean_object* v_x_1639_, lean_object* v_x_1640_){
_start:
{
if (lean_obj_tag(v_x_1636_) == 0)
{
lean_object* v_es_1641_; size_t v___x_1642_; size_t v___x_1643_; lean_object* v_j_1644_; lean_object* v___x_1645_; uint8_t v___x_1646_; 
v_es_1641_ = lean_ctor_get(v_x_1636_, 0);
v___x_1642_ = ((size_t)31ULL);
v___x_1643_ = lean_usize_land(v_x_1637_, v___x_1642_);
v_j_1644_ = lean_usize_to_nat(v___x_1643_);
v___x_1645_ = lean_array_get_size(v_es_1641_);
v___x_1646_ = lean_nat_dec_lt(v_j_1644_, v___x_1645_);
if (v___x_1646_ == 0)
{
lean_dec(v_j_1644_);
lean_dec(v_x_1640_);
lean_dec_ref(v_x_1639_);
return v_x_1636_;
}
else
{
lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1685_; 
lean_inc_ref(v_es_1641_);
v_isSharedCheck_1685_ = !lean_is_exclusive(v_x_1636_);
if (v_isSharedCheck_1685_ == 0)
{
lean_object* v_unused_1686_; 
v_unused_1686_ = lean_ctor_get(v_x_1636_, 0);
lean_dec(v_unused_1686_);
v___x_1648_ = v_x_1636_;
v_isShared_1649_ = v_isSharedCheck_1685_;
goto v_resetjp_1647_;
}
else
{
lean_dec(v_x_1636_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1685_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v_v_1650_; lean_object* v___x_1651_; lean_object* v_xs_x27_1652_; lean_object* v___y_1654_; 
v_v_1650_ = lean_array_fget(v_es_1641_, v_j_1644_);
v___x_1651_ = lean_box(0);
v_xs_x27_1652_ = lean_array_fset(v_es_1641_, v_j_1644_, v___x_1651_);
switch(lean_obj_tag(v_v_1650_))
{
case 0:
{
lean_object* v_key_1659_; lean_object* v_val_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1670_; 
v_key_1659_ = lean_ctor_get(v_v_1650_, 0);
v_val_1660_ = lean_ctor_get(v_v_1650_, 1);
v_isSharedCheck_1670_ = !lean_is_exclusive(v_v_1650_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1662_ = v_v_1650_;
v_isShared_1663_ = v_isSharedCheck_1670_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_val_1660_);
lean_inc(v_key_1659_);
lean_dec(v_v_1650_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1670_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
uint8_t v___x_1664_; 
v___x_1664_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1639_, v_key_1659_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
lean_del_object(v___x_1662_);
v___x_1665_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1659_, v_val_1660_, v_x_1639_, v_x_1640_);
v___x_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
v___y_1654_ = v___x_1666_;
goto v___jp_1653_;
}
else
{
lean_object* v___x_1668_; 
lean_dec(v_val_1660_);
lean_dec(v_key_1659_);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 1, v_x_1640_);
lean_ctor_set(v___x_1662_, 0, v_x_1639_);
v___x_1668_ = v___x_1662_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v_x_1639_);
lean_ctor_set(v_reuseFailAlloc_1669_, 1, v_x_1640_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
v___y_1654_ = v___x_1668_;
goto v___jp_1653_;
}
}
}
}
case 1:
{
lean_object* v_node_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1683_; 
v_node_1671_ = lean_ctor_get(v_v_1650_, 0);
v_isSharedCheck_1683_ = !lean_is_exclusive(v_v_1650_);
if (v_isSharedCheck_1683_ == 0)
{
v___x_1673_ = v_v_1650_;
v_isShared_1674_ = v_isSharedCheck_1683_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_node_1671_);
lean_dec(v_v_1650_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1683_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
size_t v___x_1675_; size_t v___x_1676_; size_t v___x_1677_; size_t v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1681_; 
v___x_1675_ = ((size_t)5ULL);
v___x_1676_ = lean_usize_shift_right(v_x_1637_, v___x_1675_);
v___x_1677_ = ((size_t)1ULL);
v___x_1678_ = lean_usize_add(v_x_1638_, v___x_1677_);
v___x_1679_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_node_1671_, v___x_1676_, v___x_1678_, v_x_1639_, v_x_1640_);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v___x_1679_);
v___x_1681_ = v___x_1673_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v___x_1679_);
v___x_1681_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
v___y_1654_ = v___x_1681_;
goto v___jp_1653_;
}
}
}
default: 
{
lean_object* v___x_1684_; 
v___x_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1684_, 0, v_x_1639_);
lean_ctor_set(v___x_1684_, 1, v_x_1640_);
v___y_1654_ = v___x_1684_;
goto v___jp_1653_;
}
}
v___jp_1653_:
{
lean_object* v___x_1655_; lean_object* v___x_1657_; 
v___x_1655_ = lean_array_fset(v_xs_x27_1652_, v_j_1644_, v___y_1654_);
lean_dec(v_j_1644_);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 0, v___x_1655_);
v___x_1657_ = v___x_1648_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
return v___x_1657_;
}
}
}
}
}
else
{
lean_object* v_ks_1687_; lean_object* v_vs_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1706_; 
v_ks_1687_ = lean_ctor_get(v_x_1636_, 0);
v_vs_1688_ = lean_ctor_get(v_x_1636_, 1);
v_isSharedCheck_1706_ = !lean_is_exclusive(v_x_1636_);
if (v_isSharedCheck_1706_ == 0)
{
v___x_1690_ = v_x_1636_;
v_isShared_1691_ = v_isSharedCheck_1706_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_vs_1688_);
lean_inc(v_ks_1687_);
lean_dec(v_x_1636_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1706_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1693_; 
if (v_isShared_1691_ == 0)
{
v___x_1693_ = v___x_1690_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_ks_1687_);
lean_ctor_set(v_reuseFailAlloc_1705_, 1, v_vs_1688_);
v___x_1693_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v_newNode_1694_; size_t v___x_1695_; uint8_t v___x_1696_; 
v_newNode_1694_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v___x_1693_, v_x_1639_, v_x_1640_);
v___x_1695_ = ((size_t)7ULL);
v___x_1696_ = lean_usize_dec_le(v___x_1695_, v_x_1638_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; lean_object* v___x_1698_; uint8_t v___x_1699_; 
v___x_1697_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1694_);
v___x_1698_ = lean_unsigned_to_nat(4u);
v___x_1699_ = lean_nat_dec_lt(v___x_1697_, v___x_1698_);
lean_dec(v___x_1697_);
if (v___x_1699_ == 0)
{
lean_object* v_ks_1700_; lean_object* v_vs_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v_ks_1700_ = lean_ctor_get(v_newNode_1694_, 0);
lean_inc_ref(v_ks_1700_);
v_vs_1701_ = lean_ctor_get(v_newNode_1694_, 1);
lean_inc_ref(v_vs_1701_);
lean_dec_ref(v_newNode_1694_);
v___x_1702_ = lean_unsigned_to_nat(0u);
v___x_1703_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1704_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_x_1638_, v_ks_1700_, v_vs_1701_, v___x_1702_, v___x_1703_);
lean_dec_ref(v_vs_1701_);
lean_dec_ref(v_ks_1700_);
return v___x_1704_;
}
else
{
return v_newNode_1694_;
}
}
else
{
return v_newNode_1694_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(size_t v_depth_1707_, lean_object* v_keys_1708_, lean_object* v_vals_1709_, lean_object* v_i_1710_, lean_object* v_entries_1711_){
_start:
{
lean_object* v___x_1712_; uint8_t v___x_1713_; 
v___x_1712_ = lean_array_get_size(v_keys_1708_);
v___x_1713_ = lean_nat_dec_lt(v_i_1710_, v___x_1712_);
if (v___x_1713_ == 0)
{
lean_dec(v_i_1710_);
return v_entries_1711_;
}
else
{
lean_object* v_k_1714_; uint64_t v_configKey_1715_; lean_object* v_expr_1716_; lean_object* v_nargs_x3f_1717_; lean_object* v_v_1718_; uint64_t v___x_1719_; uint64_t v___y_1721_; 
v_k_1714_ = lean_array_fget_borrowed(v_keys_1708_, v_i_1710_);
v_configKey_1715_ = lean_ctor_get_uint64(v_k_1714_, sizeof(void*)*2);
v_expr_1716_ = lean_ctor_get(v_k_1714_, 0);
v_nargs_x3f_1717_ = lean_ctor_get(v_k_1714_, 1);
v_v_1718_ = lean_array_fget_borrowed(v_vals_1709_, v_i_1710_);
v___x_1719_ = l_Lean_Expr_hash(v_expr_1716_);
if (lean_obj_tag(v_nargs_x3f_1717_) == 0)
{
uint64_t v___x_1734_; 
v___x_1734_ = 11ULL;
v___y_1721_ = v___x_1734_;
goto v___jp_1720_;
}
else
{
lean_object* v_val_1735_; uint64_t v___x_1736_; uint64_t v___x_1737_; uint64_t v___x_1738_; 
v_val_1735_ = lean_ctor_get(v_nargs_x3f_1717_, 0);
v___x_1736_ = lean_uint64_of_nat(v_val_1735_);
v___x_1737_ = 13ULL;
v___x_1738_ = lean_uint64_mix_hash(v___x_1736_, v___x_1737_);
v___y_1721_ = v___x_1738_;
goto v___jp_1720_;
}
v___jp_1720_:
{
uint64_t v___x_1722_; uint64_t v___x_1723_; size_t v_h_1724_; size_t v___x_1725_; lean_object* v___x_1726_; size_t v___x_1727_; size_t v___x_1728_; size_t v___x_1729_; size_t v_h_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1722_ = lean_uint64_mix_hash(v___x_1719_, v___y_1721_);
v___x_1723_ = lean_uint64_mix_hash(v_configKey_1715_, v___x_1722_);
v_h_1724_ = lean_uint64_to_usize(v___x_1723_);
v___x_1725_ = ((size_t)5ULL);
v___x_1726_ = lean_unsigned_to_nat(1u);
v___x_1727_ = ((size_t)1ULL);
v___x_1728_ = lean_usize_sub(v_depth_1707_, v___x_1727_);
v___x_1729_ = lean_usize_mul(v___x_1725_, v___x_1728_);
v_h_1730_ = lean_usize_shift_right(v_h_1724_, v___x_1729_);
v___x_1731_ = lean_nat_add(v_i_1710_, v___x_1726_);
lean_dec(v_i_1710_);
lean_inc(v_v_1718_);
lean_inc(v_k_1714_);
v___x_1732_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_entries_1711_, v_h_1730_, v_depth_1707_, v_k_1714_, v_v_1718_);
v_i_1710_ = v___x_1731_;
v_entries_1711_ = v___x_1732_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_depth_1739_, lean_object* v_keys_1740_, lean_object* v_vals_1741_, lean_object* v_i_1742_, lean_object* v_entries_1743_){
_start:
{
size_t v_depth_boxed_1744_; lean_object* v_res_1745_; 
v_depth_boxed_1744_ = lean_unbox_usize(v_depth_1739_);
lean_dec(v_depth_1739_);
v_res_1745_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_boxed_1744_, v_keys_1740_, v_vals_1741_, v_i_1742_, v_entries_1743_);
lean_dec_ref(v_vals_1741_);
lean_dec_ref(v_keys_1740_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg___boxed(lean_object* v_x_1746_, lean_object* v_x_1747_, lean_object* v_x_1748_, lean_object* v_x_1749_, lean_object* v_x_1750_){
_start:
{
size_t v_x_12703__boxed_1751_; size_t v_x_12704__boxed_1752_; lean_object* v_res_1753_; 
v_x_12703__boxed_1751_ = lean_unbox_usize(v_x_1747_);
lean_dec(v_x_1747_);
v_x_12704__boxed_1752_ = lean_unbox_usize(v_x_1748_);
lean_dec(v_x_1748_);
v_res_1753_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1746_, v_x_12703__boxed_1751_, v_x_12704__boxed_1752_, v_x_1749_, v_x_1750_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(lean_object* v_x_1754_, lean_object* v_x_1755_, lean_object* v_x_1756_){
_start:
{
uint64_t v_configKey_1757_; lean_object* v_expr_1758_; lean_object* v_nargs_x3f_1759_; uint64_t v___x_1760_; uint64_t v___y_1762_; 
v_configKey_1757_ = lean_ctor_get_uint64(v_x_1755_, sizeof(void*)*2);
v_expr_1758_ = lean_ctor_get(v_x_1755_, 0);
v_nargs_x3f_1759_ = lean_ctor_get(v_x_1755_, 1);
v___x_1760_ = l_Lean_Expr_hash(v_expr_1758_);
if (lean_obj_tag(v_nargs_x3f_1759_) == 0)
{
uint64_t v___x_1768_; 
v___x_1768_ = 11ULL;
v___y_1762_ = v___x_1768_;
goto v___jp_1761_;
}
else
{
lean_object* v_val_1769_; uint64_t v___x_1770_; uint64_t v___x_1771_; uint64_t v___x_1772_; 
v_val_1769_ = lean_ctor_get(v_nargs_x3f_1759_, 0);
v___x_1770_ = lean_uint64_of_nat(v_val_1769_);
v___x_1771_ = 13ULL;
v___x_1772_ = lean_uint64_mix_hash(v___x_1770_, v___x_1771_);
v___y_1762_ = v___x_1772_;
goto v___jp_1761_;
}
v___jp_1761_:
{
uint64_t v___x_1763_; uint64_t v___x_1764_; size_t v___x_1765_; size_t v___x_1766_; lean_object* v___x_1767_; 
v___x_1763_ = lean_uint64_mix_hash(v___x_1760_, v___y_1762_);
v___x_1764_ = lean_uint64_mix_hash(v_configKey_1757_, v___x_1763_);
v___x_1765_ = lean_uint64_to_usize(v___x_1764_);
v___x_1766_ = ((size_t)1ULL);
v___x_1767_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1754_, v___x_1765_, v___x_1766_, v_x_1755_, v_x_1756_);
return v___x_1767_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(lean_object* v_x_1773_){
_start:
{
if (lean_obj_tag(v_x_1773_) == 0)
{
uint8_t v___x_1774_; 
v___x_1774_ = 0;
return v___x_1774_;
}
else
{
lean_object* v_head_1775_; lean_object* v_tail_1776_; uint8_t v___x_1777_; 
v_head_1775_ = lean_ctor_get(v_x_1773_, 0);
v_tail_1776_ = lean_ctor_get(v_x_1773_, 1);
v___x_1777_ = l_Lean_Level_hasMVar(v_head_1775_);
if (v___x_1777_ == 0)
{
v_x_1773_ = v_tail_1776_;
goto _start;
}
else
{
return v___x_1777_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8___boxed(lean_object* v_x_1779_){
_start:
{
uint8_t v_res_1780_; lean_object* v_r_1781_; 
v_res_1780_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_x_1779_);
lean_dec(v_x_1779_);
v_r_1781_ = lean_box(v_res_1780_);
return v_r_1781_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(lean_object* v_fn_1784_, lean_object* v_maxArgs_x3f_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_){
_start:
{
lean_object* v___f_1791_; lean_object* v___f_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___f_1791_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0));
lean_inc_n(v_maxArgs_x3f_1785_, 2);
lean_inc_ref_n(v_fn_1784_, 2);
v___f_1792_ = lean_alloc_closure((void*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed), 8, 3);
lean_closure_set(v___f_1792_, 0, v_fn_1784_);
lean_closure_set(v___f_1792_, 1, v_maxArgs_x3f_1785_);
lean_closure_set(v___f_1792_, 2, v___f_1791_);
v___x_1793_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_49_));
v___x_1794_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_24_;
v___x_1795_ = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_1784_, v_maxArgs_x3f_1785_, v_a_1786_);
if (lean_obj_tag(v___x_1795_) == 0)
{
lean_object* v_a_1796_; lean_object* v___x_1798_; uint8_t v_isShared_1799_; uint8_t v_isSharedCheck_1859_; 
v_a_1796_ = lean_ctor_get(v___x_1795_, 0);
v_isSharedCheck_1859_ = !lean_is_exclusive(v___x_1795_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1798_ = v___x_1795_;
v_isShared_1799_ = v_isSharedCheck_1859_;
goto v_resetjp_1797_;
}
else
{
lean_inc(v_a_1796_);
lean_dec(v___x_1795_);
v___x_1798_ = lean_box(0);
v_isShared_1799_ = v_isSharedCheck_1859_;
goto v_resetjp_1797_;
}
v_resetjp_1797_:
{
lean_object* v_finfo_1801_; lean_object* v___y_1802_; lean_object* v___x_1837_; lean_object* v_cache_1838_; lean_object* v_funInfo_1839_; lean_object* v___x_1840_; 
v___x_1837_ = lean_st_ref_get(v_a_1787_);
v_cache_1838_ = lean_ctor_get(v___x_1837_, 1);
lean_inc_ref(v_cache_1838_);
lean_dec(v___x_1837_);
v_funInfo_1839_ = lean_ctor_get(v_cache_1838_, 1);
lean_inc_ref(v_funInfo_1839_);
lean_dec_ref(v_cache_1838_);
v___x_1840_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_funInfo_1839_, v_a_1796_);
lean_dec_ref(v_funInfo_1839_);
if (lean_obj_tag(v___x_1840_) == 0)
{
if (lean_obj_tag(v_fn_1784_) == 4)
{
lean_object* v_declName_1841_; lean_object* v_us_1842_; uint8_t v___x_1843_; 
v_declName_1841_ = lean_ctor_get(v_fn_1784_, 0);
v_us_1842_ = lean_ctor_get(v_fn_1784_, 1);
v___x_1843_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_us_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_inc(v_us_1842_);
lean_inc_n(v_declName_1841_, 2);
lean_dec_ref_known(v_fn_1784_, 2);
v___x_1844_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1844_, 0, v_declName_1841_);
lean_ctor_set(v___x_1844_, 1, v_us_1842_);
lean_ctor_set(v___x_1844_, 2, v_maxArgs_x3f_1785_);
v___x_1845_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v___x_1793_, v___x_1794_, v_declName_1841_, v___x_1844_, v___f_1792_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
if (lean_obj_tag(v___x_1845_) == 0)
{
lean_object* v_a_1846_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
v_finfo_1801_ = v_a_1846_;
v___y_1802_ = v_a_1787_;
goto v___jp_1800_;
}
else
{
lean_del_object(v___x_1798_);
lean_dec(v_a_1796_);
return v___x_1845_;
}
}
else
{
lean_object* v___x_1847_; 
lean_dec_ref(v___f_1792_);
lean_inc_ref(v_a_1786_);
v___x_1847_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1784_, v_maxArgs_x3f_1785_, v___f_1791_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
if (lean_obj_tag(v___x_1847_) == 0)
{
lean_object* v_a_1848_; 
v_a_1848_ = lean_ctor_get(v___x_1847_, 0);
lean_inc(v_a_1848_);
lean_dec_ref_known(v___x_1847_, 1);
v_finfo_1801_ = v_a_1848_;
v___y_1802_ = v_a_1787_;
goto v___jp_1800_;
}
else
{
lean_del_object(v___x_1798_);
lean_dec(v_a_1796_);
return v___x_1847_;
}
}
}
else
{
lean_object* v___x_1849_; 
lean_dec_ref(v___f_1792_);
lean_inc_ref(v_a_1786_);
v___x_1849_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1784_, v_maxArgs_x3f_1785_, v___f_1791_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
if (lean_obj_tag(v___x_1849_) == 0)
{
lean_object* v_a_1850_; 
v_a_1850_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_a_1850_);
lean_dec_ref_known(v___x_1849_, 1);
v_finfo_1801_ = v_a_1850_;
v___y_1802_ = v_a_1787_;
goto v___jp_1800_;
}
else
{
lean_del_object(v___x_1798_);
lean_dec(v_a_1796_);
return v___x_1849_;
}
}
}
else
{
lean_object* v_val_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1858_; 
lean_del_object(v___x_1798_);
lean_dec(v_a_1796_);
lean_dec_ref(v___f_1792_);
lean_dec(v_maxArgs_x3f_1785_);
lean_dec_ref(v_fn_1784_);
v_val_1851_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1853_ = v___x_1840_;
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_val_1851_);
lean_dec(v___x_1840_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1856_; 
if (v_isShared_1854_ == 0)
{
lean_ctor_set_tag(v___x_1853_, 0);
v___x_1856_ = v___x_1853_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_val_1851_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
v___jp_1800_:
{
lean_object* v___x_1803_; lean_object* v_cache_1804_; lean_object* v_mctx_1805_; lean_object* v_zetaDeltaFVarIds_1806_; lean_object* v_postponed_1807_; lean_object* v_diag_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1836_; 
v___x_1803_ = lean_st_ref_take(v___y_1802_);
v_cache_1804_ = lean_ctor_get(v___x_1803_, 1);
v_mctx_1805_ = lean_ctor_get(v___x_1803_, 0);
v_zetaDeltaFVarIds_1806_ = lean_ctor_get(v___x_1803_, 2);
v_postponed_1807_ = lean_ctor_get(v___x_1803_, 3);
v_diag_1808_ = lean_ctor_get(v___x_1803_, 4);
v_isSharedCheck_1836_ = !lean_is_exclusive(v___x_1803_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1810_ = v___x_1803_;
v_isShared_1811_ = v_isSharedCheck_1836_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_diag_1808_);
lean_inc(v_postponed_1807_);
lean_inc(v_zetaDeltaFVarIds_1806_);
lean_inc(v_cache_1804_);
lean_inc(v_mctx_1805_);
lean_dec(v___x_1803_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1836_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v_inferType_1812_; lean_object* v_funInfo_1813_; lean_object* v_synthInstance_1814_; lean_object* v_whnf_1815_; lean_object* v_defEqTrans_1816_; lean_object* v_defEqPerm_1817_; lean_object* v_unfold_1818_; lean_object* v_noIota_1819_; lean_object* v_noSmartUnfolding_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1835_; 
v_inferType_1812_ = lean_ctor_get(v_cache_1804_, 0);
v_funInfo_1813_ = lean_ctor_get(v_cache_1804_, 1);
v_synthInstance_1814_ = lean_ctor_get(v_cache_1804_, 2);
v_whnf_1815_ = lean_ctor_get(v_cache_1804_, 3);
v_defEqTrans_1816_ = lean_ctor_get(v_cache_1804_, 4);
v_defEqPerm_1817_ = lean_ctor_get(v_cache_1804_, 5);
v_unfold_1818_ = lean_ctor_get(v_cache_1804_, 6);
v_noIota_1819_ = lean_ctor_get(v_cache_1804_, 7);
v_noSmartUnfolding_1820_ = lean_ctor_get(v_cache_1804_, 8);
v_isSharedCheck_1835_ = !lean_is_exclusive(v_cache_1804_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1822_ = v_cache_1804_;
v_isShared_1823_ = v_isSharedCheck_1835_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_noSmartUnfolding_1820_);
lean_inc(v_noIota_1819_);
lean_inc(v_unfold_1818_);
lean_inc(v_defEqPerm_1817_);
lean_inc(v_defEqTrans_1816_);
lean_inc(v_whnf_1815_);
lean_inc(v_synthInstance_1814_);
lean_inc(v_funInfo_1813_);
lean_inc(v_inferType_1812_);
lean_dec(v_cache_1804_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1835_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1824_; lean_object* v___x_1826_; 
lean_inc_ref(v_finfo_1801_);
v___x_1824_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_funInfo_1813_, v_a_1796_, v_finfo_1801_);
if (v_isShared_1823_ == 0)
{
lean_ctor_set(v___x_1822_, 1, v___x_1824_);
v___x_1826_ = v___x_1822_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_inferType_1812_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v___x_1824_);
lean_ctor_set(v_reuseFailAlloc_1834_, 2, v_synthInstance_1814_);
lean_ctor_set(v_reuseFailAlloc_1834_, 3, v_whnf_1815_);
lean_ctor_set(v_reuseFailAlloc_1834_, 4, v_defEqTrans_1816_);
lean_ctor_set(v_reuseFailAlloc_1834_, 5, v_defEqPerm_1817_);
lean_ctor_set(v_reuseFailAlloc_1834_, 6, v_unfold_1818_);
lean_ctor_set(v_reuseFailAlloc_1834_, 7, v_noIota_1819_);
lean_ctor_set(v_reuseFailAlloc_1834_, 8, v_noSmartUnfolding_1820_);
v___x_1826_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
lean_object* v___x_1828_; 
if (v_isShared_1811_ == 0)
{
lean_ctor_set(v___x_1810_, 1, v___x_1826_);
v___x_1828_ = v___x_1810_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_mctx_1805_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v___x_1826_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_zetaDeltaFVarIds_1806_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v_postponed_1807_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v_diag_1808_);
v___x_1828_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
lean_object* v___x_1829_; lean_object* v___x_1831_; 
v___x_1829_ = lean_st_ref_put(v___y_1802_, v___x_1828_);
if (v_isShared_1799_ == 0)
{
lean_ctor_set(v___x_1798_, 0, v_finfo_1801_);
v___x_1831_ = v___x_1798_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v_finfo_1801_);
v___x_1831_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
return v___x_1831_;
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
lean_object* v_a_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1867_; 
lean_dec_ref(v___f_1792_);
lean_dec(v_maxArgs_x3f_1785_);
lean_dec_ref(v_fn_1784_);
v_a_1860_ = lean_ctor_get(v___x_1795_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1795_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1862_ = v___x_1795_;
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_a_1860_);
lean_dec(v___x_1795_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1865_; 
if (v_isShared_1863_ == 0)
{
v___x_1865_ = v___x_1862_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_a_1860_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___boxed(lean_object* v_fn_1868_, lean_object* v_maxArgs_x3f_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_1868_, v_maxArgs_x3f_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_);
lean_dec(v_a_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_a_1871_);
lean_dec_ref(v_a_1870_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(lean_object* v_upperBound_1876_, lean_object* v_val_1877_, lean_object* v___x_1878_, lean_object* v_fvars_1879_, lean_object* v_next_1880_, lean_object* v_upperBound_1881_, lean_object* v_inst_1882_, lean_object* v_R_1883_, lean_object* v_a_1884_, lean_object* v_b_1885_, lean_object* v_c_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v___x_1892_; 
v___x_1892_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_1876_, v_val_1877_, v___x_1878_, v_fvars_1879_, v_next_1880_, v_upperBound_1881_, v_a_1884_, v_b_1885_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
return v___x_1892_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___boxed(lean_object* v_upperBound_1893_, lean_object* v_val_1894_, lean_object* v___x_1895_, lean_object* v_fvars_1896_, lean_object* v_next_1897_, lean_object* v_upperBound_1898_, lean_object* v_inst_1899_, lean_object* v_R_1900_, lean_object* v_a_1901_, lean_object* v_b_1902_, lean_object* v_c_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(v_upperBound_1893_, v_val_1894_, v___x_1895_, v_fvars_1896_, v_next_1897_, v_upperBound_1898_, v_inst_1899_, v_R_1900_, v_a_1901_, v_b_1902_, v_c_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v_upperBound_1898_);
lean_dec(v_next_1897_);
lean_dec_ref(v_fvars_1896_);
lean_dec_ref(v___x_1895_);
lean_dec_ref(v_val_1894_);
lean_dec(v_upperBound_1893_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(lean_object* v_upperBound_1910_, lean_object* v_fvars_1911_, lean_object* v_inst_1912_, lean_object* v_R_1913_, lean_object* v_a_1914_, lean_object* v_b_1915_, lean_object* v_c_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
lean_object* v___x_1922_; 
v___x_1922_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_1910_, v_fvars_1911_, v_a_1914_, v_b_1915_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___boxed(lean_object* v_upperBound_1923_, lean_object* v_fvars_1924_, lean_object* v_inst_1925_, lean_object* v_R_1926_, lean_object* v_a_1927_, lean_object* v_b_1928_, lean_object* v_c_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(v_upperBound_1923_, v_fvars_1924_, v_inst_1925_, v_R_1926_, v_a_1927_, v_b_1928_, v_c_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec_ref(v_fvars_1924_);
lean_dec(v_upperBound_1923_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6(lean_object* v_00_u03b2_1936_, lean_object* v_x_1937_, lean_object* v_x_1938_, lean_object* v_x_1939_){
_start:
{
lean_object* v___x_1940_; 
v___x_1940_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_x_1937_, v_x_1938_, v_x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(lean_object* v_00_u03b2_1941_, lean_object* v_x_1942_, lean_object* v_x_1943_){
_start:
{
lean_object* v___x_1944_; 
v___x_1944_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1942_, v_x_1943_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___boxed(lean_object* v_00_u03b2_1945_, lean_object* v_x_1946_, lean_object* v_x_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(v_00_u03b2_1945_, v_x_1946_, v_x_1947_);
lean_dec_ref(v_x_1947_);
lean_dec_ref(v_x_1946_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(lean_object* v_00_u03b2_1949_, lean_object* v_msg_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
lean_object* v___x_1956_; 
v___x_1956_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_);
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1957_, lean_object* v_msg_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(v_00_u03b2_1957_, v_msg_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_);
lean_dec(v___y_1962_);
lean_dec_ref(v___y_1961_);
lean_dec(v___y_1960_);
lean_dec_ref(v___y_1959_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(lean_object* v_00_u03b2_1965_, lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_forConst_1968_, lean_object* v_key_1969_, lean_object* v_realize_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_){
_start:
{
lean_object* v___x_1976_; 
v___x_1976_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1966_, v_inst_1967_, v_forConst_1968_, v_key_1969_, v_realize_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_);
return v___x_1976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___boxed(lean_object* v_00_u03b2_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_, lean_object* v_forConst_1980_, lean_object* v_key_1981_, lean_object* v_realize_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v_res_1988_; 
v_res_1988_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(v_00_u03b2_1977_, v_inst_1978_, v_inst_1979_, v_forConst_1980_, v_key_1981_, v_realize_1982_, v_a_1983_, v_a_1984_, v_a_1985_, v_a_1986_);
lean_dec(v_a_1986_);
lean_dec_ref(v_a_1985_);
lean_dec(v_a_1984_);
lean_dec_ref(v_a_1983_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(lean_object* v_00_u03b2_1989_, lean_object* v_x_1990_, size_t v_x_1991_, size_t v_x_1992_, lean_object* v_x_1993_, lean_object* v_x_1994_){
_start:
{
lean_object* v___x_1995_; 
v___x_1995_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1990_, v_x_1991_, v_x_1992_, v_x_1993_, v_x_1994_);
return v___x_1995_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1996_, lean_object* v_x_1997_, lean_object* v_x_1998_, lean_object* v_x_1999_, lean_object* v_x_2000_, lean_object* v_x_2001_){
_start:
{
size_t v_x_13148__boxed_2002_; size_t v_x_13149__boxed_2003_; lean_object* v_res_2004_; 
v_x_13148__boxed_2002_ = lean_unbox_usize(v_x_1998_);
lean_dec(v_x_1998_);
v_x_13149__boxed_2003_ = lean_unbox_usize(v_x_1999_);
lean_dec(v_x_1999_);
v_res_2004_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(v_00_u03b2_1996_, v_x_1997_, v_x_13148__boxed_2002_, v_x_13149__boxed_2003_, v_x_2000_, v_x_2001_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(lean_object* v_00_u03b2_2005_, lean_object* v_x_2006_, size_t v_x_2007_, lean_object* v_x_2008_){
_start:
{
lean_object* v___x_2009_; 
v___x_2009_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_2006_, v_x_2007_, v_x_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___boxed(lean_object* v_00_u03b2_2010_, lean_object* v_x_2011_, lean_object* v_x_2012_, lean_object* v_x_2013_){
_start:
{
size_t v_x_13165__boxed_2014_; lean_object* v_res_2015_; 
v_x_13165__boxed_2014_ = lean_unbox_usize(v_x_2012_);
lean_dec(v_x_2012_);
v_res_2015_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(v_00_u03b2_2010_, v_x_2011_, v_x_13165__boxed_2014_, v_x_2013_);
lean_dec_ref(v_x_2013_);
lean_dec_ref(v_x_2011_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9(lean_object* v_00_u03b2_2016_, lean_object* v_n_2017_, lean_object* v_k_2018_, lean_object* v_v_2019_){
_start:
{
lean_object* v___x_2020_; 
v___x_2020_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v_n_2017_, v_k_2018_, v_v_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(lean_object* v_00_u03b2_2021_, size_t v_depth_2022_, lean_object* v_keys_2023_, lean_object* v_vals_2024_, lean_object* v_heq_2025_, lean_object* v_i_2026_, lean_object* v_entries_2027_){
_start:
{
lean_object* v___x_2028_; 
v___x_2028_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_2022_, v_keys_2023_, v_vals_2024_, v_i_2026_, v_entries_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b2_2029_, lean_object* v_depth_2030_, lean_object* v_keys_2031_, lean_object* v_vals_2032_, lean_object* v_heq_2033_, lean_object* v_i_2034_, lean_object* v_entries_2035_){
_start:
{
size_t v_depth_boxed_2036_; lean_object* v_res_2037_; 
v_depth_boxed_2036_ = lean_unbox_usize(v_depth_2030_);
lean_dec(v_depth_2030_);
v_res_2037_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(v_00_u03b2_2029_, v_depth_boxed_2036_, v_keys_2031_, v_vals_2032_, v_heq_2033_, v_i_2034_, v_entries_2035_);
lean_dec_ref(v_vals_2032_);
lean_dec_ref(v_keys_2031_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(lean_object* v_00_u03b2_2038_, lean_object* v_keys_2039_, lean_object* v_vals_2040_, lean_object* v_heq_2041_, lean_object* v_i_2042_, lean_object* v_k_2043_){
_start:
{
lean_object* v___x_2044_; 
v___x_2044_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_2039_, v_vals_2040_, v_i_2042_, v_k_2043_);
return v___x_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___boxed(lean_object* v_00_u03b2_2045_, lean_object* v_keys_2046_, lean_object* v_vals_2047_, lean_object* v_heq_2048_, lean_object* v_i_2049_, lean_object* v_k_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(v_00_u03b2_2045_, v_keys_2046_, v_vals_2047_, v_heq_2048_, v_i_2049_, v_k_2050_);
lean_dec_ref(v_k_2050_);
lean_dec_ref(v_vals_2047_);
lean_dec_ref(v_keys_2046_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(lean_object* v_00_u03b2_2052_, lean_object* v_x_2053_, lean_object* v_x_2054_){
_start:
{
lean_object* v___x_2055_; 
v___x_2055_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_2053_, v_x_2054_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___boxed(lean_object* v_00_u03b2_2056_, lean_object* v_x_2057_, lean_object* v_x_2058_){
_start:
{
lean_object* v_res_2059_; 
v_res_2059_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(v_00_u03b2_2056_, v_x_2057_, v_x_2058_);
lean_dec_ref(v_x_2058_);
lean_dec_ref(v_x_2057_);
return v_res_2059_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18(lean_object* v_00_u03b2_2060_, lean_object* v_x_2061_, lean_object* v_x_2062_, lean_object* v_x_2063_){
_start:
{
lean_object* v___x_2064_; 
v___x_2064_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v_x_2061_, v_x_2062_, v_x_2063_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14(lean_object* v_00_u03b2_2065_, lean_object* v_x_2066_, lean_object* v_x_2067_, lean_object* v_x_2068_, lean_object* v_x_2069_){
_start:
{
lean_object* v___x_2070_; 
v___x_2070_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_x_2066_, v_x_2067_, v_x_2068_, v_x_2069_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(lean_object* v_00_u03b2_2071_, lean_object* v_x_2072_, size_t v_x_2073_, lean_object* v_x_2074_){
_start:
{
lean_object* v___x_2075_; 
v___x_2075_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_2072_, v_x_2073_, v_x_2074_);
return v___x_2075_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___boxed(lean_object* v_00_u03b2_2076_, lean_object* v_x_2077_, lean_object* v_x_2078_, lean_object* v_x_2079_){
_start:
{
size_t v_x_13208__boxed_2080_; lean_object* v_res_2081_; 
v_x_13208__boxed_2080_ = lean_unbox_usize(v_x_2078_);
lean_dec(v_x_2078_);
v_res_2081_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(v_00_u03b2_2076_, v_x_2077_, v_x_13208__boxed_2080_, v_x_2079_);
lean_dec_ref(v_x_2079_);
lean_dec_ref(v_x_2077_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(lean_object* v_00_u03b2_2082_, lean_object* v_x_2083_, size_t v_x_2084_, size_t v_x_2085_, lean_object* v_x_2086_, lean_object* v_x_2087_){
_start:
{
lean_object* v___x_2088_; 
v___x_2088_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_2083_, v_x_2084_, v_x_2085_, v_x_2086_, v_x_2087_);
return v___x_2088_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___boxed(lean_object* v_00_u03b2_2089_, lean_object* v_x_2090_, lean_object* v_x_2091_, lean_object* v_x_2092_, lean_object* v_x_2093_, lean_object* v_x_2094_){
_start:
{
size_t v_x_13219__boxed_2095_; size_t v_x_13220__boxed_2096_; lean_object* v_res_2097_; 
v_x_13219__boxed_2095_ = lean_unbox_usize(v_x_2091_);
lean_dec(v_x_2091_);
v_x_13220__boxed_2096_ = lean_unbox_usize(v_x_2092_);
lean_dec(v_x_2092_);
v_res_2097_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(v_00_u03b2_2089_, v_x_2090_, v_x_13219__boxed_2095_, v_x_13220__boxed_2096_, v_x_2093_, v_x_2094_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(lean_object* v_00_u03b2_2098_, lean_object* v_keys_2099_, lean_object* v_vals_2100_, lean_object* v_heq_2101_, lean_object* v_i_2102_, lean_object* v_k_2103_){
_start:
{
lean_object* v___x_2104_; 
v___x_2104_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_2099_, v_vals_2100_, v_i_2102_, v_k_2103_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___boxed(lean_object* v_00_u03b2_2105_, lean_object* v_keys_2106_, lean_object* v_vals_2107_, lean_object* v_heq_2108_, lean_object* v_i_2109_, lean_object* v_k_2110_){
_start:
{
lean_object* v_res_2111_; 
v_res_2111_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(v_00_u03b2_2105_, v_keys_2106_, v_vals_2107_, v_heq_2108_, v_i_2109_, v_k_2110_);
lean_dec_ref(v_k_2110_);
lean_dec_ref(v_vals_2107_);
lean_dec_ref(v_keys_2106_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24(lean_object* v_00_u03b2_2112_, lean_object* v_n_2113_, lean_object* v_k_2114_, lean_object* v_v_2115_){
_start:
{
lean_object* v___x_2116_; 
v___x_2116_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v_n_2113_, v_k_2114_, v_v_2115_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(lean_object* v_00_u03b2_2117_, size_t v_depth_2118_, lean_object* v_keys_2119_, lean_object* v_vals_2120_, lean_object* v_heq_2121_, lean_object* v_i_2122_, lean_object* v_entries_2123_){
_start:
{
lean_object* v___x_2124_; 
v___x_2124_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_2118_, v_keys_2119_, v_vals_2120_, v_i_2122_, v_entries_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___boxed(lean_object* v_00_u03b2_2125_, lean_object* v_depth_2126_, lean_object* v_keys_2127_, lean_object* v_vals_2128_, lean_object* v_heq_2129_, lean_object* v_i_2130_, lean_object* v_entries_2131_){
_start:
{
size_t v_depth_boxed_2132_; lean_object* v_res_2133_; 
v_depth_boxed_2132_ = lean_unbox_usize(v_depth_2126_);
lean_dec(v_depth_2126_);
v_res_2133_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(v_00_u03b2_2125_, v_depth_boxed_2132_, v_keys_2127_, v_vals_2128_, v_heq_2129_, v_i_2130_, v_entries_2131_);
lean_dec_ref(v_vals_2128_);
lean_dec_ref(v_keys_2127_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25(lean_object* v_00_u03b2_2134_, lean_object* v_x_2135_, lean_object* v_x_2136_, lean_object* v_x_2137_, lean_object* v_x_2138_){
_start:
{
lean_object* v___x_2139_; 
v___x_2139_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_x_2135_, v_x_2136_, v_x_2137_, v_x_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo(lean_object* v_fn_2140_, lean_object* v_maxArgs_x3f_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v___x_2147_; 
v___x_2147_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_2140_, v_maxArgs_x3f_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_);
return v___x_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object* v_fn_2148_, lean_object* v_maxArgs_x3f_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l_Lean_Meta_getFunInfo(v_fn_2148_, v_maxArgs_x3f_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_);
lean_dec(v_a_2153_);
lean_dec_ref(v_a_2152_);
lean_dec(v_a_2151_);
lean_dec_ref(v_a_2150_);
return v_res_2155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object* v_fn_2156_, lean_object* v_nargs_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2163_, 0, v_nargs_2157_);
v___x_2164_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_2156_, v___x_2163_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_);
return v___x_2164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object* v_fn_2165_, lean_object* v_nargs_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l_Lean_Meta_getFunInfoNArgs(v_fn_2165_, v_nargs_2166_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_);
lean_dec(v_a_2170_);
lean_dec_ref(v_a_2169_);
lean_dec(v_a_2168_);
lean_dec_ref(v_a_2167_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity(lean_object* v_info_2173_){
_start:
{
lean_object* v_paramInfo_2174_; lean_object* v___x_2175_; 
v_paramInfo_2174_ = lean_ctor_get(v_info_2173_, 0);
v___x_2175_ = lean_array_get_size(v_paramInfo_2174_);
return v___x_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity___boxed(lean_object* v_info_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = l_Lean_Meta_FunInfo_getArity(v_info_2176_);
lean_dec_ref(v_info_2176_);
return v_res_2177_;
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
