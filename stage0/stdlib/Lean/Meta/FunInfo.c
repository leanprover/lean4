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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_getFVarLocalDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
lean_object* l_Lean_getOutParamPositions_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
lean_object* lean_find_expr(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_23_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache(lean_object* v_fn_114_, lean_object* v_maxArgs_x3f_115_, lean_object* v_k_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___f_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___f_122_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__0));
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__1));
v___x_124_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_checkFunInfoCache___closed__2));
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey___closed__0));
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey___closed__0));
v___x_127_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_));
v___x_128_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_23_;
lean_inc(v_maxArgs_x3f_115_);
lean_inc_ref(v_fn_114_);
v___x_129_ = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_114_, v_maxArgs_x3f_115_, v_a_117_);
if (lean_ptr_tag(v___x_129_) == 0)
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
if (!lean_is_scalar(v___x_174_))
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
else
{
if (lean_ptr_tag(v_fn_114_) == 4)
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
if (lean_ptr_tag(v___x_179_) == 0)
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
if (lean_ptr_tag(v___x_181_) == 0)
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
if (lean_ptr_tag(v___x_183_) == 0)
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
if (!lean_is_scalar(v_t_212_))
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
case 2:
{
v_t_212_ = v_r_215_;
goto _start;
}
default: LEAN_UNREACHABLE();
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
if (lean_ptr_tag(v___x_406_) == 0)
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
lean_object* v___f_466_; lean_object* v___x_7206__overap_467_; lean_object* v___x_468_; 
v___f_466_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_7206__overap_467_ = lean_panic_fn_borrowed(v___f_466_, v_msg_460_);
lean_inc(v___y_464_);
lean_inc_ref(v___y_463_);
lean_inc(v___y_462_);
lean_inc_ref(v___y_461_);
v___x_468_ = lean_apply_5(v___x_7206__overap_467_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, lean_box(0));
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
if (lean_ptr_tag(v___x_487_) == 0)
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
if (!lean_is_scalar(v___x_568_))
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
else
{
lean_object* v___x_569_; 
v___x_569_ = lean_box(0);
return v___x_569_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(lean_object* v_upperBound_581_, lean_object* v_val_582_, lean_object* v___y_583_, lean_object* v_fvars_584_, lean_object* v_next_585_, lean_object* v_upperBound_586_, lean_object* v_a_587_, lean_object* v_b_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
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
v___x_610_ = lean_array_fget_borrowed(v___y_583_, v_a_587_);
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
if (lean_ptr_tag(v___x_614_) == 0)
{
lean_object* v_a_615_; lean_object* v___x_616_; 
v_a_615_ = lean_ctor_get(v___x_614_, 0);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_614_, 1);
v___x_616_ = lean_whnf(v_a_615_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
if (lean_ptr_tag(v___x_616_) == 0)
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg___boxed(lean_object* v_upperBound_667_, lean_object* v_val_668_, lean_object* v___y_669_, lean_object* v_fvars_670_, lean_object* v_next_671_, lean_object* v_upperBound_672_, lean_object* v_a_673_, lean_object* v_b_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_667_, v_val_668_, v___y_669_, v_fvars_670_, v_next_671_, v_upperBound_672_, v_a_673_, v_b_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_);
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v_upperBound_672_);
lean_dec(v_next_671_);
lean_dec_ref(v_fvars_670_);
lean_dec_ref(v___y_669_);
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
lean_object* v_fst_740_; lean_object* v_snd_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_856_; 
v_fst_740_ = lean_ctor_get(v_b_727_, 0);
v_snd_741_ = lean_ctor_get(v_b_727_, 1);
v_isSharedCheck_856_ = !lean_is_exclusive(v_b_727_);
if (v_isSharedCheck_856_ == 0)
{
v___x_743_ = v_b_727_;
v_isShared_744_ = v_isSharedCheck_856_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_snd_741_);
lean_inc(v_fst_740_);
lean_dec(v_b_727_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_856_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___f_765_; lean_object* v___f_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v___f_765_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__0));
lean_inc(v_snd_741_);
v___f_766_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_766_, 0, v_snd_741_);
v___x_767_ = lean_array_fget_borrowed(v_fvars_725_, v_a_726_);
v___x_768_ = l_Lean_Meta_getFVarLocalDecl___redArg(v___x_767_, v___y_728_, v___y_730_, v___y_731_);
if (lean_ptr_tag(v___x_768_) == 0)
{
lean_object* v_a_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___y_773_; uint8_t v___y_774_; uint8_t v___y_775_; uint8_t v___y_830_; 
v_a_769_ = lean_ctor_get(v___x_768_, 0);
lean_inc(v_a_769_);
lean_dec_ref_known(v___x_768_, 1);
v___x_770_ = l_Lean_LocalDecl_type(v_a_769_);
lean_inc_ref(v___x_770_);
v___x_771_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_725_, v___x_770_);
if (!lean_is_scalar(v_snd_741_))
{
lean_object* v___x_845_; 
v___x_845_ = lean_find_expr(v___f_766_, v___x_770_);
lean_dec_ref(v___f_766_);
if (!lean_is_scalar(v___x_845_))
{
lean_dec_ref_known(v___x_845_, 1);
v___y_830_ = v___x_738_;
goto v___jp_829_;
}
else
{
uint8_t v___x_846_; 
v___x_846_ = 0;
v___y_830_ = v___x_846_;
goto v___jp_829_;
}
}
else
{
uint8_t v___x_847_; 
lean_dec_ref(v___f_766_);
v___x_847_ = 0;
v___y_830_ = v___x_847_;
goto v___jp_829_;
}
v___jp_772_:
{
lean_object* v___x_776_; lean_object* v___x_777_; 
v___x_776_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_740_, v___x_771_);
lean_inc_ref(v___x_770_);
v___x_777_ = l_Lean_Meta_isProp(v___x_770_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_ptr_tag(v___x_777_) == 0)
{
lean_object* v_a_778_; uint8_t v___x_779_; lean_object* v___x_780_; 
v_a_778_ = lean_ctor_get(v___x_777_, 0);
lean_inc(v_a_778_);
lean_dec_ref_known(v___x_777_, 1);
v___x_779_ = 0;
lean_inc_ref(v___x_770_);
v___x_780_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__0___redArg(v___x_770_, v___f_765_, v___x_779_, v___x_779_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_ptr_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; uint8_t v___x_782_; lean_object* v___x_783_; uint8_t v___x_784_; uint8_t v___x_785_; lean_object* v___x_786_; 
v_a_781_ = lean_ctor_get(v___x_780_, 0);
lean_inc(v_a_781_);
lean_dec_ref_known(v___x_780_, 1);
v___x_782_ = l_Lean_LocalDecl_binderInfo(v_a_769_);
lean_dec(v_a_769_);
v___x_783_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v___x_783_, 0, v___x_771_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1, v___x_782_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1 + 1, v___x_779_);
v___x_784_ = lean_unbox(v_a_778_);
lean_dec(v_a_778_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1 + 2, v___x_784_);
v___x_785_ = lean_unbox(v_a_781_);
lean_dec(v_a_781_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1 + 3, v___x_785_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1 + 4, v___y_775_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1 + 5, v___x_779_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1 + 6, v___y_774_);
v___x_786_ = lean_array_push(v___x_776_, v___x_783_);
if (v___y_775_ == 0)
{
lean_object* v___x_787_; 
lean_dec(v___y_773_);
lean_dec_ref(v___x_770_);
lean_del_object(v___x_743_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_786_);
lean_ctor_set(v___x_787_, 1, v_snd_741_);
v_a_734_ = v___x_787_;
goto v___jp_733_;
}
else
{
if (lean_obj_tag(v___y_773_) == 1)
{
lean_object* v_val_788_; lean_object* v___x_789_; lean_object* v_env_790_; lean_object* v___x_791_; 
v_val_788_ = lean_ctor_get(v___y_773_, 0);
lean_inc(v_val_788_);
lean_dec_ref_known(v___y_773_, 1);
v___x_789_ = lean_st_ref_get(v___y_731_);
v_env_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc_ref(v_env_790_);
lean_dec(v___x_789_);
v___x_791_ = l_Lean_getOutParamPositions_x3f(v_env_790_, v_val_788_);
lean_dec(v_val_788_);
lean_dec_ref(v_env_790_);
if (lean_obj_tag(v___x_791_) == 1)
{
lean_object* v_val_792_; lean_object* v___x_793_; lean_object* v___x_794_; uint8_t v___x_795_; 
v_val_792_ = lean_ctor_get(v___x_791_, 0);
lean_inc(v_val_792_);
lean_dec_ref_known(v___x_791_, 1);
v___x_793_ = lean_array_get_size(v_val_792_);
v___x_794_ = lean_unsigned_to_nat(0u);
v___x_795_ = lean_nat_dec_eq(v___x_793_, v___x_794_);
if (v___x_795_ == 0)
{
uint8_t v___x_796_; 
v___x_796_ = l_Lean_Expr_isApp(v___x_770_);
if (v___x_796_ == 0)
{
lean_object* v___x_797_; 
lean_dec_ref(v___x_770_);
v___x_797_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__1));
v___y_746_ = v___x_786_;
v___y_747_ = v_val_792_;
v___y_748_ = v___x_797_;
goto v___jp_745_;
}
else
{
lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_798_ = l_Lean_Expr_getAppNumArgs(v___x_770_);
v___x_799_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_798_, v___x_770_);
lean_dec_ref(v___x_770_);
lean_dec(v___x_798_);
v___y_746_ = v___x_786_;
v___y_747_ = v_val_792_;
v___y_748_ = v___x_799_;
goto v___jp_745_;
}
}
else
{
lean_object* v___x_800_; 
lean_dec(v_val_792_);
lean_dec_ref(v___x_770_);
lean_del_object(v___x_743_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_786_);
lean_ctor_set(v___x_800_, 1, v_snd_741_);
v_a_734_ = v___x_800_;
goto v___jp_733_;
}
}
else
{
lean_object* v___x_801_; 
lean_dec(v___x_791_);
lean_dec_ref(v___x_770_);
lean_del_object(v___x_743_);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_786_);
lean_ctor_set(v___x_801_, 1, v_snd_741_);
v_a_734_ = v___x_801_;
goto v___jp_733_;
}
}
else
{
lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v___y_773_);
lean_dec_ref(v___x_770_);
lean_del_object(v___x_743_);
v___x_802_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__5);
v___x_803_ = l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3(v___x_802_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_ptr_tag(v___x_803_) == 0)
{
lean_object* v___x_804_; 
lean_dec_ref_known(v___x_803_, 1);
v___x_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_786_);
lean_ctor_set(v___x_804_, 1, v_snd_741_);
v_a_734_ = v___x_804_;
goto v___jp_733_;
}
else
{
lean_object* v_a_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_812_; 
lean_dec_ref(v___x_786_);
lean_dec(v_snd_741_);
lean_dec(v_a_726_);
v_a_805_ = lean_ctor_get(v___x_803_, 0);
v_isSharedCheck_812_ = !lean_is_exclusive(v___x_803_);
if (v_isSharedCheck_812_ == 0)
{
v___x_807_ = v___x_803_;
v_isShared_808_ = v_isSharedCheck_812_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_a_805_);
lean_dec(v___x_803_);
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
}
else
{
lean_object* v_a_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_820_; 
lean_dec(v_a_778_);
lean_dec_ref(v___x_776_);
lean_dec(v___y_773_);
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_770_);
lean_dec(v_a_769_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_a_726_);
v_a_813_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_820_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_820_ == 0)
{
v___x_815_ = v___x_780_;
v_isShared_816_ = v_isSharedCheck_820_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_a_813_);
lean_dec(v___x_780_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_820_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_818_; 
if (v_isShared_816_ == 0)
{
v___x_818_ = v___x_815_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_a_813_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
return v___x_818_;
}
}
}
}
else
{
lean_object* v_a_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_828_; 
lean_dec_ref(v___x_776_);
lean_dec(v___y_773_);
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_770_);
lean_dec(v_a_769_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_a_726_);
v_a_821_ = lean_ctor_get(v___x_777_, 0);
v_isSharedCheck_828_ = !lean_is_exclusive(v___x_777_);
if (v_isSharedCheck_828_ == 0)
{
v___x_823_ = v___x_777_;
v_isShared_824_ = v_isSharedCheck_828_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_a_821_);
lean_dec(v___x_777_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_828_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_826_; 
if (v_isShared_824_ == 0)
{
v___x_826_ = v___x_823_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_a_821_);
v___x_826_ = v_reuseFailAlloc_827_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
return v___x_826_;
}
}
}
}
v___jp_829_:
{
lean_object* v___x_831_; 
lean_inc_ref(v___x_770_);
v___x_831_ = l_Lean_Meta_isClass_x3f(v___x_770_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_ptr_tag(v___x_831_) == 0)
{
lean_object* v_a_832_; 
v_a_832_ = lean_ctor_get(v___x_831_, 0);
lean_inc(v_a_832_);
lean_dec_ref_known(v___x_831_, 1);
if (!lean_is_scalar(v_a_832_))
{
uint8_t v___x_834_; uint8_t v___x_835_; 
v___x_834_ = l_Lean_LocalDecl_binderInfo(v_a_769_);
v___x_835_ = l_Lean_BinderInfo_isExplicit(v___x_834_);
if (v___x_835_ == 0)
{
v___y_773_ = v_a_832_;
v___y_774_ = v___y_830_;
v___y_775_ = v___x_738_;
goto v___jp_772_;
}
else
{
uint8_t v___x_836_; 
v___x_836_ = 0;
v___y_773_ = v_a_832_;
v___y_774_ = v___y_830_;
v___y_775_ = v___x_836_;
goto v___jp_772_;
}
}
else
{
uint8_t v___x_833_; 
v___x_833_ = 0;
v___y_773_ = v_a_832_;
v___y_774_ = v___y_830_;
v___y_775_ = v___x_833_;
goto v___jp_772_;
}
}
else
{
lean_object* v_a_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_844_; 
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_770_);
lean_dec(v_a_769_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_fst_740_);
lean_dec(v_a_726_);
v_a_837_ = lean_ctor_get(v___x_831_, 0);
v_isSharedCheck_844_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_844_ == 0)
{
v___x_839_ = v___x_831_;
v_isShared_840_ = v_isSharedCheck_844_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_a_837_);
lean_dec(v___x_831_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_844_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_842_; 
if (v_isShared_840_ == 0)
{
v___x_842_ = v___x_839_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v_a_837_);
v___x_842_ = v_reuseFailAlloc_843_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
return v___x_842_;
}
}
}
}
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
lean_dec_ref(v___f_766_);
lean_del_object(v___x_743_);
lean_dec(v_snd_741_);
lean_dec(v_fst_740_);
lean_dec(v_a_726_);
v_a_848_ = lean_ctor_get(v___x_768_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_768_);
if (v_isSharedCheck_855_ == 0)
{
v___x_850_ = v___x_768_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_768_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_848_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
v___jp_745_:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_752_; 
v___x_749_ = lean_array_get_size(v___y_748_);
v___x_750_ = lean_unsigned_to_nat(0u);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___y_746_);
v___x_752_ = v___x_743_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___y_746_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_snd_741_);
v___x_752_ = v_reuseFailAlloc_764_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_753_; 
v___x_753_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v___x_749_, v___y_747_, v___y_748_, v_fvars_725_, v_a_726_, v_upperBound_724_, v___x_750_, v___x_752_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
lean_dec_ref(v___y_748_);
lean_dec_ref(v___y_747_);
if (lean_ptr_tag(v___x_753_) == 0)
{
lean_object* v_a_754_; lean_object* v_fst_755_; lean_object* v_snd_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
v_a_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_a_754_);
lean_dec_ref_known(v___x_753_, 1);
v_fst_755_ = lean_ctor_get(v_a_754_, 0);
v_snd_756_ = lean_ctor_get(v_a_754_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v_a_754_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v_a_754_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_snd_756_);
lean_inc(v_fst_755_);
lean_dec(v_a_754_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_fst_755_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_snd_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
v_a_734_ = v___x_761_;
goto v___jp_733_;
}
}
}
else
{
lean_dec(v_a_726_);
return v___x_753_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___boxed(lean_object* v_upperBound_857_, lean_object* v_fvars_858_, lean_object* v_a_859_, lean_object* v_b_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_857_, v_fvars_858_, v_a_859_, v_b_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec_ref(v_fvars_858_);
lean_dec(v_upperBound_857_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(lean_object* v___x_869_, lean_object* v_fvars_870_, lean_object* v_type_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_877_ = lean_array_get_size(v_fvars_870_);
v___x_878_ = lean_unsigned_to_nat(0u);
v___x_879_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___closed__0));
v___x_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_879_);
lean_ctor_set(v___x_880_, 1, v___x_869_);
v___x_881_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v___x_877_, v_fvars_870_, v___x_878_, v___x_880_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
if (lean_ptr_tag(v___x_881_) == 0)
{
lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_900_; 
v_a_882_ = lean_ctor_get(v___x_881_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_900_ == 0)
{
v___x_884_ = v___x_881_;
v_isShared_885_ = v_isSharedCheck_900_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_881_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_900_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v_fst_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_898_; 
v_fst_886_ = lean_ctor_get(v_a_882_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v_a_882_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; 
v_unused_899_ = lean_ctor_get(v_a_882_, 1);
lean_dec(v_unused_899_);
v___x_888_ = v_a_882_;
v_isShared_889_ = v_isSharedCheck_898_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_fst_886_);
lean_dec(v_a_882_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_898_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_890_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_collectDeps(v_fvars_870_, v_type_871_);
v___x_891_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_updateHasFwdDeps(v_fst_886_, v___x_890_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 1, v___x_890_);
lean_ctor_set(v___x_888_, 0, v___x_891_);
v___x_893_ = v___x_888_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v___x_890_);
v___x_893_ = v_reuseFailAlloc_897_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_895_; 
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_893_);
v___x_895_ = v___x_884_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_893_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
}
}
else
{
lean_object* v_a_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_908_; 
lean_dec_ref(v_type_871_);
v_a_901_ = lean_ctor_get(v___x_881_, 0);
v_isSharedCheck_908_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_908_ == 0)
{
v___x_903_ = v___x_881_;
v_isShared_904_ = v_isSharedCheck_908_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_a_901_);
lean_dec(v___x_881_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_908_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v___x_906_; 
if (v_isShared_904_ == 0)
{
v___x_906_ = v___x_903_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_a_901_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0___boxed(lean_object* v___x_909_, lean_object* v_fvars_910_, lean_object* v_type_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__0(v___x_909_, v_fvars_910_, v_type_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec_ref(v_fvars_910_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(lean_object* v_fn_918_, lean_object* v_maxArgs_x3f_919_, lean_object* v___f_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___y_927_; lean_object* v___x_944_; 
v___x_944_ = lean_infer_type(v_fn_918_, v___y_921_, v___y_922_, v___y_923_, v___y_924_);
if (lean_ptr_tag(v___x_944_) == 0)
{
lean_object* v_a_945_; lean_object* v___x_946_; uint8_t v_transparency_947_; uint8_t v___x_948_; uint8_t v___x_949_; uint8_t v___x_950_; 
v_a_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_a_945_);
lean_dec_ref_known(v___x_944_, 1);
v___x_946_ = l_Lean_Meta_Context_config(v___y_921_);
v_transparency_947_ = lean_ctor_get_uint8(v___x_946_, 9);
lean_dec_ref(v___x_946_);
v___x_948_ = 1;
v___x_949_ = 0;
v___x_950_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_947_, v___x_948_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; 
v___x_951_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_945_, v_maxArgs_x3f_919_, v___f_920_, v___x_949_, v___x_949_, v___y_921_, v___y_922_, v___y_923_, v___y_924_);
lean_dec_ref(v___y_921_);
v___y_927_ = v___x_951_;
goto v___jp_926_;
}
else
{
lean_object* v_keyedConfig_952_; uint8_t v_trackZetaDelta_953_; lean_object* v_zetaDeltaSet_954_; lean_object* v_lctx_955_; lean_object* v_localInstances_956_; lean_object* v_defEqCtx_x3f_957_; lean_object* v_synthPendingDepth_958_; lean_object* v_customCanUnfoldPredicate_x3f_959_; uint8_t v_univApprox_960_; uint8_t v_inTypeClassResolution_961_; uint8_t v_cacheInferType_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_971_; 
v_keyedConfig_952_ = lean_ctor_get(v___y_921_, 0);
v_trackZetaDelta_953_ = lean_ctor_get_uint8(v___y_921_, sizeof(void*)*7);
v_zetaDeltaSet_954_ = lean_ctor_get(v___y_921_, 1);
v_lctx_955_ = lean_ctor_get(v___y_921_, 2);
v_localInstances_956_ = lean_ctor_get(v___y_921_, 3);
v_defEqCtx_x3f_957_ = lean_ctor_get(v___y_921_, 4);
v_synthPendingDepth_958_ = lean_ctor_get(v___y_921_, 5);
v_customCanUnfoldPredicate_x3f_959_ = lean_ctor_get(v___y_921_, 6);
v_univApprox_960_ = lean_ctor_get_uint8(v___y_921_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_961_ = lean_ctor_get_uint8(v___y_921_, sizeof(void*)*7 + 2);
v_cacheInferType_962_ = lean_ctor_get_uint8(v___y_921_, sizeof(void*)*7 + 3);
v_isSharedCheck_971_ = !lean_is_exclusive(v___y_921_);
if (v_isSharedCheck_971_ == 0)
{
v___x_964_ = v___y_921_;
v_isShared_965_ = v_isSharedCheck_971_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_959_);
lean_inc(v_synthPendingDepth_958_);
lean_inc(v_defEqCtx_x3f_957_);
lean_inc(v_localInstances_956_);
lean_inc(v_lctx_955_);
lean_inc(v_zetaDeltaSet_954_);
lean_inc(v_keyedConfig_952_);
lean_dec(v___y_921_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_971_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_966_; lean_object* v___x_968_; 
v___x_966_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_948_, v_keyedConfig_952_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 0, v___x_966_);
v___x_968_ = v___x_964_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v___x_966_);
lean_ctor_set(v_reuseFailAlloc_970_, 1, v_zetaDeltaSet_954_);
lean_ctor_set(v_reuseFailAlloc_970_, 2, v_lctx_955_);
lean_ctor_set(v_reuseFailAlloc_970_, 3, v_localInstances_956_);
lean_ctor_set(v_reuseFailAlloc_970_, 4, v_defEqCtx_x3f_957_);
lean_ctor_set(v_reuseFailAlloc_970_, 5, v_synthPendingDepth_958_);
lean_ctor_set(v_reuseFailAlloc_970_, 6, v_customCanUnfoldPredicate_x3f_959_);
lean_ctor_set_uint8(v_reuseFailAlloc_970_, sizeof(void*)*7, v_trackZetaDelta_953_);
lean_ctor_set_uint8(v_reuseFailAlloc_970_, sizeof(void*)*7 + 1, v_univApprox_960_);
lean_ctor_set_uint8(v_reuseFailAlloc_970_, sizeof(void*)*7 + 2, v_inTypeClassResolution_961_);
lean_ctor_set_uint8(v_reuseFailAlloc_970_, sizeof(void*)*7 + 3, v_cacheInferType_962_);
v___x_968_ = v_reuseFailAlloc_970_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
lean_object* v___x_969_; 
v___x_969_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__5___redArg(v_a_945_, v_maxArgs_x3f_919_, v___f_920_, v___x_949_, v___x_949_, v___x_968_, v___y_922_, v___y_923_, v___y_924_);
lean_dec_ref(v___x_968_);
v___y_927_ = v___x_969_;
goto v___jp_926_;
}
}
}
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v___y_921_);
lean_dec_ref(v___f_920_);
lean_dec(v_maxArgs_x3f_919_);
v_a_972_ = lean_ctor_get(v___x_944_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_944_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_944_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
v___jp_926_:
{
if (lean_ptr_tag(v___y_927_) == 0)
{
lean_object* v_a_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_935_; 
v_a_928_ = lean_ctor_get(v___y_927_, 0);
v_isSharedCheck_935_ = !lean_is_exclusive(v___y_927_);
if (v_isSharedCheck_935_ == 0)
{
v___x_930_ = v___y_927_;
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_a_928_);
lean_dec(v___y_927_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_933_; 
if (v_isShared_931_ == 0)
{
v___x_933_ = v___x_930_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_a_928_);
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
lean_object* v_a_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_943_; 
v_a_936_ = lean_ctor_get(v___y_927_, 0);
v_isSharedCheck_943_ = !lean_is_exclusive(v___y_927_);
if (v_isSharedCheck_943_ == 0)
{
v___x_938_ = v___y_927_;
v_isShared_939_ = v_isSharedCheck_943_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_a_936_);
lean_dec(v___y_927_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_943_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_941_; 
if (v_isShared_939_ == 0)
{
v___x_941_ = v___x_938_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_a_936_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed(lean_object* v_fn_980_, lean_object* v_maxArgs_x3f_981_, lean_object* v___f_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_980_, v_maxArgs_x3f_981_, v___f_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(lean_object* v_x_989_, lean_object* v_x_990_, lean_object* v_x_991_, lean_object* v_x_992_){
_start:
{
lean_object* v_ks_993_; lean_object* v_vs_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1018_; 
v_ks_993_ = lean_ctor_get(v_x_989_, 0);
v_vs_994_ = lean_ctor_get(v_x_989_, 1);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_x_989_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_996_ = v_x_989_;
v_isShared_997_ = v_isSharedCheck_1018_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_vs_994_);
lean_inc(v_ks_993_);
lean_dec(v_x_989_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1018_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_998_ = lean_array_get_size(v_ks_993_);
v___x_999_ = lean_nat_dec_lt(v_x_990_, v___x_998_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1003_; 
lean_dec(v_x_990_);
v___x_1000_ = lean_array_push(v_ks_993_, v_x_991_);
v___x_1001_ = lean_array_push(v_vs_994_, v_x_992_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 1, v___x_1001_);
lean_ctor_set(v___x_996_, 0, v___x_1000_);
v___x_1003_ = v___x_996_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v___x_1000_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v___x_1001_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
else
{
lean_object* v_k_x27_1005_; uint8_t v___x_1006_; 
v_k_x27_1005_ = lean_array_fget_borrowed(v_ks_993_, v_x_990_);
v___x_1006_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_991_, v_k_x27_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1008_; 
if (v_isShared_997_ == 0)
{
v___x_1008_ = v___x_996_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_ks_993_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v_vs_994_);
v___x_1008_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = lean_unsigned_to_nat(1u);
v___x_1010_ = lean_nat_add(v_x_990_, v___x_1009_);
lean_dec(v_x_990_);
v_x_989_ = v___x_1008_;
v_x_990_ = v___x_1010_;
goto _start;
}
}
else
{
lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1016_; 
v___x_1013_ = lean_array_fset(v_ks_993_, v_x_990_, v_x_991_);
v___x_1014_ = lean_array_fset(v_vs_994_, v_x_990_, v_x_992_);
lean_dec(v_x_990_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 1, v___x_1014_);
lean_ctor_set(v___x_996_, 0, v___x_1013_);
v___x_1016_ = v___x_996_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v___x_1013_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v___x_1014_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(lean_object* v_n_1019_, lean_object* v_k_1020_, lean_object* v_v_1021_){
_start:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1022_ = lean_unsigned_to_nat(0u);
v___x_1023_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_n_1019_, v___x_1022_, v_k_1020_, v_v_1021_);
return v___x_1023_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0(void){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(lean_object* v_x_1025_, size_t v_x_1026_, size_t v_x_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_){
_start:
{
if (lean_ptr_tag(v_x_1025_) == 0)
{
lean_object* v_es_1030_; size_t v___x_1031_; size_t v___x_1032_; lean_object* v_j_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v_es_1030_ = lean_ctor_get(v_x_1025_, 0);
v___x_1031_ = ((size_t)31ULL);
v___x_1032_ = lean_usize_land(v_x_1026_, v___x_1031_);
v_j_1033_ = lean_usize_to_nat(v___x_1032_);
v___x_1034_ = lean_array_get_size(v_es_1030_);
v___x_1035_ = lean_nat_dec_lt(v_j_1033_, v___x_1034_);
if (v___x_1035_ == 0)
{
lean_dec(v_j_1033_);
lean_dec(v_x_1029_);
lean_dec_ref(v_x_1028_);
return v_x_1025_;
}
else
{
lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1075_; 
lean_inc_ref(v_es_1030_);
v_isSharedCheck_1075_ = !lean_is_exclusive(v_x_1025_);
if (v_isSharedCheck_1075_ == 0)
{
lean_object* v_unused_1076_; 
v_unused_1076_ = lean_ctor_get(v_x_1025_, 0);
lean_dec(v_unused_1076_);
v___x_1037_ = v_x_1025_;
v_isShared_1038_ = v_isSharedCheck_1075_;
goto v_resetjp_1036_;
}
else
{
lean_dec(v_x_1025_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1075_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v_xs_1039_; lean_object* v_v_1040_; lean_object* v___x_1041_; lean_object* v_xs_x27_1042_; lean_object* v___y_1044_; 
v_xs_1039_ = lean_ensure_exclusive_array(v_es_1030_);
v_v_1040_ = lean_array_fget_borrowed(v_xs_1039_, v_j_1033_);
v___x_1041_ = lean_box(0);
v_xs_x27_1042_ = lean_array_fset_exclusive_no_dec(v_xs_1039_, v_j_1033_, v___x_1041_);
switch(lean_obj_tag(v_v_1040_))
{
case 0:
{
lean_object* v_key_1049_; lean_object* v_val_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1060_; 
v_key_1049_ = lean_ctor_get(v_v_1040_, 0);
v_val_1050_ = lean_ctor_get(v_v_1040_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_v_1040_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1052_ = v_v_1040_;
v_isShared_1053_ = v_isSharedCheck_1060_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_val_1050_);
lean_inc(v_key_1049_);
lean_dec(v_v_1040_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1060_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
uint8_t v___x_1054_; 
v___x_1054_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_x_1028_, v_key_1049_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
lean_del_object(v___x_1052_);
v___x_1055_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1049_, v_val_1050_, v_x_1028_, v_x_1029_);
v___x_1056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
v___y_1044_ = v___x_1056_;
goto v___jp_1043_;
}
else
{
lean_object* v___x_1058_; 
lean_dec(v_val_1050_);
lean_dec(v_key_1049_);
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 1, v_x_1029_);
lean_ctor_set(v___x_1052_, 0, v_x_1028_);
v___x_1058_ = v___x_1052_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v_x_1028_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_x_1029_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
v___y_1044_ = v___x_1058_;
goto v___jp_1043_;
}
}
}
}
case 1:
{
lean_object* v_node_1061_; lean_object* v___x_1063_; uint8_t v_isShared_1064_; uint8_t v_isSharedCheck_1073_; 
v_node_1061_ = lean_ctor_get(v_v_1040_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v_v_1040_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1063_ = v_v_1040_;
v_isShared_1064_ = v_isSharedCheck_1073_;
goto v_resetjp_1062_;
}
else
{
lean_inc(v_node_1061_);
lean_dec(v_v_1040_);
v___x_1063_ = lean_box(0);
v_isShared_1064_ = v_isSharedCheck_1073_;
goto v_resetjp_1062_;
}
v_resetjp_1062_:
{
size_t v___x_1065_; size_t v___x_1066_; size_t v___x_1067_; size_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1071_; 
v___x_1065_ = ((size_t)5ULL);
v___x_1066_ = lean_usize_shift_right(v_x_1026_, v___x_1065_);
v___x_1067_ = ((size_t)1ULL);
v___x_1068_ = lean_usize_add(v_x_1027_, v___x_1067_);
v___x_1069_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_node_1061_, v___x_1066_, v___x_1068_, v_x_1028_, v_x_1029_);
if (v_isShared_1064_ == 0)
{
lean_ctor_set(v___x_1063_, 0, v___x_1069_);
v___x_1071_ = v___x_1063_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v___x_1069_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
v___y_1044_ = v___x_1071_;
goto v___jp_1043_;
}
}
}
case 2:
{
lean_object* v___x_1074_; 
v___x_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1074_, 0, v_x_1028_);
lean_ctor_set(v___x_1074_, 1, v_x_1029_);
v___y_1044_ = v___x_1074_;
goto v___jp_1043_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1043_:
{
lean_object* v___x_1045_; lean_object* v___x_1047_; 
v___x_1045_ = lean_array_fset(v_xs_x27_1042_, v_j_1033_, v___y_1044_);
lean_dec(v_j_1033_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v___x_1045_);
v___x_1047_ = v___x_1037_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
}
}
else
{
lean_object* v_ks_1077_; lean_object* v_vs_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1096_; 
v_ks_1077_ = lean_ctor_get(v_x_1025_, 0);
v_vs_1078_ = lean_ctor_get(v_x_1025_, 1);
v_isSharedCheck_1096_ = !lean_is_exclusive(v_x_1025_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1080_ = v_x_1025_;
v_isShared_1081_ = v_isSharedCheck_1096_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_vs_1078_);
lean_inc(v_ks_1077_);
lean_dec(v_x_1025_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1096_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v___x_1083_; 
if (v_isShared_1081_ == 0)
{
v___x_1083_ = v___x_1080_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v_ks_1077_);
lean_ctor_set(v_reuseFailAlloc_1095_, 1, v_vs_1078_);
v___x_1083_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
lean_object* v_newNode_1084_; size_t v___x_1085_; uint8_t v___x_1086_; 
v_newNode_1084_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v___x_1083_, v_x_1028_, v_x_1029_);
v___x_1085_ = ((size_t)7ULL);
v___x_1086_ = lean_usize_dec_le(v___x_1085_, v_x_1027_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1087_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1084_);
v___x_1088_ = lean_unsigned_to_nat(4u);
v___x_1089_ = lean_nat_dec_lt(v___x_1087_, v___x_1088_);
lean_dec(v___x_1087_);
if (v___x_1089_ == 0)
{
lean_object* v_ks_1090_; lean_object* v_vs_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v_ks_1090_ = lean_ctor_get(v_newNode_1084_, 0);
lean_inc_ref(v_ks_1090_);
v_vs_1091_ = lean_ctor_get(v_newNode_1084_, 1);
lean_inc_ref(v_vs_1091_);
lean_dec_ref(v_newNode_1084_);
v___x_1092_ = lean_unsigned_to_nat(0u);
v___x_1093_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1094_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_x_1027_, v_ks_1090_, v_vs_1091_, v___x_1092_, v___x_1093_);
lean_dec_ref(v_vs_1091_);
lean_dec_ref(v_ks_1090_);
return v___x_1094_;
}
else
{
return v_newNode_1084_;
}
}
else
{
return v_newNode_1084_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(size_t v_depth_1097_, lean_object* v_keys_1098_, lean_object* v_vals_1099_, lean_object* v_i_1100_, lean_object* v_entries_1101_){
_start:
{
lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1102_ = lean_array_get_size(v_keys_1098_);
v___x_1103_ = lean_nat_dec_lt(v_i_1100_, v___x_1102_);
if (v___x_1103_ == 0)
{
lean_dec(v_i_1100_);
return v_entries_1101_;
}
else
{
lean_object* v_k_1104_; lean_object* v_v_1105_; uint64_t v___x_1106_; size_t v_h_1107_; size_t v___x_1108_; lean_object* v___x_1109_; size_t v___x_1110_; size_t v___x_1111_; size_t v___x_1112_; size_t v_h_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v_k_1104_ = lean_array_fget_borrowed(v_keys_1098_, v_i_1100_);
v_v_1105_ = lean_array_fget_borrowed(v_vals_1099_, v_i_1100_);
v___x_1106_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_k_1104_);
v_h_1107_ = lean_uint64_to_usize(v___x_1106_);
v___x_1108_ = ((size_t)5ULL);
v___x_1109_ = lean_unsigned_to_nat(1u);
v___x_1110_ = ((size_t)1ULL);
v___x_1111_ = lean_usize_sub(v_depth_1097_, v___x_1110_);
v___x_1112_ = lean_usize_mul(v___x_1108_, v___x_1111_);
v_h_1113_ = lean_usize_shift_right(v_h_1107_, v___x_1112_);
v___x_1114_ = lean_nat_add(v_i_1100_, v___x_1109_);
lean_dec(v_i_1100_);
lean_inc(v_v_1105_);
lean_inc(v_k_1104_);
v___x_1115_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_entries_1101_, v_h_1113_, v_depth_1097_, v_k_1104_, v_v_1105_);
v_i_1100_ = v___x_1114_;
v_entries_1101_ = v___x_1115_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg___boxed(lean_object* v_depth_1117_, lean_object* v_keys_1118_, lean_object* v_vals_1119_, lean_object* v_i_1120_, lean_object* v_entries_1121_){
_start:
{
size_t v_depth_boxed_1122_; lean_object* v_res_1123_; 
v_depth_boxed_1122_ = lean_unbox_usize(v_depth_1117_);
lean_dec(v_depth_1117_);
v_res_1123_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_boxed_1122_, v_keys_1118_, v_vals_1119_, v_i_1120_, v_entries_1121_);
lean_dec_ref(v_vals_1119_);
lean_dec_ref(v_keys_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___boxed(lean_object* v_x_1124_, lean_object* v_x_1125_, lean_object* v_x_1126_, lean_object* v_x_1127_, lean_object* v_x_1128_){
_start:
{
size_t v_x_10393__boxed_1129_; size_t v_x_10394__boxed_1130_; lean_object* v_res_1131_; 
v_x_10393__boxed_1129_ = lean_unbox_usize(v_x_1125_);
lean_dec(v_x_1125_);
v_x_10394__boxed_1130_ = lean_unbox_usize(v_x_1126_);
lean_dec(v_x_1126_);
v_res_1131_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1124_, v_x_10393__boxed_1129_, v_x_10394__boxed_1130_, v_x_1127_, v_x_1128_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(lean_object* v_x_1132_, lean_object* v_x_1133_, lean_object* v_x_1134_){
_start:
{
uint64_t v___x_1135_; size_t v___x_1136_; size_t v___x_1137_; lean_object* v___x_1138_; 
v___x_1135_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1133_);
v___x_1136_ = lean_uint64_to_usize(v___x_1135_);
v___x_1137_ = ((size_t)1ULL);
v___x_1138_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_1132_, v___x_1136_, v___x_1137_, v_x_1133_, v_x_1134_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(lean_object* v_keys_1139_, lean_object* v_vals_1140_, lean_object* v_k_1141_, lean_object* v_miss_1142_, size_t v_i_1143_){
_start:
{
size_t v___x_1144_; uint8_t v___x_1145_; 
v___x_1144_ = lean_array_size(v_keys_1139_);
v___x_1145_ = lean_usize_dec_lt(v_i_1143_, v___x_1144_);
if (v___x_1145_ == 0)
{
lean_inc(v_miss_1142_);
return v_miss_1142_;
}
else
{
lean_object* v_key_1146_; uint8_t v___x_1147_; 
v_key_1146_ = lean_array_uget_borrowed(v_keys_1139_, v_i_1143_);
v___x_1147_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey_beq(v_k_1141_, v_key_1146_);
if (v___x_1147_ == 0)
{
size_t v___x_1148_; size_t v___x_1149_; 
v___x_1148_ = ((size_t)1ULL);
v___x_1149_ = lean_usize_add(v_i_1143_, v___x_1148_);
v_i_1143_ = v___x_1149_;
goto _start;
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = lean_array_uget_borrowed(v_vals_1140_, v_i_1143_);
lean_inc(v___x_1151_);
v___x_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
return v___x_1152_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg___boxed(lean_object* v_keys_1153_, lean_object* v_vals_1154_, lean_object* v_k_1155_, lean_object* v_miss_1156_, lean_object* v_i_1157_){
_start:
{
size_t v_i_boxed_1158_; lean_object* v_res_1159_; 
v_i_boxed_1158_ = lean_unbox_usize(v_i_1157_);
lean_dec(v_i_1157_);
v_res_1159_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_1153_, v_vals_1154_, v_k_1155_, v_miss_1156_, v_i_boxed_1158_);
lean_dec(v_miss_1156_);
lean_dec_ref(v_k_1155_);
lean_dec_ref(v_vals_1154_);
lean_dec_ref(v_keys_1153_);
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(lean_object* v_x_1160_, size_t v_x_1161_, lean_object* v_x_1162_){
_start:
{
if (lean_ptr_tag(v_x_1160_) == 0)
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
case 2:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_box(0);
return v___x_1178_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1179_; lean_object* v_vs_1180_; lean_object* v___x_1181_; size_t v_i_1182_; lean_object* v___x_1183_; 
v_ks_1179_ = lean_ctor_get(v_x_1160_, 0);
v_vs_1180_ = lean_ctor_get(v_x_1160_, 1);
v___x_1181_ = lean_box(0);
v_i_1182_ = ((size_t)0ULL);
v___x_1183_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_ks_1179_, v_vs_1180_, v_x_1162_, v___x_1181_, v_i_1182_);
return v___x_1183_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg___boxed(lean_object* v_x_1184_, lean_object* v_x_1185_, lean_object* v_x_1186_){
_start:
{
size_t v_x_10577__boxed_1187_; lean_object* v_res_1188_; 
v_x_10577__boxed_1187_ = lean_unbox_usize(v_x_1185_);
lean_dec(v_x_1185_);
v_res_1188_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1184_, v_x_10577__boxed_1187_, v_x_1186_);
lean_dec_ref(v_x_1186_);
lean_dec_ref(v_x_1184_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(lean_object* v_x_1189_, lean_object* v_x_1190_){
_start:
{
uint64_t v___x_1191_; size_t v___x_1192_; lean_object* v___x_1193_; 
v___x_1191_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey_hash(v_x_1190_);
v___x_1192_ = lean_uint64_to_usize(v___x_1191_);
v___x_1193_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_1189_, v___x_1192_, v_x_1190_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg___boxed(lean_object* v_x_1194_, lean_object* v_x_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_1194_, v_x_1195_);
lean_dec_ref(v_x_1195_);
lean_dec_ref(v_x_1194_);
return v_res_1196_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1197_;
}
}
static lean_object* _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1198_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__0);
v___x_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(lean_object* v_realizeMapRef_1200_, lean_object* v_env_1201_, lean_object* v_env_1202_, lean_object* v_forConst_1203_, lean_object* v_ctx_1204_, lean_object* v_realize_1205_, lean_object* v_opts_1206_, lean_object* v_key_1207_, lean_object* v_inst_1208_, lean_object* v_____r_1209_){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v_fst_1214_; lean_object* v_snd_1215_; lean_object* v___y_1265_; lean_object* v___x_1270_; 
v___x_1211_ = lean_io_promise_new();
v___x_1212_ = lean_st_ref_take(v_realizeMapRef_1200_);
v___x_1270_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1212_, v_inst_1208_);
if (!lean_is_scalar(v___x_1270_))
{
lean_object* v_val_1272_; 
v_val_1272_ = lean_ctor_get(v___x_1270_, 0);
lean_inc(v_val_1272_);
lean_dec_ref_known(v___x_1270_, 1);
v___y_1265_ = v_val_1272_;
goto v___jp_1264_;
}
else
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_obj_once(&l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1, &l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1_once, _init_l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___closed__1);
v___y_1265_ = v___x_1271_;
goto v___jp_1264_;
}
v___jp_1213_:
{
lean_object* v___x_1216_; 
v___x_1216_ = lean_st_ref_put(v_realizeMapRef_1200_, v_snd_1215_);
if (lean_obj_tag(v_fst_1214_) == 1)
{
lean_object* v_val_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1225_; 
lean_dec(v___x_1211_);
lean_dec_ref(v_opts_1206_);
lean_dec_ref(v_realize_1205_);
lean_dec_ref(v_ctx_1204_);
lean_dec(v_forConst_1203_);
lean_dec_ref(v_env_1202_);
lean_dec(v_env_1201_);
v_val_1217_ = lean_ctor_get(v_fst_1214_, 0);
v_isSharedCheck_1225_ = !lean_is_exclusive(v_fst_1214_);
if (v_isSharedCheck_1225_ == 0)
{
v___x_1219_ = v_fst_1214_;
v_isShared_1220_ = v_isSharedCheck_1225_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_val_1217_);
lean_dec(v_fst_1214_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1225_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; lean_object* v___x_1223_; 
v___x_1221_ = lean_task_get_own(v_val_1217_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set_tag(v___x_1219_, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1221_);
v___x_1223_ = v___x_1219_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v___x_1221_);
v___x_1223_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
return v___x_1223_;
}
}
}
else
{
lean_object* v_base_1226_; lean_object* v_serverBaseExts_1227_; lean_object* v_checked_1228_; lean_object* v_asyncConstsMap_1229_; lean_object* v_asyncCtx_x3f_1230_; lean_object* v_localRealizationCtxMap_1231_; lean_object* v_allRealizations_1232_; uint8_t v_isExporting_1233_; uint8_t v_isRecordingDeps_1234_; lean_object* v_synthCacheRaw_x3f_1235_; lean_object* v_declChangeLog_1236_; lean_object* v_recordingConstGen_1237_; lean_object* v_constAddedGens_1238_; lean_object* v_constGen_1239_; lean_object* v_importRealizationCtx_x3f_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1251_; 
lean_dec(v_fst_1214_);
v_base_1226_ = lean_ctor_get(v_env_1201_, 0);
lean_inc_ref(v_base_1226_);
v_serverBaseExts_1227_ = lean_ctor_get(v_env_1201_, 1);
lean_inc_ref(v_serverBaseExts_1227_);
v_checked_1228_ = lean_ctor_get(v_env_1201_, 2);
lean_inc_ref(v_checked_1228_);
v_asyncConstsMap_1229_ = lean_ctor_get(v_env_1201_, 3);
lean_inc_ref(v_asyncConstsMap_1229_);
v_asyncCtx_x3f_1230_ = lean_ctor_get(v_env_1201_, 4);
lean_inc(v_asyncCtx_x3f_1230_);
v_localRealizationCtxMap_1231_ = lean_ctor_get(v_env_1201_, 6);
lean_inc(v_localRealizationCtxMap_1231_);
v_allRealizations_1232_ = lean_ctor_get(v_env_1201_, 7);
lean_inc_ref(v_allRealizations_1232_);
v_isExporting_1233_ = lean_ctor_get_uint8(v_env_1201_, sizeof(void*)*13);
v_isRecordingDeps_1234_ = lean_ctor_get_uint8(v_env_1201_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_1235_ = lean_ctor_get(v_env_1201_, 8);
lean_inc(v_synthCacheRaw_x3f_1235_);
v_declChangeLog_1236_ = lean_ctor_get(v_env_1201_, 9);
lean_inc_ref(v_declChangeLog_1236_);
v_recordingConstGen_1237_ = lean_ctor_get(v_env_1201_, 10);
lean_inc(v_recordingConstGen_1237_);
v_constAddedGens_1238_ = lean_ctor_get(v_env_1201_, 11);
lean_inc_ref(v_constAddedGens_1238_);
v_constGen_1239_ = lean_ctor_get(v_env_1201_, 12);
lean_inc(v_constGen_1239_);
lean_dec(v_env_1201_);
v_importRealizationCtx_x3f_1240_ = lean_ctor_get(v_env_1202_, 5);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_env_1202_);
if (v_isSharedCheck_1251_ == 0)
{
lean_object* v_unused_1252_; lean_object* v_unused_1253_; lean_object* v_unused_1254_; lean_object* v_unused_1255_; lean_object* v_unused_1256_; lean_object* v_unused_1257_; lean_object* v_unused_1258_; lean_object* v_unused_1259_; lean_object* v_unused_1260_; lean_object* v_unused_1261_; lean_object* v_unused_1262_; lean_object* v_unused_1263_; 
v_unused_1252_ = lean_ctor_get(v_env_1202_, 12);
lean_dec(v_unused_1252_);
v_unused_1253_ = lean_ctor_get(v_env_1202_, 11);
lean_dec(v_unused_1253_);
v_unused_1254_ = lean_ctor_get(v_env_1202_, 10);
lean_dec(v_unused_1254_);
v_unused_1255_ = lean_ctor_get(v_env_1202_, 9);
lean_dec(v_unused_1255_);
v_unused_1256_ = lean_ctor_get(v_env_1202_, 8);
lean_dec(v_unused_1256_);
v_unused_1257_ = lean_ctor_get(v_env_1202_, 7);
lean_dec(v_unused_1257_);
v_unused_1258_ = lean_ctor_get(v_env_1202_, 6);
lean_dec(v_unused_1258_);
v_unused_1259_ = lean_ctor_get(v_env_1202_, 4);
lean_dec(v_unused_1259_);
v_unused_1260_ = lean_ctor_get(v_env_1202_, 3);
lean_dec(v_unused_1260_);
v_unused_1261_ = lean_ctor_get(v_env_1202_, 2);
lean_dec(v_unused_1261_);
v_unused_1262_ = lean_ctor_get(v_env_1202_, 1);
lean_dec(v_unused_1262_);
v_unused_1263_ = lean_ctor_get(v_env_1202_, 0);
lean_dec(v_unused_1263_);
v___x_1242_ = v_env_1202_;
v_isShared_1243_ = v_isSharedCheck_1251_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_importRealizationCtx_x3f_1240_);
lean_dec(v_env_1202_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1251_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1244_; lean_object* v___x_1246_; 
v___x_1244_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_forConst_1203_, v_ctx_1204_, v_localRealizationCtxMap_1231_);
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 12, v_constGen_1239_);
lean_ctor_set(v___x_1242_, 11, v_constAddedGens_1238_);
lean_ctor_set(v___x_1242_, 10, v_recordingConstGen_1237_);
lean_ctor_set(v___x_1242_, 9, v_declChangeLog_1236_);
lean_ctor_set(v___x_1242_, 8, v_synthCacheRaw_x3f_1235_);
lean_ctor_set(v___x_1242_, 7, v_allRealizations_1232_);
lean_ctor_set(v___x_1242_, 6, v___x_1244_);
lean_ctor_set(v___x_1242_, 4, v_asyncCtx_x3f_1230_);
lean_ctor_set(v___x_1242_, 3, v_asyncConstsMap_1229_);
lean_ctor_set(v___x_1242_, 2, v_checked_1228_);
lean_ctor_set(v___x_1242_, 1, v_serverBaseExts_1227_);
lean_ctor_set(v___x_1242_, 0, v_base_1226_);
v___x_1246_ = v___x_1242_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_base_1226_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_serverBaseExts_1227_);
lean_ctor_set(v_reuseFailAlloc_1250_, 2, v_checked_1228_);
lean_ctor_set(v_reuseFailAlloc_1250_, 3, v_asyncConstsMap_1229_);
lean_ctor_set(v_reuseFailAlloc_1250_, 4, v_asyncCtx_x3f_1230_);
lean_ctor_set(v_reuseFailAlloc_1250_, 5, v_importRealizationCtx_x3f_1240_);
lean_ctor_set(v_reuseFailAlloc_1250_, 6, v___x_1244_);
lean_ctor_set(v_reuseFailAlloc_1250_, 7, v_allRealizations_1232_);
lean_ctor_set(v_reuseFailAlloc_1250_, 8, v_synthCacheRaw_x3f_1235_);
lean_ctor_set(v_reuseFailAlloc_1250_, 9, v_declChangeLog_1236_);
lean_ctor_set(v_reuseFailAlloc_1250_, 10, v_recordingConstGen_1237_);
lean_ctor_set(v_reuseFailAlloc_1250_, 11, v_constAddedGens_1238_);
lean_ctor_set(v_reuseFailAlloc_1250_, 12, v_constGen_1239_);
v___x_1246_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
lean_ctor_set_uint8(v___x_1246_, sizeof(void*)*13, v_isExporting_1233_);
lean_ctor_set_uint8(v___x_1246_, sizeof(void*)*13 + 1, v_isRecordingDeps_1234_);
v___x_1247_ = lean_apply_3(v_realize_1205_, v___x_1246_, v_opts_1206_, lean_box(0));
lean_inc(v___x_1247_);
v___x_1248_ = lean_io_promise_resolve(v___x_1247_, v___x_1211_);
lean_dec(v___x_1211_);
v___x_1249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1247_);
return v___x_1249_;
}
}
}
}
v___jp_1264_:
{
lean_object* v___x_1266_; 
v___x_1266_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v___y_1265_, v_key_1207_);
if (!lean_is_scalar(v___x_1266_))
{
lean_dec_ref(v___y_1265_);
lean_dec(v_inst_1208_);
lean_dec_ref(v_key_1207_);
v_fst_1214_ = v___x_1266_;
v_snd_1215_ = v___x_1212_;
goto v___jp_1213_;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1267_ = l_IO_Promise_result_x21___redArg(v___x_1211_);
v___x_1268_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v___y_1265_, v_key_1207_, v___x_1267_);
v___x_1269_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_inst_1208_, v___x_1268_, v___x_1212_);
v_fst_1214_ = v___x_1266_;
v_snd_1215_ = v___x_1269_;
goto v___jp_1213_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0___boxed(lean_object* v_realizeMapRef_1273_, lean_object* v_env_1274_, lean_object* v_env_1275_, lean_object* v_forConst_1276_, lean_object* v_ctx_1277_, lean_object* v_realize_1278_, lean_object* v_opts_1279_, lean_object* v_key_1280_, lean_object* v_inst_1281_, lean_object* v_____r_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1273_, v_env_1274_, v_env_1275_, v_forConst_1276_, v_ctx_1277_, v_realize_1278_, v_opts_1279_, v_key_1280_, v_inst_1281_, v_____r_1282_);
lean_dec(v_realizeMapRef_1273_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(lean_object* v_inst_1291_, lean_object* v_env_1292_, lean_object* v_forConst_1293_, lean_object* v_key_1294_, lean_object* v_realize_1295_){
_start:
{
lean_object* v___x_1297_; lean_object* v_a_1299_; lean_object* v___y_1303_; lean_object* v_ctx_1306_; uint8_t v___x_1320_; 
v___x_1297_ = lean_io_get_num_heartbeats();
v___x_1320_ = l_Lean_Environment_isImportedConst(v_env_1292_, v_forConst_1293_);
if (v___x_1320_ == 0)
{
lean_object* v_localRealizationCtxMap_1321_; lean_object* v___x_1322_; 
v_localRealizationCtxMap_1321_ = lean_ctor_get(v_env_1292_, 6);
v___x_1322_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localRealizationCtxMap_1321_, v_forConst_1293_);
if (!lean_is_scalar(v___x_1322_))
{
lean_object* v_val_1335_; 
v_val_1335_ = lean_ctor_get(v___x_1322_, 0);
lean_inc(v_val_1335_);
lean_dec_ref_known(v___x_1322_, 1);
v_ctx_1306_ = v_val_1335_;
goto v___jp_1305_;
}
else
{
lean_object* v___x_1323_; uint8_t v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
lean_dec(v___x_1297_);
lean_dec_ref(v_realize_1295_);
lean_dec_ref(v_key_1294_);
lean_dec_ref(v_env_1292_);
v___x_1323_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__0));
v___x_1324_ = 1;
v___x_1325_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_inst_1291_, v___x_1324_);
v___x_1326_ = lean_string_append(v___x_1323_, v___x_1325_);
lean_dec_ref(v___x_1325_);
v___x_1327_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__1));
v___x_1328_ = lean_string_append(v___x_1326_, v___x_1327_);
v___x_1329_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_forConst_1293_, v___x_1324_);
v___x_1330_ = lean_string_append(v___x_1328_, v___x_1329_);
lean_dec_ref(v___x_1329_);
v___x_1331_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__2));
v___x_1332_ = lean_string_append(v___x_1330_, v___x_1331_);
v___x_1333_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
v___x_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1333_);
return v___x_1334_;
}
}
else
{
lean_object* v_importRealizationCtx_x3f_1336_; 
v_importRealizationCtx_x3f_1336_ = lean_ctor_get(v_env_1292_, 5);
if (!lean_is_scalar(v_importRealizationCtx_x3f_1336_))
{
lean_object* v_val_1339_; 
v_val_1339_ = lean_ctor_get(v_importRealizationCtx_x3f_1336_, 0);
lean_inc(v_val_1339_);
v_ctx_1306_ = v_val_1339_;
goto v___jp_1305_;
}
else
{
lean_object* v___x_1337_; lean_object* v___x_1338_; 
lean_dec(v___x_1297_);
lean_dec_ref(v_realize_1295_);
lean_dec_ref(v_key_1294_);
lean_dec(v_forConst_1293_);
lean_dec_ref(v_env_1292_);
lean_dec(v_inst_1291_);
v___x_1337_ = ((lean_object*)(l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___closed__4));
v___x_1338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
return v___x_1338_;
}
}
v___jp_1298_:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1300_ = lean_io_set_heartbeats(v___x_1297_);
v___x_1301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1301_, 0, v_a_1299_);
return v___x_1301_;
}
v___jp_1302_:
{
lean_object* v_a_1304_; 
v_a_1304_ = lean_ctor_get(v___y_1303_, 0);
lean_inc(v_a_1304_);
lean_dec_ref(v___y_1303_);
v_a_1299_ = v_a_1304_;
goto v___jp_1298_;
}
v___jp_1305_:
{
lean_object* v_env_1307_; lean_object* v_opts_1308_; lean_object* v_realizeMapRef_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v_env_1307_ = lean_ctor_get(v_ctx_1306_, 0);
lean_inc(v_env_1307_);
v_opts_1308_ = lean_ctor_get(v_ctx_1306_, 1);
lean_inc_ref(v_opts_1308_);
v_realizeMapRef_1309_ = lean_ctor_get(v_ctx_1306_, 2);
lean_inc(v_realizeMapRef_1309_);
v___x_1310_ = lean_st_ref_get(v_realizeMapRef_1309_);
v___x_1311_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1310_, v_inst_1291_);
lean_dec(v___x_1310_);
if (lean_obj_tag(v___x_1311_) == 1)
{
lean_object* v_val_1312_; lean_object* v___x_1313_; 
v_val_1312_ = lean_ctor_get(v___x_1311_, 0);
lean_inc(v_val_1312_);
lean_dec_ref_known(v___x_1311_, 1);
v___x_1313_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_val_1312_, v_key_1294_);
lean_dec(v_val_1312_);
if (lean_obj_tag(v___x_1313_) == 1)
{
lean_object* v_val_1314_; lean_object* v___x_1315_; 
lean_dec(v_realizeMapRef_1309_);
lean_dec_ref(v_opts_1308_);
lean_dec(v_env_1307_);
lean_dec_ref(v_ctx_1306_);
lean_dec_ref(v_realize_1295_);
lean_dec_ref(v_key_1294_);
lean_dec(v_forConst_1293_);
lean_dec_ref(v_env_1292_);
lean_dec(v_inst_1291_);
v_val_1314_ = lean_ctor_get(v___x_1313_, 0);
lean_inc(v_val_1314_);
lean_dec_ref_known(v___x_1313_, 1);
v___x_1315_ = lean_task_get_own(v_val_1314_);
v_a_1299_ = v___x_1315_;
goto v___jp_1298_;
}
else
{
lean_object* v___x_1316_; lean_object* v___x_1317_; 
lean_dec(v___x_1313_);
v___x_1316_ = lean_box(0);
v___x_1317_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1309_, v_env_1307_, v_env_1292_, v_forConst_1293_, v_ctx_1306_, v_realize_1295_, v_opts_1308_, v_key_1294_, v_inst_1291_, v___x_1316_);
lean_dec(v_realizeMapRef_1309_);
v___y_1303_ = v___x_1317_;
goto v___jp_1302_;
}
}
else
{
lean_object* v___x_1318_; lean_object* v___x_1319_; 
lean_dec(v___x_1311_);
v___x_1318_ = lean_box(0);
v___x_1319_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___lam__0(v_realizeMapRef_1309_, v_env_1307_, v_env_1292_, v_forConst_1293_, v_ctx_1306_, v_realize_1295_, v_opts_1308_, v_key_1294_, v_inst_1291_, v___x_1318_);
lean_dec(v_realizeMapRef_1309_);
v___y_1303_ = v___x_1319_;
goto v___jp_1302_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12___boxed(lean_object* v_inst_1340_, lean_object* v_env_1341_, lean_object* v_forConst_1342_, lean_object* v_key_1343_, lean_object* v_realize_1344_, lean_object* v_a_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1340_, v_env_1341_, v_forConst_1342_, v_key_1343_, v_realize_1344_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(lean_object* v_msg_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v___f_1353_; lean_object* v___x_8583__overap_1354_; lean_object* v___x_1355_; 
v___f_1353_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__3___closed__0));
v___x_8583__overap_1354_ = lean_panic_fn_borrowed(v___f_1353_, v_msg_1347_);
lean_inc(v___y_1351_);
lean_inc_ref(v___y_1350_);
lean_inc(v___y_1349_);
lean_inc_ref(v___y_1348_);
v___x_1355_ = lean_apply_5(v___x_8583__overap_1354_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, lean_box(0));
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg___boxed(lean_object* v_msg_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_res_1362_; 
v_res_1362_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(lean_object* v_realize_1363_, lean_object* v_inst_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v___x_1370_; 
lean_inc(v___y_1368_);
lean_inc_ref(v___y_1367_);
lean_inc(v___y_1366_);
v___x_1370_ = lean_apply_5(v_realize_1363_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, lean_box(0));
if (lean_ptr_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1379_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1379_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1373_ = v___x_1370_;
v_isShared_1374_ = v_isSharedCheck_1379_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v___x_1370_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1379_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1375_, 0, v_inst_1364_);
lean_ctor_set(v___x_1375_, 1, v_a_1371_);
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 0, v___x_1375_);
v___x_1377_ = v___x_1373_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1375_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
}
else
{
lean_object* v_a_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1387_; 
lean_dec(v_inst_1364_);
v_a_1380_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1387_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1387_ == 0)
{
v___x_1382_ = v___x_1370_;
v_isShared_1383_ = v_isSharedCheck_1387_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_a_1380_);
lean_dec(v___x_1370_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1387_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1385_; 
if (v_isShared_1383_ == 0)
{
v___x_1385_ = v___x_1382_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_a_1380_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
return v___x_1385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed(lean_object* v_realize_1388_, lean_object* v_inst_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v_res_1395_; 
v_res_1395_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0(v_realize_1388_, v_inst_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
return v_res_1395_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1396_ = l_Lean_Options_empty;
v___x_1397_ = l_Lean_Core_getMaxHeartbeats(v___x_1396_);
return v___x_1397_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1398_ = lean_box(0);
v___x_1399_ = lean_unsigned_to_nat(16u);
v___x_1400_ = lean_mk_array(v___x_1399_, v___x_1398_);
return v___x_1400_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1401_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__1);
v___x_1402_ = lean_unsigned_to_nat(0u);
v___x_1403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
lean_ctor_set(v___x_1403_, 1, v___x_1401_);
return v___x_1403_;
}
}
static uint16_t _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_1404_; uint16_t v___x_1405_; 
v___x_1404_ = l_Lean_Options_empty;
v___x_1405_ = l_Lean_OptionFlags_ofOptions(v___x_1404_);
return v___x_1405_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1408_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1409_ = lean_unsigned_to_nat(36u);
v___x_1410_ = lean_unsigned_to_nat(2943u);
v___x_1411_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1412_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1413_ = l_mkPanicMessageWithDecl(v___x_1412_, v___x_1411_, v___x_1410_, v___x_1409_, v___x_1408_);
return v___x_1413_;
}
}
static lean_object* _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1414_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg___closed__4));
v___x_1415_ = lean_unsigned_to_nat(48u);
v___x_1416_ = lean_unsigned_to_nat(2934u);
v___x_1417_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__5));
v___x_1418_ = ((lean_object*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__4));
v___x_1419_ = l_mkPanicMessageWithDecl(v___x_1418_, v___x_1417_, v___x_1416_, v___x_1415_, v___x_1414_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(lean_object* v_inst_1420_, lean_object* v_inst_1421_, lean_object* v_forConst_1422_, lean_object* v_key_1423_, lean_object* v_realize_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_){
_start:
{
lean_object* v___f_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v_env_1433_; uint8_t v___x_1434_; 
lean_inc(v_inst_1421_);
lean_inc_ref(v_realize_1424_);
v___f_1430_ = lean_alloc_closure((void*)(l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1430_, 0, v_realize_1424_);
lean_closure_set(v___f_1430_, 1, v_inst_1421_);
v___x_1431_ = l___private_Lean_Meta_Basic_0__Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_373817412____hygCtx___hyg_12_;
v___x_1432_ = lean_st_ref_get(v_a_1428_);
v_env_1433_ = lean_ctor_get(v___x_1432_, 0);
lean_inc_ref(v_env_1433_);
lean_dec(v___x_1432_);
v___x_1434_ = l_Lean_Environment_areRealizationsEnabledForConst(v_env_1433_, v_forConst_1422_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; 
lean_dec_ref(v_env_1433_);
lean_dec_ref(v___f_1430_);
lean_dec_ref(v_key_1423_);
lean_dec(v_forConst_1422_);
lean_dec(v_inst_1421_);
lean_dec(v_inst_1420_);
lean_inc(v_a_1428_);
lean_inc_ref(v_a_1427_);
lean_inc(v_a_1426_);
lean_inc_ref(v_a_1425_);
v___x_1435_ = lean_apply_5(v_realize_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, lean_box(0));
return v___x_1435_;
}
else
{
uint8_t v___x_1436_; lean_object* v___x_1437_; lean_object* v_toCold_1438_; lean_object* v_ref_1439_; lean_object* v_fileName_1440_; lean_object* v_fileMap_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; uint16_t v___x_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
lean_dec_ref(v_realize_1424_);
v___x_1436_ = 0;
v___x_1437_ = lean_io_get_num_heartbeats();
v_toCold_1438_ = lean_ctor_get(v_a_1427_, 0);
v_ref_1439_ = lean_ctor_get(v_a_1427_, 2);
v_fileName_1440_ = lean_ctor_get(v_toCold_1438_, 0);
v_fileMap_1441_ = lean_ctor_get(v_toCold_1438_, 1);
v___x_1442_ = l_Lean_Options_empty;
v___x_1443_ = lean_unsigned_to_nat(1000u);
v___x_1444_ = lean_box(0);
v___x_1445_ = lean_box(0);
v___x_1446_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__0);
v___x_1447_ = l_Lean_firstFrontendMacroScope;
v___x_1448_ = lean_box(0);
v___x_1449_ = lean_unsigned_to_nat(0u);
v___x_1450_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__2);
lean_inc_ref(v_fileMap_1441_);
lean_inc_ref(v_fileName_1440_);
v___x_1451_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1451_, 0, v_fileName_1440_);
lean_ctor_set(v___x_1451_, 1, v_fileMap_1441_);
lean_ctor_set(v___x_1451_, 2, v___x_1442_);
lean_ctor_set(v___x_1451_, 3, v___x_1443_);
lean_ctor_set(v___x_1451_, 4, v___x_1444_);
lean_ctor_set(v___x_1451_, 5, v___x_1445_);
lean_ctor_set(v___x_1451_, 6, v___x_1437_);
lean_ctor_set(v___x_1451_, 7, v___x_1446_);
lean_ctor_set(v___x_1451_, 8, v___x_1444_);
lean_ctor_set(v___x_1451_, 9, v___x_1447_);
lean_ctor_set(v___x_1451_, 10, v___x_1448_);
lean_ctor_set(v___x_1451_, 11, v___x_1450_);
v___x_1452_ = lean_box(0);
v___x_1453_ = lean_uint16_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__3);
v___x_1454_ = 0;
v___x_1455_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1455_, 0, v___x_1451_);
lean_ctor_set(v___x_1455_, 1, v___x_1449_);
lean_ctor_set(v___x_1455_, 2, v___x_1452_);
lean_ctor_set_uint16(v___x_1455_, sizeof(void*)*3, v___x_1453_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*3 + 2, v___x_1436_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*3 + 3, v___x_1454_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*3 + 4, v___x_1436_);
v___x_1456_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_realizeValue_realizeAndReport___boxed), 5, 2);
lean_closure_set(v___x_1456_, 0, v___f_1430_);
lean_closure_set(v___x_1456_, 1, v___x_1455_);
v___x_1457_ = l_Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12(v_inst_1420_, v_env_1433_, v_forConst_1422_, v_key_1423_, v___x_1456_);
if (lean_ptr_tag(v___x_1457_) == 0)
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1509_; 
v_a_1458_ = lean_ctor_get(v___x_1457_, 0);
v_isSharedCheck_1509_ = !lean_is_exclusive(v___x_1457_);
if (v_isSharedCheck_1509_ == 0)
{
v___x_1460_ = v___x_1457_;
v_isShared_1461_ = v_isSharedCheck_1509_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1457_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1509_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1462_; 
v___x_1462_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1458_, v___x_1431_);
lean_dec(v_a_1458_);
if (lean_obj_tag(v___x_1462_) == 1)
{
lean_object* v_val_1463_; lean_object* v_res_x3f_1464_; lean_object* v_snap_x3f_1465_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v_snap_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; 
v_val_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc(v_val_1463_);
lean_dec_ref_known(v___x_1462_, 1);
v_res_x3f_1464_ = lean_ctor_get(v_val_1463_, 0);
lean_inc_ref(v_res_x3f_1464_);
v_snap_x3f_1465_ = lean_ctor_get(v_val_1463_, 1);
lean_inc(v_snap_x3f_1465_);
lean_dec(v_val_1463_);
if (lean_obj_tag(v_snap_x3f_1465_) == 1)
{
lean_object* v_val_1499_; lean_object* v___x_1500_; 
v_val_1499_ = lean_ctor_get(v_snap_x3f_1465_, 0);
lean_inc(v_val_1499_);
lean_dec_ref_known(v_snap_x3f_1465_, 1);
v___x_1500_ = l_Lean_Syntax_getRange_x3f(v_ref_1439_, v___x_1436_);
if (lean_obj_tag(v___x_1500_) == 1)
{
lean_object* v_val_1501_; lean_object* v_start_1502_; lean_object* v_stop_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
v_val_1501_ = lean_ctor_get(v___x_1500_, 0);
lean_inc(v_val_1501_);
lean_dec_ref_known(v___x_1500_, 1);
v_start_1502_ = lean_ctor_get(v_val_1501_, 0);
lean_inc(v_start_1502_);
v_stop_1503_ = lean_ctor_get(v_val_1501_, 1);
lean_inc(v_stop_1503_);
lean_dec(v_val_1501_);
lean_inc_ref_n(v_fileMap_1441_, 2);
v___x_1504_ = l_Lean_FileMap_toPosition(v_fileMap_1441_, v_start_1502_);
lean_dec(v_start_1502_);
v___x_1505_ = l_Lean_FileMap_toPosition(v_fileMap_1441_, v_stop_1503_);
lean_dec(v_stop_1503_);
v___x_1506_ = l___private_Lean_Meta_Basic_0__Lean_Meta_setAllDiagRanges(v_val_1499_, v___x_1504_, v___x_1505_);
v_snap_1484_ = v___x_1506_;
v___y_1485_ = v_a_1425_;
v___y_1486_ = v_a_1426_;
v___y_1487_ = v_a_1427_;
v___y_1488_ = v_a_1428_;
goto v___jp_1483_;
}
else
{
lean_dec(v___x_1500_);
v_snap_1484_ = v_val_1499_;
v___y_1485_ = v_a_1425_;
v___y_1486_ = v_a_1426_;
v___y_1487_ = v_a_1427_;
v___y_1488_ = v_a_1428_;
goto v___jp_1483_;
}
}
else
{
lean_dec(v_snap_x3f_1465_);
v___y_1467_ = v_a_1425_;
v___y_1468_ = v_a_1426_;
v___y_1469_ = v_a_1427_;
v___y_1470_ = v_a_1428_;
goto v___jp_1466_;
}
v___jp_1466_:
{
if (lean_ptr_tag(v_res_x3f_1464_) == 0)
{
lean_object* v_a_1471_; lean_object* v___x_1473_; 
lean_dec(v_inst_1421_);
v_a_1471_ = lean_ctor_get(v_res_x3f_1464_, 0);
lean_inc(v_a_1471_);
lean_dec_ref_known(v_res_x3f_1464_, 1);
if (v_isShared_1461_ == 0)
{
lean_ctor_set_tag(v___x_1460_, 1);
lean_ctor_set(v___x_1460_, 0, v_a_1471_);
v___x_1473_ = v___x_1460_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_a_1471_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
}
}
else
{
lean_object* v_a_1475_; lean_object* v___x_1476_; 
v_a_1475_ = lean_ctor_get(v_res_x3f_1464_, 0);
lean_inc(v_a_1475_);
lean_dec_ref_known(v_res_x3f_1464_, 1);
v___x_1476_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_a_1475_, v_inst_1421_);
lean_dec(v_inst_1421_);
lean_dec(v_a_1475_);
if (!lean_is_scalar(v___x_1476_))
{
lean_object* v_val_1479_; lean_object* v___x_1481_; 
v_val_1479_ = lean_ctor_get(v___x_1476_, 0);
lean_inc(v_val_1479_);
lean_dec_ref_known(v___x_1476_, 1);
if (v_isShared_1461_ == 0)
{
lean_ctor_set(v___x_1460_, 0, v_val_1479_);
v___x_1481_ = v___x_1460_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v_val_1479_);
v___x_1481_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
return v___x_1481_;
}
}
else
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
lean_del_object(v___x_1460_);
v___x_1477_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__6);
v___x_1478_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1477_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
return v___x_1478_;
}
}
}
v___jp_1483_:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1489_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_1448_, v_snap_1484_);
v___x_1490_ = l_Lean_Core_logSnapshotTask___redArg(v___x_1489_, v___y_1488_);
if (lean_ptr_tag(v___x_1490_) == 0)
{
lean_dec_ref_known(v___x_1490_, 1);
v___y_1467_ = v___y_1485_;
v___y_1468_ = v___y_1486_;
v___y_1469_ = v___y_1487_;
v___y_1470_ = v___y_1488_;
goto v___jp_1466_;
}
else
{
lean_object* v_a_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1498_; 
lean_dec_ref(v_res_x3f_1464_);
lean_del_object(v___x_1460_);
lean_dec(v_inst_1421_);
v_a_1491_ = lean_ctor_get(v___x_1490_, 0);
v_isSharedCheck_1498_ = !lean_is_exclusive(v___x_1490_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1493_ = v___x_1490_;
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_a_1491_);
lean_dec(v___x_1490_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
if (v_isShared_1494_ == 0)
{
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_a_1491_);
v___x_1496_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
return v___x_1496_;
}
}
}
}
}
else
{
lean_object* v___x_1507_; lean_object* v___x_1508_; 
lean_dec(v___x_1462_);
lean_del_object(v___x_1460_);
lean_dec(v_inst_1421_);
v___x_1507_ = lean_obj_once(&l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7, &l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7_once, _init_l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___closed__7);
v___x_1508_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v___x_1507_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_);
return v___x_1508_;
}
}
}
else
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1521_; 
lean_dec(v_inst_1421_);
v_a_1510_ = lean_ctor_get(v___x_1457_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1457_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1512_ = v___x_1457_;
v_isShared_1513_ = v_isSharedCheck_1521_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v___x_1457_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1521_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1519_; 
v___x_1514_ = lean_io_error_to_string(v_a_1510_);
v___x_1515_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
v___x_1516_ = l_Lean_MessageData_ofFormat(v___x_1515_);
lean_inc(v_ref_1439_);
v___x_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1517_, 0, v_ref_1439_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 0, v___x_1517_);
v___x_1519_ = v___x_1512_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1517_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg___boxed(lean_object* v_inst_1522_, lean_object* v_inst_1523_, lean_object* v_forConst_1524_, lean_object* v_key_1525_, lean_object* v_realize_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_){
_start:
{
lean_object* v_res_1532_; 
v_res_1532_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1522_, v_inst_1523_, v_forConst_1524_, v_key_1525_, v_realize_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_);
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
return v_res_1532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(lean_object* v_keys_1533_, lean_object* v_vals_1534_, lean_object* v_k_1535_, lean_object* v_miss_1536_, size_t v_i_1537_){
_start:
{
size_t v___x_1538_; uint8_t v___x_1539_; 
v___x_1538_ = lean_array_size(v_keys_1533_);
v___x_1539_ = lean_usize_dec_lt(v_i_1537_, v___x_1538_);
if (v___x_1539_ == 0)
{
lean_inc(v_miss_1536_);
return v_miss_1536_;
}
else
{
lean_object* v_key_1540_; uint8_t v___x_1541_; 
v_key_1540_ = lean_array_uget_borrowed(v_keys_1533_, v_i_1537_);
v___x_1541_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_k_1535_, v_key_1540_);
if (v___x_1541_ == 0)
{
size_t v___x_1542_; size_t v___x_1543_; 
v___x_1542_ = ((size_t)1ULL);
v___x_1543_ = lean_usize_add(v_i_1537_, v___x_1542_);
v_i_1537_ = v___x_1543_;
goto _start;
}
else
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = lean_array_uget_borrowed(v_vals_1534_, v_i_1537_);
lean_inc(v___x_1545_);
v___x_1546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1545_);
return v___x_1546_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg___boxed(lean_object* v_keys_1547_, lean_object* v_vals_1548_, lean_object* v_k_1549_, lean_object* v_miss_1550_, lean_object* v_i_1551_){
_start:
{
size_t v_i_boxed_1552_; lean_object* v_res_1553_; 
v_i_boxed_1552_ = lean_unbox_usize(v_i_1551_);
lean_dec(v_i_1551_);
v_res_1553_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_1547_, v_vals_1548_, v_k_1549_, v_miss_1550_, v_i_boxed_1552_);
lean_dec(v_miss_1550_);
lean_dec_ref(v_k_1549_);
lean_dec_ref(v_vals_1548_);
lean_dec_ref(v_keys_1547_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(lean_object* v_x_1554_, size_t v_x_1555_, lean_object* v_x_1556_){
_start:
{
if (lean_ptr_tag(v_x_1554_) == 0)
{
lean_object* v_es_1557_; lean_object* v___x_1558_; size_t v___x_1559_; size_t v___x_1560_; lean_object* v_j_1561_; lean_object* v___x_1562_; 
v_es_1557_ = lean_ctor_get(v_x_1554_, 0);
v___x_1558_ = lean_box(2);
v___x_1559_ = ((size_t)31ULL);
v___x_1560_ = lean_usize_land(v_x_1555_, v___x_1559_);
v_j_1561_ = lean_usize_to_nat(v___x_1560_);
v___x_1562_ = lean_array_get_borrowed(v___x_1558_, v_es_1557_, v_j_1561_);
lean_dec(v_j_1561_);
switch(lean_obj_tag(v___x_1562_))
{
case 0:
{
lean_object* v_key_1563_; lean_object* v_val_1564_; uint8_t v___x_1565_; 
v_key_1563_ = lean_ctor_get(v___x_1562_, 0);
v_val_1564_ = lean_ctor_get(v___x_1562_, 1);
v___x_1565_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1556_, v_key_1563_);
if (v___x_1565_ == 0)
{
lean_object* v___x_1566_; 
v___x_1566_ = lean_box(0);
return v___x_1566_;
}
else
{
lean_object* v___x_1567_; 
lean_inc(v_val_1564_);
v___x_1567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1567_, 0, v_val_1564_);
return v___x_1567_;
}
}
case 1:
{
lean_object* v_node_1568_; size_t v___x_1569_; size_t v___x_1570_; 
v_node_1568_ = lean_ctor_get(v___x_1562_, 0);
v___x_1569_ = ((size_t)5ULL);
v___x_1570_ = lean_usize_shift_right(v_x_1555_, v___x_1569_);
v_x_1554_ = v_node_1568_;
v_x_1555_ = v___x_1570_;
goto _start;
}
case 2:
{
lean_object* v___x_1572_; 
v___x_1572_ = lean_box(0);
return v___x_1572_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1573_; lean_object* v_vs_1574_; lean_object* v___x_1575_; size_t v_i_1576_; lean_object* v___x_1577_; 
v_ks_1573_ = lean_ctor_get(v_x_1554_, 0);
v_vs_1574_ = lean_ctor_get(v_x_1554_, 1);
v___x_1575_ = lean_box(0);
v_i_1576_ = ((size_t)0ULL);
v___x_1577_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_ks_1573_, v_vs_1574_, v_x_1556_, v___x_1575_, v_i_1576_);
return v___x_1577_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg___boxed(lean_object* v_x_1578_, lean_object* v_x_1579_, lean_object* v_x_1580_){
_start:
{
size_t v_x_11188__boxed_1581_; lean_object* v_res_1582_; 
v_x_11188__boxed_1581_ = lean_unbox_usize(v_x_1579_);
lean_dec(v_x_1579_);
v_res_1582_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1578_, v_x_11188__boxed_1581_, v_x_1580_);
lean_dec_ref(v_x_1580_);
lean_dec_ref(v_x_1578_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(lean_object* v_x_1583_, lean_object* v_x_1584_){
_start:
{
uint64_t v_configKey_1585_; lean_object* v_expr_1586_; lean_object* v_nargs_x3f_1587_; uint64_t v___x_1588_; uint64_t v___y_1590_; 
v_configKey_1585_ = lean_ctor_get_uint64(v_x_1584_, sizeof(void*)*2);
v_expr_1586_ = lean_ctor_get(v_x_1584_, 0);
v_nargs_x3f_1587_ = lean_ctor_get(v_x_1584_, 1);
v___x_1588_ = l_Lean_Expr_hash(v_expr_1586_);
if (!lean_is_scalar(v_nargs_x3f_1587_))
{
lean_object* v_val_1596_; uint64_t v___x_1597_; uint64_t v___x_1598_; uint64_t v___x_1599_; 
v_val_1596_ = lean_ctor_get(v_nargs_x3f_1587_, 0);
v___x_1597_ = lean_uint64_of_nat(v_val_1596_);
v___x_1598_ = 13ULL;
v___x_1599_ = lean_uint64_mix_hash(v___x_1597_, v___x_1598_);
v___y_1590_ = v___x_1599_;
goto v___jp_1589_;
}
else
{
uint64_t v___x_1595_; 
v___x_1595_ = 11ULL;
v___y_1590_ = v___x_1595_;
goto v___jp_1589_;
}
v___jp_1589_:
{
uint64_t v___x_1591_; uint64_t v___x_1592_; size_t v___x_1593_; lean_object* v___x_1594_; 
v___x_1591_ = lean_uint64_mix_hash(v___x_1588_, v___y_1590_);
v___x_1592_ = lean_uint64_mix_hash(v_configKey_1585_, v___x_1591_);
v___x_1593_ = lean_uint64_to_usize(v___x_1592_);
v___x_1594_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_1583_, v___x_1593_, v_x_1584_);
return v___x_1594_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg___boxed(lean_object* v_x_1600_, lean_object* v_x_1601_){
_start:
{
lean_object* v_res_1602_; 
v_res_1602_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1600_, v_x_1601_);
lean_dec_ref(v_x_1601_);
lean_dec_ref(v_x_1600_);
return v_res_1602_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(lean_object* v_x_1603_, lean_object* v_x_1604_, lean_object* v_x_1605_, lean_object* v_x_1606_){
_start:
{
lean_object* v_ks_1607_; lean_object* v_vs_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1632_; 
v_ks_1607_ = lean_ctor_get(v_x_1603_, 0);
v_vs_1608_ = lean_ctor_get(v_x_1603_, 1);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_x_1603_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1610_ = v_x_1603_;
v_isShared_1611_ = v_isSharedCheck_1632_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_vs_1608_);
lean_inc(v_ks_1607_);
lean_dec(v_x_1603_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1632_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1612_; uint8_t v___x_1613_; 
v___x_1612_ = lean_array_get_size(v_ks_1607_);
v___x_1613_ = lean_nat_dec_lt(v_x_1604_, v___x_1612_);
if (v___x_1613_ == 0)
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1617_; 
lean_dec(v_x_1604_);
v___x_1614_ = lean_array_push(v_ks_1607_, v_x_1605_);
v___x_1615_ = lean_array_push(v_vs_1608_, v_x_1606_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 1, v___x_1615_);
lean_ctor_set(v___x_1610_, 0, v___x_1614_);
v___x_1617_ = v___x_1610_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1614_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v___x_1615_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
else
{
lean_object* v_k_x27_1619_; uint8_t v___x_1620_; 
v_k_x27_1619_ = lean_array_fget_borrowed(v_ks_1607_, v_x_1604_);
v___x_1620_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1605_, v_k_x27_1619_);
if (v___x_1620_ == 0)
{
lean_object* v___x_1622_; 
if (v_isShared_1611_ == 0)
{
v___x_1622_ = v___x_1610_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_ks_1607_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_vs_1608_);
v___x_1622_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1623_ = lean_unsigned_to_nat(1u);
v___x_1624_ = lean_nat_add(v_x_1604_, v___x_1623_);
lean_dec(v_x_1604_);
v_x_1603_ = v___x_1622_;
v_x_1604_ = v___x_1624_;
goto _start;
}
}
else
{
lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
v___x_1627_ = lean_array_fset(v_ks_1607_, v_x_1604_, v_x_1605_);
v___x_1628_ = lean_array_fset(v_vs_1608_, v_x_1604_, v_x_1606_);
lean_dec(v_x_1604_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 1, v___x_1628_);
lean_ctor_set(v___x_1610_, 0, v___x_1627_);
v___x_1630_ = v___x_1610_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v___x_1627_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(lean_object* v_n_1633_, lean_object* v_k_1634_, lean_object* v_v_1635_){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1636_ = lean_unsigned_to_nat(0u);
v___x_1637_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_n_1633_, v___x_1636_, v_k_1634_, v_v_1635_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(lean_object* v_x_1638_, size_t v_x_1639_, size_t v_x_1640_, lean_object* v_x_1641_, lean_object* v_x_1642_){
_start:
{
if (lean_ptr_tag(v_x_1638_) == 0)
{
lean_object* v_es_1643_; size_t v___x_1644_; size_t v___x_1645_; lean_object* v_j_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v_es_1643_ = lean_ctor_get(v_x_1638_, 0);
v___x_1644_ = ((size_t)31ULL);
v___x_1645_ = lean_usize_land(v_x_1639_, v___x_1644_);
v_j_1646_ = lean_usize_to_nat(v___x_1645_);
v___x_1647_ = lean_array_get_size(v_es_1643_);
v___x_1648_ = lean_nat_dec_lt(v_j_1646_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_dec(v_j_1646_);
lean_dec(v_x_1642_);
lean_dec_ref(v_x_1641_);
return v_x_1638_;
}
else
{
lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1688_; 
lean_inc_ref(v_es_1643_);
v_isSharedCheck_1688_ = !lean_is_exclusive(v_x_1638_);
if (v_isSharedCheck_1688_ == 0)
{
lean_object* v_unused_1689_; 
v_unused_1689_ = lean_ctor_get(v_x_1638_, 0);
lean_dec(v_unused_1689_);
v___x_1650_ = v_x_1638_;
v_isShared_1651_ = v_isSharedCheck_1688_;
goto v_resetjp_1649_;
}
else
{
lean_dec(v_x_1638_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1688_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v_xs_1652_; lean_object* v_v_1653_; lean_object* v___x_1654_; lean_object* v_xs_x27_1655_; lean_object* v___y_1657_; 
v_xs_1652_ = lean_ensure_exclusive_array(v_es_1643_);
v_v_1653_ = lean_array_fget_borrowed(v_xs_1652_, v_j_1646_);
v___x_1654_ = lean_box(0);
v_xs_x27_1655_ = lean_array_fset_exclusive_no_dec(v_xs_1652_, v_j_1646_, v___x_1654_);
switch(lean_obj_tag(v_v_1653_))
{
case 0:
{
lean_object* v_key_1662_; lean_object* v_val_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1673_; 
v_key_1662_ = lean_ctor_get(v_v_1653_, 0);
v_val_1663_ = lean_ctor_get(v_v_1653_, 1);
v_isSharedCheck_1673_ = !lean_is_exclusive(v_v_1653_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1665_ = v_v_1653_;
v_isShared_1666_ = v_isSharedCheck_1673_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_val_1663_);
lean_inc(v_key_1662_);
lean_dec(v_v_1653_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1673_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
uint8_t v___x_1667_; 
v___x_1667_ = l_Lean_Meta_instBEqInfoCacheKey_beq(v_x_1641_, v_key_1662_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1668_; lean_object* v___x_1669_; 
lean_del_object(v___x_1665_);
v___x_1668_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1662_, v_val_1663_, v_x_1641_, v_x_1642_);
v___x_1669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1668_);
v___y_1657_ = v___x_1669_;
goto v___jp_1656_;
}
else
{
lean_object* v___x_1671_; 
lean_dec(v_val_1663_);
lean_dec(v_key_1662_);
if (v_isShared_1666_ == 0)
{
lean_ctor_set(v___x_1665_, 1, v_x_1642_);
lean_ctor_set(v___x_1665_, 0, v_x_1641_);
v___x_1671_ = v___x_1665_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v_x_1641_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_x_1642_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
v___y_1657_ = v___x_1671_;
goto v___jp_1656_;
}
}
}
}
case 1:
{
lean_object* v_node_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1686_; 
v_node_1674_ = lean_ctor_get(v_v_1653_, 0);
v_isSharedCheck_1686_ = !lean_is_exclusive(v_v_1653_);
if (v_isSharedCheck_1686_ == 0)
{
v___x_1676_ = v_v_1653_;
v_isShared_1677_ = v_isSharedCheck_1686_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_node_1674_);
lean_dec(v_v_1653_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1686_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
size_t v___x_1678_; size_t v___x_1679_; size_t v___x_1680_; size_t v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1684_; 
v___x_1678_ = ((size_t)5ULL);
v___x_1679_ = lean_usize_shift_right(v_x_1639_, v___x_1678_);
v___x_1680_ = ((size_t)1ULL);
v___x_1681_ = lean_usize_add(v_x_1640_, v___x_1680_);
v___x_1682_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_node_1674_, v___x_1679_, v___x_1681_, v_x_1641_, v_x_1642_);
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 0, v___x_1682_);
v___x_1684_ = v___x_1676_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v___x_1682_);
v___x_1684_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
v___y_1657_ = v___x_1684_;
goto v___jp_1656_;
}
}
}
case 2:
{
lean_object* v___x_1687_; 
v___x_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1687_, 0, v_x_1641_);
lean_ctor_set(v___x_1687_, 1, v_x_1642_);
v___y_1657_ = v___x_1687_;
goto v___jp_1656_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1656_:
{
lean_object* v___x_1658_; lean_object* v___x_1660_; 
v___x_1658_ = lean_array_fset(v_xs_x27_1655_, v_j_1646_, v___y_1657_);
lean_dec(v_j_1646_);
if (v_isShared_1651_ == 0)
{
lean_ctor_set(v___x_1650_, 0, v___x_1658_);
v___x_1660_ = v___x_1650_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v___x_1658_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
}
}
else
{
lean_object* v_ks_1690_; lean_object* v_vs_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1709_; 
v_ks_1690_ = lean_ctor_get(v_x_1638_, 0);
v_vs_1691_ = lean_ctor_get(v_x_1638_, 1);
v_isSharedCheck_1709_ = !lean_is_exclusive(v_x_1638_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1693_ = v_x_1638_;
v_isShared_1694_ = v_isSharedCheck_1709_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_vs_1691_);
lean_inc(v_ks_1690_);
lean_dec(v_x_1638_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1709_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1696_; 
if (v_isShared_1694_ == 0)
{
v___x_1696_ = v___x_1693_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_ks_1690_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v_vs_1691_);
v___x_1696_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
lean_object* v_newNode_1697_; size_t v___x_1698_; uint8_t v___x_1699_; 
v_newNode_1697_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v___x_1696_, v_x_1641_, v_x_1642_);
v___x_1698_ = ((size_t)7ULL);
v___x_1699_ = lean_usize_dec_le(v___x_1698_, v_x_1640_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v___x_1700_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1697_);
v___x_1701_ = lean_unsigned_to_nat(4u);
v___x_1702_ = lean_nat_dec_lt(v___x_1700_, v___x_1701_);
lean_dec(v___x_1700_);
if (v___x_1702_ == 0)
{
lean_object* v_ks_1703_; lean_object* v_vs_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v_ks_1703_ = lean_ctor_get(v_newNode_1697_, 0);
lean_inc_ref(v_ks_1703_);
v_vs_1704_ = lean_ctor_get(v_newNode_1697_, 1);
lean_inc_ref(v_vs_1704_);
lean_dec_ref(v_newNode_1697_);
v___x_1705_ = lean_unsigned_to_nat(0u);
v___x_1706_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg___closed__0);
v___x_1707_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_x_1640_, v_ks_1703_, v_vs_1704_, v___x_1705_, v___x_1706_);
lean_dec_ref(v_vs_1704_);
lean_dec_ref(v_ks_1703_);
return v___x_1707_;
}
else
{
return v_newNode_1697_;
}
}
else
{
return v_newNode_1697_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(size_t v_depth_1710_, lean_object* v_keys_1711_, lean_object* v_vals_1712_, lean_object* v_i_1713_, lean_object* v_entries_1714_){
_start:
{
lean_object* v___x_1715_; uint8_t v___x_1716_; 
v___x_1715_ = lean_array_get_size(v_keys_1711_);
v___x_1716_ = lean_nat_dec_lt(v_i_1713_, v___x_1715_);
if (v___x_1716_ == 0)
{
lean_dec(v_i_1713_);
return v_entries_1714_;
}
else
{
lean_object* v_k_1717_; uint64_t v_configKey_1718_; lean_object* v_expr_1719_; lean_object* v_nargs_x3f_1720_; lean_object* v_v_1721_; uint64_t v___x_1722_; uint64_t v___y_1724_; 
v_k_1717_ = lean_array_fget_borrowed(v_keys_1711_, v_i_1713_);
v_configKey_1718_ = lean_ctor_get_uint64(v_k_1717_, sizeof(void*)*2);
v_expr_1719_ = lean_ctor_get(v_k_1717_, 0);
v_nargs_x3f_1720_ = lean_ctor_get(v_k_1717_, 1);
v_v_1721_ = lean_array_fget_borrowed(v_vals_1712_, v_i_1713_);
v___x_1722_ = l_Lean_Expr_hash(v_expr_1719_);
if (!lean_is_scalar(v_nargs_x3f_1720_))
{
lean_object* v_val_1738_; uint64_t v___x_1739_; uint64_t v___x_1740_; uint64_t v___x_1741_; 
v_val_1738_ = lean_ctor_get(v_nargs_x3f_1720_, 0);
v___x_1739_ = lean_uint64_of_nat(v_val_1738_);
v___x_1740_ = 13ULL;
v___x_1741_ = lean_uint64_mix_hash(v___x_1739_, v___x_1740_);
v___y_1724_ = v___x_1741_;
goto v___jp_1723_;
}
else
{
uint64_t v___x_1737_; 
v___x_1737_ = 11ULL;
v___y_1724_ = v___x_1737_;
goto v___jp_1723_;
}
v___jp_1723_:
{
uint64_t v___x_1725_; uint64_t v___x_1726_; size_t v_h_1727_; size_t v___x_1728_; lean_object* v___x_1729_; size_t v___x_1730_; size_t v___x_1731_; size_t v___x_1732_; size_t v_h_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1725_ = lean_uint64_mix_hash(v___x_1722_, v___y_1724_);
v___x_1726_ = lean_uint64_mix_hash(v_configKey_1718_, v___x_1725_);
v_h_1727_ = lean_uint64_to_usize(v___x_1726_);
v___x_1728_ = ((size_t)5ULL);
v___x_1729_ = lean_unsigned_to_nat(1u);
v___x_1730_ = ((size_t)1ULL);
v___x_1731_ = lean_usize_sub(v_depth_1710_, v___x_1730_);
v___x_1732_ = lean_usize_mul(v___x_1728_, v___x_1731_);
v_h_1733_ = lean_usize_shift_right(v_h_1727_, v___x_1732_);
v___x_1734_ = lean_nat_add(v_i_1713_, v___x_1729_);
lean_dec(v_i_1713_);
lean_inc(v_v_1721_);
lean_inc(v_k_1717_);
v___x_1735_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_entries_1714_, v_h_1733_, v_depth_1710_, v_k_1717_, v_v_1721_);
v_i_1713_ = v___x_1734_;
v_entries_1714_ = v___x_1735_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg___boxed(lean_object* v_depth_1742_, lean_object* v_keys_1743_, lean_object* v_vals_1744_, lean_object* v_i_1745_, lean_object* v_entries_1746_){
_start:
{
size_t v_depth_boxed_1747_; lean_object* v_res_1748_; 
v_depth_boxed_1747_ = lean_unbox_usize(v_depth_1742_);
lean_dec(v_depth_1742_);
v_res_1748_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_boxed_1747_, v_keys_1743_, v_vals_1744_, v_i_1745_, v_entries_1746_);
lean_dec_ref(v_vals_1744_);
lean_dec_ref(v_keys_1743_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg___boxed(lean_object* v_x_1749_, lean_object* v_x_1750_, lean_object* v_x_1751_, lean_object* v_x_1752_, lean_object* v_x_1753_){
_start:
{
size_t v_x_11358__boxed_1754_; size_t v_x_11359__boxed_1755_; lean_object* v_res_1756_; 
v_x_11358__boxed_1754_ = lean_unbox_usize(v_x_1750_);
lean_dec(v_x_1750_);
v_x_11359__boxed_1755_ = lean_unbox_usize(v_x_1751_);
lean_dec(v_x_1751_);
v_res_1756_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1749_, v_x_11358__boxed_1754_, v_x_11359__boxed_1755_, v_x_1752_, v_x_1753_);
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(lean_object* v_x_1757_, lean_object* v_x_1758_, lean_object* v_x_1759_){
_start:
{
uint64_t v_configKey_1760_; lean_object* v_expr_1761_; lean_object* v_nargs_x3f_1762_; uint64_t v___x_1763_; uint64_t v___y_1765_; 
v_configKey_1760_ = lean_ctor_get_uint64(v_x_1758_, sizeof(void*)*2);
v_expr_1761_ = lean_ctor_get(v_x_1758_, 0);
v_nargs_x3f_1762_ = lean_ctor_get(v_x_1758_, 1);
v___x_1763_ = l_Lean_Expr_hash(v_expr_1761_);
if (!lean_is_scalar(v_nargs_x3f_1762_))
{
lean_object* v_val_1772_; uint64_t v___x_1773_; uint64_t v___x_1774_; uint64_t v___x_1775_; 
v_val_1772_ = lean_ctor_get(v_nargs_x3f_1762_, 0);
v___x_1773_ = lean_uint64_of_nat(v_val_1772_);
v___x_1774_ = 13ULL;
v___x_1775_ = lean_uint64_mix_hash(v___x_1773_, v___x_1774_);
v___y_1765_ = v___x_1775_;
goto v___jp_1764_;
}
else
{
uint64_t v___x_1771_; 
v___x_1771_ = 11ULL;
v___y_1765_ = v___x_1771_;
goto v___jp_1764_;
}
v___jp_1764_:
{
uint64_t v___x_1766_; uint64_t v___x_1767_; size_t v___x_1768_; size_t v___x_1769_; lean_object* v___x_1770_; 
v___x_1766_ = lean_uint64_mix_hash(v___x_1763_, v___y_1765_);
v___x_1767_ = lean_uint64_mix_hash(v_configKey_1760_, v___x_1766_);
v___x_1768_ = lean_uint64_to_usize(v___x_1767_);
v___x_1769_ = ((size_t)1ULL);
v___x_1770_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1757_, v___x_1768_, v___x_1769_, v_x_1758_, v_x_1759_);
return v___x_1770_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(lean_object* v_x_1776_){
_start:
{
if (!lean_is_scalar(v_x_1776_))
{
lean_object* v_head_1778_; lean_object* v_tail_1779_; uint8_t v___x_1780_; 
v_head_1778_ = lean_ctor_get(v_x_1776_, 0);
v_tail_1779_ = lean_ctor_get(v_x_1776_, 1);
v___x_1780_ = l_Lean_Level_hasMVar(v_head_1778_);
if (v___x_1780_ == 0)
{
v_x_1776_ = v_tail_1779_;
goto _start;
}
else
{
return v___x_1780_;
}
}
else
{
uint8_t v___x_1777_; 
v___x_1777_ = 0;
return v___x_1777_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8___boxed(lean_object* v_x_1782_){
_start:
{
uint8_t v_res_1783_; lean_object* v_r_1784_; 
v_res_1783_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_x_1782_);
lean_dec(v_x_1782_);
v_r_1784_ = lean_box(v_res_1783_);
return v_r_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(lean_object* v_fn_1787_, lean_object* v_maxArgs_x3f_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v___f_1794_; lean_object* v___f_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___f_1794_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___closed__0));
lean_inc_n(v_maxArgs_x3f_1788_, 2);
lean_inc_ref_n(v_fn_1787_, 2);
v___f_1795_ = lean_alloc_closure((void*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1___boxed), 8, 3);
lean_closure_set(v___f_1795_, 0, v_fn_1787_);
lean_closure_set(v___f_1795_, 1, v_maxArgs_x3f_1788_);
lean_closure_set(v___f_1795_, 2, v___f_1794_);
v___x_1796_ = ((lean_object*)(l___private_Lean_Meta_FunInfo_0__Lean_Meta_instImpl_00___x40_Lean_Meta_FunInfo_117766202____hygCtx___hyg_44_));
v___x_1797_ = l_Lean_Meta_instImpl_00___x40_Lean_Meta_Basic_383016249____hygCtx___hyg_23_;
v___x_1798_ = l_Lean_Meta_mkInfoCacheKey___redArg(v_fn_1787_, v_maxArgs_x3f_1788_, v_a_1789_);
if (lean_ptr_tag(v___x_1798_) == 0)
{
lean_object* v_a_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1862_; 
v_a_1799_ = lean_ctor_get(v___x_1798_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1798_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1801_ = v___x_1798_;
v_isShared_1802_ = v_isSharedCheck_1862_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_a_1799_);
lean_dec(v___x_1798_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1862_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v_finfo_1804_; lean_object* v___y_1805_; lean_object* v___x_1840_; lean_object* v_cache_1841_; lean_object* v_funInfo_1842_; lean_object* v___x_1843_; 
v___x_1840_ = lean_st_ref_get(v_a_1790_);
v_cache_1841_ = lean_ctor_get(v___x_1840_, 1);
lean_inc_ref(v_cache_1841_);
lean_dec(v___x_1840_);
v_funInfo_1842_ = lean_ctor_get(v_cache_1841_, 1);
lean_inc_ref(v_funInfo_1842_);
lean_dec_ref(v_cache_1841_);
v___x_1843_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_funInfo_1842_, v_a_1799_);
lean_dec_ref(v_funInfo_1842_);
if (!lean_is_scalar(v___x_1843_))
{
lean_object* v_val_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1861_; 
lean_del_object(v___x_1801_);
lean_dec(v_a_1799_);
lean_dec_ref(v___f_1795_);
lean_dec(v_maxArgs_x3f_1788_);
lean_dec_ref(v_fn_1787_);
v_val_1854_ = lean_ctor_get(v___x_1843_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1856_ = v___x_1843_;
v_isShared_1857_ = v_isSharedCheck_1861_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_val_1854_);
lean_dec(v___x_1843_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1861_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1859_; 
if (v_isShared_1857_ == 0)
{
lean_ctor_set_tag(v___x_1856_, 0);
v___x_1859_ = v___x_1856_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_val_1854_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
}
else
{
if (lean_ptr_tag(v_fn_1787_) == 4)
{
lean_object* v_declName_1844_; lean_object* v_us_1845_; uint8_t v___x_1846_; 
v_declName_1844_ = lean_ctor_get(v_fn_1787_, 0);
v_us_1845_ = lean_ctor_get(v_fn_1787_, 1);
v___x_1846_ = l_List_any___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__8(v_us_1845_);
if (v___x_1846_ == 0)
{
lean_object* v___x_1847_; lean_object* v___x_1848_; 
lean_inc(v_us_1845_);
lean_inc_n(v_declName_1844_, 2);
lean_dec_ref_known(v_fn_1787_, 2);
v___x_1847_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1847_, 0, v_declName_1844_);
lean_ctor_set(v___x_1847_, 1, v_us_1845_);
lean_ctor_set(v___x_1847_, 2, v_maxArgs_x3f_1788_);
v___x_1848_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v___x_1796_, v___x_1797_, v_declName_1844_, v___x_1847_, v___f_1795_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
if (lean_ptr_tag(v___x_1848_) == 0)
{
lean_object* v_a_1849_; 
v_a_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_a_1849_);
lean_dec_ref_known(v___x_1848_, 1);
v_finfo_1804_ = v_a_1849_;
v___y_1805_ = v_a_1790_;
goto v___jp_1803_;
}
else
{
lean_del_object(v___x_1801_);
lean_dec(v_a_1799_);
return v___x_1848_;
}
}
else
{
lean_object* v___x_1850_; 
lean_dec_ref(v___f_1795_);
lean_inc_ref(v_a_1789_);
v___x_1850_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1787_, v_maxArgs_x3f_1788_, v___f_1794_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
if (lean_ptr_tag(v___x_1850_) == 0)
{
lean_object* v_a_1851_; 
v_a_1851_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_a_1851_);
lean_dec_ref_known(v___x_1850_, 1);
v_finfo_1804_ = v_a_1851_;
v___y_1805_ = v_a_1790_;
goto v___jp_1803_;
}
else
{
lean_del_object(v___x_1801_);
lean_dec(v_a_1799_);
return v___x_1850_;
}
}
}
else
{
lean_object* v___x_1852_; 
lean_dec_ref(v___f_1795_);
lean_inc_ref(v_a_1789_);
v___x_1852_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___lam__1(v_fn_1787_, v_maxArgs_x3f_1788_, v___f_1794_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
if (lean_ptr_tag(v___x_1852_) == 0)
{
lean_object* v_a_1853_; 
v_a_1853_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_a_1853_);
lean_dec_ref_known(v___x_1852_, 1);
v_finfo_1804_ = v_a_1853_;
v___y_1805_ = v_a_1790_;
goto v___jp_1803_;
}
else
{
lean_del_object(v___x_1801_);
lean_dec(v_a_1799_);
return v___x_1852_;
}
}
}
v___jp_1803_:
{
lean_object* v___x_1806_; lean_object* v_cache_1807_; lean_object* v_mctx_1808_; lean_object* v_zetaDeltaFVarIds_1809_; lean_object* v_postponed_1810_; lean_object* v_diag_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1839_; 
v___x_1806_ = lean_st_ref_take(v___y_1805_);
v_cache_1807_ = lean_ctor_get(v___x_1806_, 1);
v_mctx_1808_ = lean_ctor_get(v___x_1806_, 0);
v_zetaDeltaFVarIds_1809_ = lean_ctor_get(v___x_1806_, 2);
v_postponed_1810_ = lean_ctor_get(v___x_1806_, 3);
v_diag_1811_ = lean_ctor_get(v___x_1806_, 4);
v_isSharedCheck_1839_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1839_ == 0)
{
v___x_1813_ = v___x_1806_;
v_isShared_1814_ = v_isSharedCheck_1839_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_diag_1811_);
lean_inc(v_postponed_1810_);
lean_inc(v_zetaDeltaFVarIds_1809_);
lean_inc(v_cache_1807_);
lean_inc(v_mctx_1808_);
lean_dec(v___x_1806_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1839_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v_inferType_1815_; lean_object* v_funInfo_1816_; lean_object* v_synthInstance_1817_; lean_object* v_whnf_1818_; lean_object* v_defEqTrans_1819_; lean_object* v_defEqPerm_1820_; lean_object* v_unfold_1821_; lean_object* v_noIota_1822_; lean_object* v_noSmartUnfolding_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1838_; 
v_inferType_1815_ = lean_ctor_get(v_cache_1807_, 0);
v_funInfo_1816_ = lean_ctor_get(v_cache_1807_, 1);
v_synthInstance_1817_ = lean_ctor_get(v_cache_1807_, 2);
v_whnf_1818_ = lean_ctor_get(v_cache_1807_, 3);
v_defEqTrans_1819_ = lean_ctor_get(v_cache_1807_, 4);
v_defEqPerm_1820_ = lean_ctor_get(v_cache_1807_, 5);
v_unfold_1821_ = lean_ctor_get(v_cache_1807_, 6);
v_noIota_1822_ = lean_ctor_get(v_cache_1807_, 7);
v_noSmartUnfolding_1823_ = lean_ctor_get(v_cache_1807_, 8);
v_isSharedCheck_1838_ = !lean_is_exclusive(v_cache_1807_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1825_ = v_cache_1807_;
v_isShared_1826_ = v_isSharedCheck_1838_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_noSmartUnfolding_1823_);
lean_inc(v_noIota_1822_);
lean_inc(v_unfold_1821_);
lean_inc(v_defEqPerm_1820_);
lean_inc(v_defEqTrans_1819_);
lean_inc(v_whnf_1818_);
lean_inc(v_synthInstance_1817_);
lean_inc(v_funInfo_1816_);
lean_inc(v_inferType_1815_);
lean_dec(v_cache_1807_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1838_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; lean_object* v___x_1829_; 
lean_inc_ref(v_finfo_1804_);
v___x_1827_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_funInfo_1816_, v_a_1799_, v_finfo_1804_);
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 1, v___x_1827_);
v___x_1829_ = v___x_1825_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_inferType_1815_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v___x_1827_);
lean_ctor_set(v_reuseFailAlloc_1837_, 2, v_synthInstance_1817_);
lean_ctor_set(v_reuseFailAlloc_1837_, 3, v_whnf_1818_);
lean_ctor_set(v_reuseFailAlloc_1837_, 4, v_defEqTrans_1819_);
lean_ctor_set(v_reuseFailAlloc_1837_, 5, v_defEqPerm_1820_);
lean_ctor_set(v_reuseFailAlloc_1837_, 6, v_unfold_1821_);
lean_ctor_set(v_reuseFailAlloc_1837_, 7, v_noIota_1822_);
lean_ctor_set(v_reuseFailAlloc_1837_, 8, v_noSmartUnfolding_1823_);
v___x_1829_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___x_1831_; 
if (v_isShared_1814_ == 0)
{
lean_ctor_set(v___x_1813_, 1, v___x_1829_);
v___x_1831_ = v___x_1813_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v_mctx_1808_);
lean_ctor_set(v_reuseFailAlloc_1836_, 1, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1836_, 2, v_zetaDeltaFVarIds_1809_);
lean_ctor_set(v_reuseFailAlloc_1836_, 3, v_postponed_1810_);
lean_ctor_set(v_reuseFailAlloc_1836_, 4, v_diag_1811_);
v___x_1831_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = lean_st_ref_put(v___y_1805_, v___x_1831_);
if (v_isShared_1802_ == 0)
{
lean_ctor_set(v___x_1801_, 0, v_finfo_1804_);
v___x_1834_ = v___x_1801_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_finfo_1804_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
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
lean_object* v_a_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1870_; 
lean_dec_ref(v___f_1795_);
lean_dec(v_maxArgs_x3f_1788_);
lean_dec_ref(v_fn_1787_);
v_a_1863_ = lean_ctor_get(v___x_1798_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v___x_1798_);
if (v_isSharedCheck_1870_ == 0)
{
v___x_1865_ = v___x_1798_;
v_isShared_1866_ = v_isSharedCheck_1870_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_a_1863_);
lean_dec(v___x_1798_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1870_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1868_; 
if (v_isShared_1866_ == 0)
{
v___x_1868_ = v___x_1865_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v_a_1863_);
v___x_1868_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
return v___x_1868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux___boxed(lean_object* v_fn_1871_, lean_object* v_maxArgs_x3f_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_1871_, v_maxArgs_x3f_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_);
lean_dec(v_a_1876_);
lean_dec_ref(v_a_1875_);
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(lean_object* v_upperBound_1879_, lean_object* v_val_1880_, lean_object* v___y_1881_, lean_object* v_fvars_1882_, lean_object* v_next_1883_, lean_object* v_upperBound_1884_, lean_object* v_inst_1885_, lean_object* v_R_1886_, lean_object* v_a_1887_, lean_object* v_b_1888_, lean_object* v_c_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___redArg(v_upperBound_1879_, v_val_1880_, v___y_1881_, v_fvars_1882_, v_next_1883_, v_upperBound_1884_, v_a_1887_, v_b_1888_, v___y_1890_, v___y_1891_, v___y_1892_, v___y_1893_);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2___boxed(lean_object* v_upperBound_1896_, lean_object* v_val_1897_, lean_object* v___y_1898_, lean_object* v_fvars_1899_, lean_object* v_next_1900_, lean_object* v_upperBound_1901_, lean_object* v_inst_1902_, lean_object* v_R_1903_, lean_object* v_a_1904_, lean_object* v_b_1905_, lean_object* v_c_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_res_1912_; 
v_res_1912_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__2(v_upperBound_1896_, v_val_1897_, v___y_1898_, v_fvars_1899_, v_next_1900_, v_upperBound_1901_, v_inst_1902_, v_R_1903_, v_a_1904_, v_b_1905_, v_c_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec(v_upperBound_1901_);
lean_dec(v_next_1900_);
lean_dec_ref(v_fvars_1899_);
lean_dec_ref(v___y_1898_);
lean_dec_ref(v_val_1897_);
lean_dec(v_upperBound_1896_);
return v_res_1912_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(lean_object* v_upperBound_1913_, lean_object* v_fvars_1914_, lean_object* v_inst_1915_, lean_object* v_R_1916_, lean_object* v_a_1917_, lean_object* v_b_1918_, lean_object* v_c_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_){
_start:
{
lean_object* v___x_1925_; 
v___x_1925_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___redArg(v_upperBound_1913_, v_fvars_1914_, v_a_1917_, v_b_1918_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4___boxed(lean_object* v_upperBound_1926_, lean_object* v_fvars_1927_, lean_object* v_inst_1928_, lean_object* v_R_1929_, lean_object* v_a_1930_, lean_object* v_b_1931_, lean_object* v_c_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__4(v_upperBound_1926_, v_fvars_1927_, v_inst_1928_, v_R_1929_, v_a_1930_, v_b_1931_, v_c_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec(v___y_1934_);
lean_dec_ref(v___y_1933_);
lean_dec_ref(v_fvars_1927_);
lean_dec(v_upperBound_1926_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6(lean_object* v_00_u03b2_1939_, lean_object* v_x_1940_, lean_object* v_x_1941_, lean_object* v_x_1942_){
_start:
{
lean_object* v___x_1943_; 
v___x_1943_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6___redArg(v_x_1940_, v_x_1941_, v_x_1942_);
return v___x_1943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(lean_object* v_00_u03b2_1944_, lean_object* v_x_1945_, lean_object* v_x_1946_){
_start:
{
lean_object* v___x_1947_; 
v___x_1947_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___redArg(v_x_1945_, v_x_1946_);
return v___x_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7___boxed(lean_object* v_00_u03b2_1948_, lean_object* v_x_1949_, lean_object* v_x_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7(v_00_u03b2_1948_, v_x_1949_, v_x_1950_);
lean_dec_ref(v_x_1950_);
lean_dec_ref(v_x_1949_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(lean_object* v_00_u03b2_1952_, lean_object* v_msg_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___redArg(v_msg_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1960_, lean_object* v_msg_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_){
_start:
{
lean_object* v_res_1967_; 
v_res_1967_ = l_panic___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__13(v_00_u03b2_1960_, v_msg_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
lean_dec(v___y_1965_);
lean_dec_ref(v___y_1964_);
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(lean_object* v_00_u03b2_1968_, lean_object* v_inst_1969_, lean_object* v_inst_1970_, lean_object* v_forConst_1971_, lean_object* v_key_1972_, lean_object* v_realize_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v___x_1979_; 
v___x_1979_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___redArg(v_inst_1969_, v_inst_1970_, v_forConst_1971_, v_key_1972_, v_realize_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9___boxed(lean_object* v_00_u03b2_1980_, lean_object* v_inst_1981_, lean_object* v_inst_1982_, lean_object* v_forConst_1983_, lean_object* v_key_1984_, lean_object* v_realize_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_){
_start:
{
lean_object* v_res_1991_; 
v_res_1991_ = l_Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9(v_00_u03b2_1980_, v_inst_1981_, v_inst_1982_, v_forConst_1983_, v_key_1984_, v_realize_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_);
lean_dec(v_a_1989_);
lean_dec_ref(v_a_1988_);
lean_dec(v_a_1987_);
lean_dec_ref(v_a_1986_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(lean_object* v_00_u03b2_1992_, lean_object* v_x_1993_, size_t v_x_1994_, size_t v_x_1995_, lean_object* v_x_1996_, lean_object* v_x_1997_){
_start:
{
lean_object* v___x_1998_; 
v___x_1998_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___redArg(v_x_1993_, v_x_1994_, v_x_1995_, v_x_1996_, v_x_1997_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1999_, lean_object* v_x_2000_, lean_object* v_x_2001_, lean_object* v_x_2002_, lean_object* v_x_2003_, lean_object* v_x_2004_){
_start:
{
size_t v_x_11805__boxed_2005_; size_t v_x_11806__boxed_2006_; lean_object* v_res_2007_; 
v_x_11805__boxed_2005_ = lean_unbox_usize(v_x_2001_);
lean_dec(v_x_2001_);
v_x_11806__boxed_2006_ = lean_unbox_usize(v_x_2002_);
lean_dec(v_x_2002_);
v_res_2007_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7(v_00_u03b2_1999_, v_x_2000_, v_x_11805__boxed_2005_, v_x_11806__boxed_2006_, v_x_2003_, v_x_2004_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(lean_object* v_00_u03b2_2008_, lean_object* v_x_2009_, size_t v_x_2010_, lean_object* v_x_2011_){
_start:
{
lean_object* v___x_2012_; 
v___x_2012_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___redArg(v_x_2009_, v_x_2010_, v_x_2011_);
return v___x_2012_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9___boxed(lean_object* v_00_u03b2_2013_, lean_object* v_x_2014_, lean_object* v_x_2015_, lean_object* v_x_2016_){
_start:
{
size_t v_x_11822__boxed_2017_; lean_object* v_res_2018_; 
v_x_11822__boxed_2017_ = lean_unbox_usize(v_x_2015_);
lean_dec(v_x_2015_);
v_res_2018_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9(v_00_u03b2_2013_, v_x_2014_, v_x_11822__boxed_2017_, v_x_2016_);
lean_dec_ref(v_x_2016_);
lean_dec_ref(v_x_2014_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9(lean_object* v_00_u03b2_2019_, lean_object* v_n_2020_, lean_object* v_k_2021_, lean_object* v_v_2022_){
_start:
{
lean_object* v___x_2023_; 
v___x_2023_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9___redArg(v_n_2020_, v_k_2021_, v_v_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(lean_object* v_00_u03b2_2024_, size_t v_depth_2025_, lean_object* v_keys_2026_, lean_object* v_vals_2027_, lean_object* v_heq_2028_, lean_object* v_i_2029_, lean_object* v_entries_2030_){
_start:
{
lean_object* v___x_2031_; 
v___x_2031_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___redArg(v_depth_2025_, v_keys_2026_, v_vals_2027_, v_i_2029_, v_entries_2030_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10___boxed(lean_object* v_00_u03b2_2032_, lean_object* v_depth_2033_, lean_object* v_keys_2034_, lean_object* v_vals_2035_, lean_object* v_heq_2036_, lean_object* v_i_2037_, lean_object* v_entries_2038_){
_start:
{
size_t v_depth_boxed_2039_; lean_object* v_res_2040_; 
v_depth_boxed_2039_ = lean_unbox_usize(v_depth_2033_);
lean_dec(v_depth_2033_);
v_res_2040_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__10(v_00_u03b2_2032_, v_depth_boxed_2039_, v_keys_2034_, v_vals_2035_, v_heq_2036_, v_i_2037_, v_entries_2038_);
lean_dec_ref(v_vals_2035_);
lean_dec_ref(v_keys_2034_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(lean_object* v_00_u03b2_2041_, lean_object* v_keys_2042_, lean_object* v_vals_2043_, lean_object* v_heq_2044_, lean_object* v_k_2045_, lean_object* v_miss_2046_, size_t v_i_2047_){
_start:
{
lean_object* v___x_2048_; 
v___x_2048_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___redArg(v_keys_2042_, v_vals_2043_, v_k_2045_, v_miss_2046_, v_i_2047_);
return v___x_2048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13___boxed(lean_object* v_00_u03b2_2049_, lean_object* v_keys_2050_, lean_object* v_vals_2051_, lean_object* v_heq_2052_, lean_object* v_k_2053_, lean_object* v_miss_2054_, lean_object* v_i_2055_){
_start:
{
size_t v_i_boxed_2056_; lean_object* v_res_2057_; 
v_i_boxed_2056_ = lean_unbox_usize(v_i_2055_);
lean_dec(v_i_2055_);
v_res_2057_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__7_spec__9_spec__13(v_00_u03b2_2049_, v_keys_2050_, v_vals_2051_, v_heq_2052_, v_k_2053_, v_miss_2054_, v_i_boxed_2056_);
lean_dec(v_miss_2054_);
lean_dec_ref(v_k_2053_);
lean_dec_ref(v_vals_2051_);
lean_dec_ref(v_keys_2050_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(lean_object* v_00_u03b2_2058_, lean_object* v_x_2059_, lean_object* v_x_2060_){
_start:
{
lean_object* v___x_2061_; 
v___x_2061_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___redArg(v_x_2059_, v_x_2060_);
return v___x_2061_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17___boxed(lean_object* v_00_u03b2_2062_, lean_object* v_x_2063_, lean_object* v_x_2064_){
_start:
{
lean_object* v_res_2065_; 
v_res_2065_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17(v_00_u03b2_2062_, v_x_2063_, v_x_2064_);
lean_dec_ref(v_x_2064_);
lean_dec_ref(v_x_2063_);
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18(lean_object* v_00_u03b2_2066_, lean_object* v_x_2067_, lean_object* v_x_2068_, lean_object* v_x_2069_){
_start:
{
lean_object* v___x_2070_; 
v___x_2070_ = l_Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18___redArg(v_x_2067_, v_x_2068_, v_x_2069_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14(lean_object* v_00_u03b2_2071_, lean_object* v_x_2072_, lean_object* v_x_2073_, lean_object* v_x_2074_, lean_object* v_x_2075_){
_start:
{
lean_object* v___x_2076_; 
v___x_2076_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__6_spec__7_spec__9_spec__14___redArg(v_x_2072_, v_x_2073_, v_x_2074_, v_x_2075_);
return v___x_2076_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(lean_object* v_00_u03b2_2077_, lean_object* v_x_2078_, size_t v_x_2079_, lean_object* v_x_2080_){
_start:
{
lean_object* v___x_2081_; 
v___x_2081_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___redArg(v_x_2078_, v_x_2079_, v_x_2080_);
return v___x_2081_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20___boxed(lean_object* v_00_u03b2_2082_, lean_object* v_x_2083_, lean_object* v_x_2084_, lean_object* v_x_2085_){
_start:
{
size_t v_x_11865__boxed_2086_; lean_object* v_res_2087_; 
v_x_11865__boxed_2086_ = lean_unbox_usize(v_x_2084_);
lean_dec(v_x_2084_);
v_res_2087_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20(v_00_u03b2_2082_, v_x_2083_, v_x_11865__boxed_2086_, v_x_2085_);
lean_dec_ref(v_x_2085_);
lean_dec_ref(v_x_2083_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(lean_object* v_00_u03b2_2088_, lean_object* v_x_2089_, size_t v_x_2090_, size_t v_x_2091_, lean_object* v_x_2092_, lean_object* v_x_2093_){
_start:
{
lean_object* v___x_2094_; 
v___x_2094_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___redArg(v_x_2089_, v_x_2090_, v_x_2091_, v_x_2092_, v_x_2093_);
return v___x_2094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22___boxed(lean_object* v_00_u03b2_2095_, lean_object* v_x_2096_, lean_object* v_x_2097_, lean_object* v_x_2098_, lean_object* v_x_2099_, lean_object* v_x_2100_){
_start:
{
size_t v_x_11876__boxed_2101_; size_t v_x_11877__boxed_2102_; lean_object* v_res_2103_; 
v_x_11876__boxed_2101_ = lean_unbox_usize(v_x_2097_);
lean_dec(v_x_2097_);
v_x_11877__boxed_2102_ = lean_unbox_usize(v_x_2098_);
lean_dec(v_x_2098_);
v_res_2103_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22(v_00_u03b2_2095_, v_x_2096_, v_x_11876__boxed_2101_, v_x_11877__boxed_2102_, v_x_2099_, v_x_2100_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(lean_object* v_00_u03b2_2104_, lean_object* v_keys_2105_, lean_object* v_vals_2106_, lean_object* v_heq_2107_, lean_object* v_k_2108_, lean_object* v_miss_2109_, size_t v_i_2110_){
_start:
{
lean_object* v___x_2111_; 
v___x_2111_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___redArg(v_keys_2105_, v_vals_2106_, v_k_2108_, v_miss_2109_, v_i_2110_);
return v___x_2111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21___boxed(lean_object* v_00_u03b2_2112_, lean_object* v_keys_2113_, lean_object* v_vals_2114_, lean_object* v_heq_2115_, lean_object* v_k_2116_, lean_object* v_miss_2117_, lean_object* v_i_2118_){
_start:
{
size_t v_i_boxed_2119_; lean_object* v_res_2120_; 
v_i_boxed_2119_ = lean_unbox_usize(v_i_2118_);
lean_dec(v_i_2118_);
v_res_2120_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__17_spec__20_spec__21(v_00_u03b2_2112_, v_keys_2113_, v_vals_2114_, v_heq_2115_, v_k_2116_, v_miss_2117_, v_i_boxed_2119_);
lean_dec(v_miss_2117_);
lean_dec_ref(v_k_2116_);
lean_dec_ref(v_vals_2114_);
lean_dec_ref(v_keys_2113_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24(lean_object* v_00_u03b2_2121_, lean_object* v_n_2122_, lean_object* v_k_2123_, lean_object* v_v_2124_){
_start:
{
lean_object* v___x_2125_; 
v___x_2125_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24___redArg(v_n_2122_, v_k_2123_, v_v_2124_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(lean_object* v_00_u03b2_2126_, size_t v_depth_2127_, lean_object* v_keys_2128_, lean_object* v_vals_2129_, lean_object* v_heq_2130_, lean_object* v_i_2131_, lean_object* v_entries_2132_){
_start:
{
lean_object* v___x_2133_; 
v___x_2133_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___redArg(v_depth_2127_, v_keys_2128_, v_vals_2129_, v_i_2131_, v_entries_2132_);
return v___x_2133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25___boxed(lean_object* v_00_u03b2_2134_, lean_object* v_depth_2135_, lean_object* v_keys_2136_, lean_object* v_vals_2137_, lean_object* v_heq_2138_, lean_object* v_i_2139_, lean_object* v_entries_2140_){
_start:
{
size_t v_depth_boxed_2141_; lean_object* v_res_2142_; 
v_depth_boxed_2141_ = lean_unbox_usize(v_depth_2135_);
lean_dec(v_depth_2135_);
v_res_2142_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__25(v_00_u03b2_2134_, v_depth_boxed_2141_, v_keys_2136_, v_vals_2137_, v_heq_2138_, v_i_2139_, v_entries_2140_);
lean_dec_ref(v_vals_2137_);
lean_dec_ref(v_keys_2136_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25(lean_object* v_00_u03b2_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_, lean_object* v_x_2147_){
_start:
{
lean_object* v___x_2148_; 
v___x_2148_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Environment_realizeValue___at___00Lean_Meta_realizeValue___at___00__private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux_spec__9_spec__12_spec__18_spec__22_spec__24_spec__25___redArg(v_x_2144_, v_x_2145_, v_x_2146_, v_x_2147_);
return v___x_2148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo(lean_object* v_fn_2149_, lean_object* v_maxArgs_x3f_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
lean_object* v___x_2156_; 
v___x_2156_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_2149_, v_maxArgs_x3f_2150_, v_a_2151_, v_a_2152_, v_a_2153_, v_a_2154_);
return v___x_2156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfo___boxed(lean_object* v_fn_2157_, lean_object* v_maxArgs_x3f_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v_res_2164_; 
v_res_2164_ = l_Lean_Meta_getFunInfo(v_fn_2157_, v_maxArgs_x3f_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_);
lean_dec(v_a_2162_);
lean_dec_ref(v_a_2161_);
lean_dec(v_a_2160_);
lean_dec_ref(v_a_2159_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object* v_fn_2165_, lean_object* v_nargs_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_){
_start:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2172_, 0, v_nargs_2166_);
v___x_2173_ = l___private_Lean_Meta_FunInfo_0__Lean_Meta_getFunInfoAux(v_fn_2165_, v___x_2172_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object* v_fn_2174_, lean_object* v_nargs_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_){
_start:
{
lean_object* v_res_2181_; 
v_res_2181_ = l_Lean_Meta_getFunInfoNArgs(v_fn_2174_, v_nargs_2175_, v_a_2176_, v_a_2177_, v_a_2178_, v_a_2179_);
lean_dec(v_a_2179_);
lean_dec_ref(v_a_2178_);
lean_dec(v_a_2177_);
lean_dec_ref(v_a_2176_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity(lean_object* v_info_2182_){
_start:
{
lean_object* v_paramInfo_2183_; lean_object* v___x_2184_; 
v_paramInfo_2183_ = lean_ctor_get(v_info_2182_, 0);
v___x_2184_ = lean_array_get_size(v_paramInfo_2183_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInfo_getArity___boxed(lean_object* v_info_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l_Lean_Meta_FunInfo_getArity(v_info_2185_);
lean_dec_ref(v_info_2185_);
return v_res_2186_;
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
