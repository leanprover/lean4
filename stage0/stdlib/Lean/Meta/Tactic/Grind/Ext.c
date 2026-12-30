// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Ext
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.SynthInstance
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint8_t l_Lean_Expr_isMVar(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getMaxGeneration___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_checkMaxExtInstancesExceeded___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_synthInstanceAndAssign___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "failed to synthesize instance when instantiating extensionality theorem `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "` for "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "failed to apply extensionality theorem `"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "\nis not definitionally equal to"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__5;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "\nresulting terms contain metavariables"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__7;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ext"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(189, 159, 161, 247, 89, 7, 26, 174)}};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__13;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__15;
static const lean_string_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__16_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__17_value;
static const lean_ctor_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__18_value;
static lean_once_cell_t l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__19;
static const lean_array_object l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__20_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg(v_e_30_, v___y_38_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___boxed(lean_object* v_e_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3(v_e_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec(v___y_46_);
lean_dec(v___y_45_);
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___lam__0(lean_object* v_k_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_){
_start:
{
lean_object* v___x_69_; 
lean_inc(v___y_63_);
lean_inc_ref(v___y_62_);
lean_inc(v___y_61_);
lean_inc_ref(v___y_60_);
lean_inc(v___y_59_);
lean_inc(v___y_58_);
v___x_69_ = lean_apply_11(v_k_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_69_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_69_);
lean_dec_ref(v___x_69_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___lam__0___boxed(lean_object* v_k_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___lam__0(v_k_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec(v___y_71_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg(lean_object* v_k_83_, uint8_t v_allowLevelAssignments_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
lean_object* v___f_96_; lean_object* v___y_97_; uint8_t v___y_98_; 
lean_inc(v___y_90_);
lean_inc_ref(v___y_89_);
lean_inc(v___y_88_);
lean_inc_ref(v___y_87_);
lean_inc(v___y_86_);
lean_inc(v___y_85_);
v___f_96_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___lam__0___boxed), 12, 7);
lean_closure_set(v___f_96_, 0, v_k_83_);
lean_closure_set(v___f_96_, 1, v___y_85_);
lean_closure_set(v___f_96_, 2, v___y_86_);
lean_closure_set(v___f_96_, 3, v___y_87_);
lean_closure_set(v___f_96_, 4, v___y_88_);
lean_closure_set(v___f_96_, 5, v___y_89_);
lean_closure_set(v___f_96_, 6, v___y_90_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_84_, v___f_96_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
v___y_97_ = _res.v0;
v___y_98_ = _res.v1;
}
if (v___y_98_ == 0)
{
struct lean_results_1 _res = {v___y_97_, v___y_98_};
return _res;
}
else
{
uint8_t v_tag_99_; 
v_tag_99_ = 1;
struct lean_results_1 _res = {v___y_97_, v_tag_99_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg___boxed(lean_object* v_k_100_, lean_object* v_allowLevelAssignments_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_113_; lean_object* v_res_114_; 
v_allowLevelAssignments_boxed_113_ = lean_unbox(v_allowLevelAssignments_101_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg(v_k_100_, v_allowLevelAssignments_boxed_113_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec(v___y_103_);
lean_dec(v___y_102_);
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6(lean_object* v_00_u03b1_115_, lean_object* v_k_116_, uint8_t v_allowLevelAssignments_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg(v_k_116_, v_allowLevelAssignments_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___boxed(lean_object* v_00_u03b1_131_, lean_object* v_k_132_, lean_object* v_allowLevelAssignments_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_145_; lean_object* v_res_146_; 
v_allowLevelAssignments_boxed_145_ = lean_unbox(v_allowLevelAssignments_133_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6(v_00_u03b1_131_, v_k_132_, v_allowLevelAssignments_boxed_145_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
lean_dec(v___y_134_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12_spec__13___redArg(lean_object* v_x_147_, lean_object* v_x_148_, lean_object* v_x_149_, lean_object* v_x_150_){
_start:
{
lean_object* v_ks_151_; lean_object* v_vs_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_176_; 
v_ks_151_ = lean_ctor_get(v_x_147_, 0);
v_vs_152_ = lean_ctor_get(v_x_147_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v_x_147_);
if (v_isSharedCheck_176_ == 0)
{
v___x_154_ = v_x_147_;
v_isShared_155_ = v_isSharedCheck_176_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_vs_152_);
lean_inc(v_ks_151_);
lean_dec(v_x_147_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_176_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_156_ = lean_array_get_size(v_ks_151_);
v___x_157_ = lean_nat_dec_lt(v_x_148_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_161_; 
lean_dec(v_x_148_);
v___x_158_ = lean_array_push(v_ks_151_, v_x_149_);
v___x_159_ = lean_array_push(v_vs_152_, v_x_150_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v___x_159_);
lean_ctor_set(v___x_154_, 0, v___x_158_);
v___x_161_ = v___x_154_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v___x_159_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
else
{
lean_object* v_k_x27_163_; uint8_t v___x_164_; 
v_k_x27_163_ = lean_array_fget_borrowed(v_ks_151_, v_x_148_);
v___x_164_ = l_Lean_instBEqMVarId_beq(v_x_149_, v_k_x27_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_166_; 
if (v_isShared_155_ == 0)
{
v___x_166_ = v___x_154_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_ks_151_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_vs_152_);
v___x_166_ = v_reuseFailAlloc_170_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = lean_unsigned_to_nat(1u);
v___x_168_ = lean_nat_add(v_x_148_, v___x_167_);
lean_dec(v_x_148_);
v_x_147_ = v___x_166_;
v_x_148_ = v___x_168_;
goto _start;
}
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_174_; 
v___x_171_ = lean_array_fset(v_ks_151_, v_x_148_, v_x_149_);
v___x_172_ = lean_array_fset(v_vs_152_, v_x_148_, v_x_150_);
lean_dec(v_x_148_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v___x_172_);
lean_ctor_set(v___x_154_, 0, v___x_171_);
v___x_174_ = v___x_154_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v___x_172_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12___redArg(lean_object* v_n_177_, lean_object* v_k_178_, lean_object* v_v_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(0u);
v___x_181_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12_spec__13___redArg(v_n_177_, v___x_180_, v_k_178_, v_v_179_);
return v___x_181_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(lean_object* v_x_183_, size_t v_x_184_, size_t v_x_185_, lean_object* v_x_186_, lean_object* v_x_187_){
_start:
{
if (lean_ptr_tag(v_x_183_) == 0)
{
lean_object* v_es_188_; size_t v___x_189_; size_t v___x_190_; lean_object* v_j_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_es_188_ = lean_ctor_get(v_x_183_, 0);
v___x_189_ = ((size_t)31ULL);
v___x_190_ = lean_usize_land(v_x_184_, v___x_189_);
v_j_191_ = lean_usize_to_nat(v___x_190_);
v___x_192_ = lean_array_get_size(v_es_188_);
v___x_193_ = lean_nat_dec_lt(v_j_191_, v___x_192_);
if (v___x_193_ == 0)
{
lean_dec(v_j_191_);
lean_dec(v_x_187_);
lean_dec(v_x_186_);
return v_x_183_;
}
else
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_233_; 
lean_inc_ref(v_es_188_);
v_isSharedCheck_233_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_233_ == 0)
{
lean_object* v_unused_234_; 
v_unused_234_ = lean_ctor_get(v_x_183_, 0);
lean_dec(v_unused_234_);
v___x_195_ = v_x_183_;
v_isShared_196_ = v_isSharedCheck_233_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_x_183_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_233_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v_xs_197_; lean_object* v_v_198_; lean_object* v___x_199_; lean_object* v_xs_x27_200_; lean_object* v___y_202_; 
v_xs_197_ = lean_ensure_exclusive_array(v_es_188_);
v_v_198_ = lean_array_fget_borrowed(v_xs_197_, v_j_191_);
v___x_199_ = lean_box(0);
v_xs_x27_200_ = lean_array_fset_exclusive_no_dec(v_xs_197_, v_j_191_, v___x_199_);
switch(lean_obj_tag(v_v_198_))
{
case 0:
{
lean_object* v_key_207_; lean_object* v_val_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_218_; 
v_key_207_ = lean_ctor_get(v_v_198_, 0);
v_val_208_ = lean_ctor_get(v_v_198_, 1);
v_isSharedCheck_218_ = !lean_is_exclusive(v_v_198_);
if (v_isSharedCheck_218_ == 0)
{
v___x_210_ = v_v_198_;
v_isShared_211_ = v_isSharedCheck_218_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_val_208_);
lean_inc(v_key_207_);
lean_dec(v_v_198_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_218_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
uint8_t v___x_212_; 
v___x_212_ = l_Lean_instBEqMVarId_beq(v_x_186_, v_key_207_);
if (v___x_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; 
lean_del_object(v___x_210_);
v___x_213_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_207_, v_val_208_, v_x_186_, v_x_187_);
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
v___y_202_ = v___x_214_;
goto v___jp_201_;
}
else
{
lean_object* v___x_216_; 
lean_dec(v_val_208_);
lean_dec(v_key_207_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 1, v_x_187_);
lean_ctor_set(v___x_210_, 0, v_x_186_);
v___x_216_ = v___x_210_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v_x_186_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_x_187_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
v___y_202_ = v___x_216_;
goto v___jp_201_;
}
}
}
}
case 1:
{
lean_object* v_node_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_231_; 
v_node_219_ = lean_ctor_get(v_v_198_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v_v_198_);
if (v_isSharedCheck_231_ == 0)
{
v___x_221_ = v_v_198_;
v_isShared_222_ = v_isSharedCheck_231_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_node_219_);
lean_dec(v_v_198_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_231_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
size_t v___x_223_; size_t v___x_224_; size_t v___x_225_; size_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_223_ = ((size_t)5ULL);
v___x_224_ = lean_usize_shift_right(v_x_184_, v___x_223_);
v___x_225_ = ((size_t)1ULL);
v___x_226_ = lean_usize_add(v_x_185_, v___x_225_);
v___x_227_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(v_node_219_, v___x_224_, v___x_226_, v_x_186_, v_x_187_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v___x_227_);
v___x_229_ = v___x_221_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
v___y_202_ = v___x_229_;
goto v___jp_201_;
}
}
}
case 2:
{
lean_object* v___x_232_; 
v___x_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_232_, 0, v_x_186_);
lean_ctor_set(v___x_232_, 1, v_x_187_);
v___y_202_ = v___x_232_;
goto v___jp_201_;
}
default: LEAN_UNREACHABLE();
}
v___jp_201_:
{
lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_203_ = lean_array_fset(v_xs_x27_200_, v_j_191_, v___y_202_);
lean_dec(v_j_191_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_203_);
v___x_205_ = v___x_195_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
}
else
{
lean_object* v_ks_235_; lean_object* v_vs_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_254_; 
v_ks_235_ = lean_ctor_get(v_x_183_, 0);
v_vs_236_ = lean_ctor_get(v_x_183_, 1);
v_isSharedCheck_254_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_254_ == 0)
{
v___x_238_ = v_x_183_;
v_isShared_239_ = v_isSharedCheck_254_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_vs_236_);
lean_inc(v_ks_235_);
lean_dec(v_x_183_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_254_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_241_; 
if (v_isShared_239_ == 0)
{
v___x_241_ = v___x_238_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_ks_235_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_vs_236_);
v___x_241_ = v_reuseFailAlloc_253_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v_newNode_242_; size_t v___x_243_; uint8_t v___x_244_; 
v_newNode_242_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12___redArg(v___x_241_, v_x_186_, v_x_187_);
v___x_243_ = ((size_t)7ULL);
v___x_244_ = lean_usize_dec_le(v___x_243_, v_x_185_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_245_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_242_);
v___x_246_ = lean_unsigned_to_nat(4u);
v___x_247_ = lean_nat_dec_lt(v___x_245_, v___x_246_);
lean_dec(v___x_245_);
if (v___x_247_ == 0)
{
lean_object* v_ks_248_; lean_object* v_vs_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v_ks_248_ = lean_ctor_get(v_newNode_242_, 0);
lean_inc_ref(v_ks_248_);
v_vs_249_ = lean_ctor_get(v_newNode_242_, 1);
lean_inc_ref(v_vs_249_);
lean_dec_ref(v_newNode_242_);
v___x_250_ = lean_unsigned_to_nat(0u);
v___x_251_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___closed__0);
v___x_252_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg(v_x_185_, v_ks_248_, v_vs_249_, v___x_250_, v___x_251_);
lean_dec_ref(v_vs_249_);
lean_dec_ref(v_ks_248_);
return v___x_252_;
}
else
{
return v_newNode_242_;
}
}
else
{
return v_newNode_242_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg(size_t v_depth_255_, lean_object* v_keys_256_, lean_object* v_vals_257_, lean_object* v_i_258_, lean_object* v_entries_259_){
_start:
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = lean_array_get_size(v_keys_256_);
v___x_261_ = lean_nat_dec_lt(v_i_258_, v___x_260_);
if (v___x_261_ == 0)
{
lean_dec(v_i_258_);
return v_entries_259_;
}
else
{
lean_object* v_k_262_; lean_object* v_v_263_; uint64_t v___x_264_; size_t v_h_265_; size_t v___x_266_; lean_object* v___x_267_; size_t v___x_268_; size_t v___x_269_; size_t v___x_270_; size_t v_h_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v_k_262_ = lean_array_fget_borrowed(v_keys_256_, v_i_258_);
v_v_263_ = lean_array_fget_borrowed(v_vals_257_, v_i_258_);
v___x_264_ = l_Lean_instHashableMVarId_hash(v_k_262_);
v_h_265_ = lean_uint64_to_usize(v___x_264_);
v___x_266_ = ((size_t)5ULL);
v___x_267_ = lean_unsigned_to_nat(1u);
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_sub(v_depth_255_, v___x_268_);
v___x_270_ = lean_usize_mul(v___x_266_, v___x_269_);
v_h_271_ = lean_usize_shift_right(v_h_265_, v___x_270_);
v___x_272_ = lean_nat_add(v_i_258_, v___x_267_);
lean_dec(v_i_258_);
lean_inc(v_v_263_);
lean_inc(v_k_262_);
v___x_273_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(v_entries_259_, v_h_271_, v_depth_255_, v_k_262_, v_v_263_);
v_i_258_ = v___x_272_;
v_entries_259_ = v___x_273_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg___boxed(lean_object* v_depth_275_, lean_object* v_keys_276_, lean_object* v_vals_277_, lean_object* v_i_278_, lean_object* v_entries_279_){
_start:
{
size_t v_depth_boxed_280_; lean_object* v_res_281_; 
v_depth_boxed_280_ = lean_unbox_usize(v_depth_275_);
lean_dec(v_depth_275_);
v_res_281_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg(v_depth_boxed_280_, v_keys_276_, v_vals_277_, v_i_278_, v_entries_279_);
lean_dec_ref(v_vals_277_);
lean_dec_ref(v_keys_276_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_x_282_, lean_object* v_x_283_, lean_object* v_x_284_, lean_object* v_x_285_, lean_object* v_x_286_){
_start:
{
size_t v_x_169712__boxed_287_; size_t v_x_169713__boxed_288_; lean_object* v_res_289_; 
v_x_169712__boxed_287_ = lean_unbox_usize(v_x_283_);
lean_dec(v_x_283_);
v_x_169713__boxed_288_ = lean_unbox_usize(v_x_284_);
lean_dec(v_x_284_);
v_res_289_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(v_x_282_, v_x_169712__boxed_287_, v_x_169713__boxed_288_, v_x_285_, v_x_286_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2___redArg(lean_object* v_x_290_, lean_object* v_x_291_, lean_object* v_x_292_){
_start:
{
uint64_t v___x_293_; size_t v___x_294_; size_t v___x_295_; lean_object* v___x_296_; 
v___x_293_ = l_Lean_instHashableMVarId_hash(v_x_291_);
v___x_294_ = lean_uint64_to_usize(v___x_293_);
v___x_295_ = ((size_t)1ULL);
v___x_296_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(v_x_290_, v___x_294_, v___x_295_, v_x_291_, v_x_292_);
return v___x_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg(lean_object* v_mvarId_297_, lean_object* v_val_298_, lean_object* v___y_299_){
_start:
{
lean_object* v___x_301_; lean_object* v_mctx_302_; lean_object* v_cache_303_; lean_object* v_zetaDeltaFVarIds_304_; lean_object* v_postponed_305_; lean_object* v_diag_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_335_; 
v___x_301_ = lean_st_ref_take(v___y_299_);
v_mctx_302_ = lean_ctor_get(v___x_301_, 0);
v_cache_303_ = lean_ctor_get(v___x_301_, 1);
v_zetaDeltaFVarIds_304_ = lean_ctor_get(v___x_301_, 2);
v_postponed_305_ = lean_ctor_get(v___x_301_, 3);
v_diag_306_ = lean_ctor_get(v___x_301_, 4);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_301_);
if (v_isSharedCheck_335_ == 0)
{
v___x_308_ = v___x_301_;
v_isShared_309_ = v_isSharedCheck_335_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_diag_306_);
lean_inc(v_postponed_305_);
lean_inc(v_zetaDeltaFVarIds_304_);
lean_inc(v_cache_303_);
lean_inc(v_mctx_302_);
lean_dec(v___x_301_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_335_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v_depth_310_; lean_object* v_levelAssignDepth_311_; lean_object* v_lmvarCounter_312_; lean_object* v_mvarCounter_313_; lean_object* v_lDecls_314_; lean_object* v_decls_315_; lean_object* v_userNames_316_; lean_object* v_lAssignment_317_; lean_object* v_eAssignment_318_; lean_object* v_dAssignment_319_; lean_object* v_instanceTypedMVars_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_334_; 
v_depth_310_ = lean_ctor_get(v_mctx_302_, 0);
v_levelAssignDepth_311_ = lean_ctor_get(v_mctx_302_, 1);
v_lmvarCounter_312_ = lean_ctor_get(v_mctx_302_, 2);
v_mvarCounter_313_ = lean_ctor_get(v_mctx_302_, 3);
v_lDecls_314_ = lean_ctor_get(v_mctx_302_, 4);
v_decls_315_ = lean_ctor_get(v_mctx_302_, 5);
v_userNames_316_ = lean_ctor_get(v_mctx_302_, 6);
v_lAssignment_317_ = lean_ctor_get(v_mctx_302_, 7);
v_eAssignment_318_ = lean_ctor_get(v_mctx_302_, 8);
v_dAssignment_319_ = lean_ctor_get(v_mctx_302_, 9);
v_instanceTypedMVars_320_ = lean_ctor_get(v_mctx_302_, 10);
v_isSharedCheck_334_ = !lean_is_exclusive(v_mctx_302_);
if (v_isSharedCheck_334_ == 0)
{
v___x_322_ = v_mctx_302_;
v_isShared_323_ = v_isSharedCheck_334_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_instanceTypedMVars_320_);
lean_inc(v_dAssignment_319_);
lean_inc(v_eAssignment_318_);
lean_inc(v_lAssignment_317_);
lean_inc(v_userNames_316_);
lean_inc(v_decls_315_);
lean_inc(v_lDecls_314_);
lean_inc(v_mvarCounter_313_);
lean_inc(v_lmvarCounter_312_);
lean_inc(v_levelAssignDepth_311_);
lean_inc(v_depth_310_);
lean_dec(v_mctx_302_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_334_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_327_; 
v___x_324_ = lean_box(0);
v___x_325_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2___redArg(v_eAssignment_318_, v_mvarId_297_, v_val_298_);
if (v_isShared_323_ == 0)
{
lean_ctor_set(v___x_322_, 8, v___x_325_);
v___x_327_ = v___x_322_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_depth_310_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_levelAssignDepth_311_);
lean_ctor_set(v_reuseFailAlloc_333_, 2, v_lmvarCounter_312_);
lean_ctor_set(v_reuseFailAlloc_333_, 3, v_mvarCounter_313_);
lean_ctor_set(v_reuseFailAlloc_333_, 4, v_lDecls_314_);
lean_ctor_set(v_reuseFailAlloc_333_, 5, v_decls_315_);
lean_ctor_set(v_reuseFailAlloc_333_, 6, v_userNames_316_);
lean_ctor_set(v_reuseFailAlloc_333_, 7, v_lAssignment_317_);
lean_ctor_set(v_reuseFailAlloc_333_, 8, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_333_, 9, v_dAssignment_319_);
lean_ctor_set(v_reuseFailAlloc_333_, 10, v_instanceTypedMVars_320_);
v___x_327_ = v_reuseFailAlloc_333_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
lean_object* v___x_329_; 
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 0, v___x_327_);
v___x_329_ = v___x_308_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___x_327_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_cache_303_);
lean_ctor_set(v_reuseFailAlloc_332_, 2, v_zetaDeltaFVarIds_304_);
lean_ctor_set(v_reuseFailAlloc_332_, 3, v_postponed_305_);
lean_ctor_set(v_reuseFailAlloc_332_, 4, v_diag_306_);
v___x_329_ = v_reuseFailAlloc_332_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
lean_object* v___x_330_; uint8_t v_tag_331_; 
v___x_330_ = lean_st_ref_put(v___y_299_, v___x_329_);
v_tag_331_ = 0;
struct lean_results_1 _res = {v___x_324_, v_tag_331_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg___boxed(lean_object* v_mvarId_336_, lean_object* v_val_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg(v_mvarId_336_, v_val_337_, v___y_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v___y_338_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem___lam__0(uint8_t v___x_341_, lean_object* v_p_342_, lean_object* v_e_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
uint8_t v___x_355_; 
v___x_355_ = l_Lean_Expr_isMVar(v_p_342_);
if (v___x_355_ == 0)
{
return l_Lean_Meta_isExprDefEq(v_p_342_, v_e_343_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
}
else
{
lean_object* v___x_358_; lean_object* v___y_359_; uint8_t v___y_360_; uint8_t v_tag_361_; lean_object* v___x_362_; 
v___x_358_ = l_Lean_Expr_mvarId_x21(v_p_342_);
lean_dec_ref(v_p_342_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg(v___x_358_, v_e_343_, v___y_351_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
lean_dec(v___y_359_);
v_tag_361_ = 0;
v___x_362_ = lean_box(v___x_341_);
struct lean_results_1 _res = {v___x_362_, v_tag_361_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__0___boxed(lean_object* v___x_363_, lean_object* v_p_364_, lean_object* v_e_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
uint8_t v___x_169929__boxed_377_; lean_object* v_res_378_; 
v___x_169929__boxed_377_ = lean_unbox(v___x_363_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_instantiateExtTheorem___lam__0(v___x_169929__boxed_377_, v_p_364_, v_e_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec(v___y_366_);
return v_res_378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4_spec__6(lean_object* v_msgData_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v___x_385_; lean_object* v_env_386_; uint8_t v___x_387_; lean_object* v_env_388_; lean_object* v___x_389_; lean_object* v_toCold_390_; lean_object* v_mctx_391_; lean_object* v_lctx_392_; lean_object* v_options_393_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v_tag_396_; 
v___x_385_ = lean_st_ref_get(v___y_383_);
v_env_386_ = lean_ctor_get(v___x_385_, 0);
lean_inc_ref(v_env_386_);
lean_dec(v___x_385_);
v___x_387_ = 0;
v_env_388_ = l_Lean_Environment_setRecordingDeps(v_env_386_, v___x_387_);
v___x_389_ = lean_st_ref_get(v___y_381_);
v_toCold_390_ = lean_ctor_get(v___y_382_, 0);
v_mctx_391_ = lean_ctor_get(v___x_389_, 0);
lean_inc_ref(v_mctx_391_);
lean_dec(v___x_389_);
v_lctx_392_ = lean_ctor_get(v___y_380_, 2);
v_options_393_ = lean_ctor_get(v_toCold_390_, 2);
lean_inc_ref(v_options_393_);
lean_inc_ref(v_lctx_392_);
v___x_394_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_394_, 0, v_env_388_);
lean_ctor_set(v___x_394_, 1, v_mctx_391_);
lean_ctor_set(v___x_394_, 2, v_lctx_392_);
lean_ctor_set(v___x_394_, 3, v_options_393_);
v___x_395_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_394_);
lean_ctor_set(v___x_395_, 1, v_msgData_379_);
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4_spec__6___boxed(lean_object* v_msgData_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4_spec__6(v_msgData_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
return v_res_403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg(lean_object* v_cls_407_, lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_ref_414_; lean_object* v___y_415_; uint8_t v___y_416_; lean_object* v___x_417_; lean_object* v_traceState_418_; lean_object* v_env_419_; lean_object* v_nextMacroScope_420_; lean_object* v_ngen_421_; lean_object* v_auxDeclNGen_422_; lean_object* v_cache_423_; lean_object* v_recordedDeps_424_; lean_object* v_messages_425_; lean_object* v_infoState_426_; lean_object* v_snapshotTasks_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_455_; 
v_ref_414_ = lean_ctor_get(v___y_411_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4_spec__6(v_msg_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
v___x_417_ = lean_st_ref_take(v___y_412_);
v_traceState_418_ = lean_ctor_get(v___x_417_, 4);
v_env_419_ = lean_ctor_get(v___x_417_, 0);
v_nextMacroScope_420_ = lean_ctor_get(v___x_417_, 1);
v_ngen_421_ = lean_ctor_get(v___x_417_, 2);
v_auxDeclNGen_422_ = lean_ctor_get(v___x_417_, 3);
v_cache_423_ = lean_ctor_get(v___x_417_, 5);
v_recordedDeps_424_ = lean_ctor_get(v___x_417_, 6);
v_messages_425_ = lean_ctor_get(v___x_417_, 7);
v_infoState_426_ = lean_ctor_get(v___x_417_, 8);
v_snapshotTasks_427_ = lean_ctor_get(v___x_417_, 9);
v_isSharedCheck_455_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_455_ == 0)
{
v___x_429_ = v___x_417_;
v_isShared_430_ = v_isSharedCheck_455_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_snapshotTasks_427_);
lean_inc(v_infoState_426_);
lean_inc(v_messages_425_);
lean_inc(v_recordedDeps_424_);
lean_inc(v_cache_423_);
lean_inc(v_traceState_418_);
lean_inc(v_auxDeclNGen_422_);
lean_inc(v_ngen_421_);
lean_inc(v_nextMacroScope_420_);
lean_inc(v_env_419_);
lean_dec(v___x_417_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_455_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
uint64_t v_tid_431_; lean_object* v_traces_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_454_; 
v_tid_431_ = lean_ctor_get_uint64(v_traceState_418_, sizeof(void*)*1);
v_traces_432_ = lean_ctor_get(v_traceState_418_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v_traceState_418_);
if (v_isSharedCheck_454_ == 0)
{
v___x_434_ = v_traceState_418_;
v_isShared_435_ = v_isSharedCheck_454_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_traces_432_);
lean_dec(v_traceState_418_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_454_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_436_; lean_object* v___x_437_; double v___x_438_; uint8_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_447_; 
v___x_436_ = lean_box(0);
v___x_437_ = lean_box(0);
v___x_438_ = lean_float_of_bits(0ULL);
v___x_439_ = 0;
v___x_440_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__0));
v___x_441_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_441_, 0, v_cls_407_);
lean_ctor_set(v___x_441_, 1, v___x_437_);
lean_ctor_set(v___x_441_, 2, v___x_440_);
lean_ctor_set_float(v___x_441_, sizeof(void*)*3, v___x_438_);
lean_ctor_set_float(v___x_441_, sizeof(void*)*3 + 8, v___x_438_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*3 + 16, v___x_439_);
v___x_442_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___closed__1));
v___x_443_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_443_, 0, v___x_441_);
lean_ctor_set(v___x_443_, 1, v___y_415_);
lean_ctor_set(v___x_443_, 2, v___x_442_);
lean_inc(v_ref_414_);
v___x_444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_444_, 0, v_ref_414_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
v___x_445_ = l_Lean_PersistentArray_push___redArg(v_traces_432_, v___x_444_);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 0, v___x_445_);
v___x_447_ = v___x_434_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_445_);
lean_ctor_set_uint64(v_reuseFailAlloc_453_, sizeof(void*)*1, v_tid_431_);
v___x_447_ = v_reuseFailAlloc_453_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_449_; 
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 4, v___x_447_);
v___x_449_ = v___x_429_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v_env_419_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_nextMacroScope_420_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v_ngen_421_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v_auxDeclNGen_422_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v___x_447_);
lean_ctor_set(v_reuseFailAlloc_452_, 5, v_cache_423_);
lean_ctor_set(v_reuseFailAlloc_452_, 6, v_recordedDeps_424_);
lean_ctor_set(v_reuseFailAlloc_452_, 7, v_messages_425_);
lean_ctor_set(v_reuseFailAlloc_452_, 8, v_infoState_426_);
lean_ctor_set(v_reuseFailAlloc_452_, 9, v_snapshotTasks_427_);
v___x_449_ = v_reuseFailAlloc_452_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_450_; uint8_t v_tag_451_; 
v___x_450_ = lean_st_ref_put(v___y_412_, v___x_449_);
v_tag_451_ = 0;
struct lean_results_1 _res = {v___x_436_, v_tag_451_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg___boxed(lean_object* v_cls_456_, lean_object* v_msg_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg(v_cls_456_, v_msg_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
return v_res_463_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg(lean_object* v_keys_464_, lean_object* v_k_465_, uint8_t v_miss_466_, size_t v_i_467_){
_start:
{
size_t v___x_468_; uint8_t v___x_469_; 
v___x_468_ = lean_array_size(v_keys_464_);
v___x_469_ = lean_usize_dec_lt(v_i_467_, v___x_468_);
if (v___x_469_ == 0)
{
return v_miss_466_;
}
else
{
lean_object* v_key_470_; uint8_t v___x_471_; 
v_key_470_ = lean_array_uget_borrowed(v_keys_464_, v_i_467_);
v___x_471_ = l_Lean_instBEqMVarId_beq(v_k_465_, v_key_470_);
if (v___x_471_ == 0)
{
size_t v___x_472_; size_t v___x_473_; 
v___x_472_ = ((size_t)1ULL);
v___x_473_ = lean_usize_add(v_i_467_, v___x_472_);
v_i_467_ = v___x_473_;
goto _start;
}
else
{
return v___x_471_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg___boxed(lean_object* v_keys_475_, lean_object* v_k_476_, lean_object* v_miss_477_, lean_object* v_i_478_){
_start:
{
uint8_t v_miss_boxed_479_; size_t v_i_boxed_480_; uint8_t v_res_481_; lean_object* v_r_482_; 
v_miss_boxed_479_ = lean_unbox(v_miss_477_);
v_i_boxed_480_ = lean_unbox_usize(v_i_478_);
lean_dec(v_i_478_);
v_res_481_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg(v_keys_475_, v_k_476_, v_miss_boxed_479_, v_i_boxed_480_);
lean_dec(v_k_476_);
lean_dec_ref(v_keys_475_);
v_r_482_ = lean_box(v_res_481_);
return v_r_482_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg(lean_object* v_x_483_, size_t v_x_484_, lean_object* v_x_485_){
_start:
{
if (lean_ptr_tag(v_x_483_) == 0)
{
lean_object* v_es_486_; lean_object* v___x_487_; size_t v___x_488_; size_t v___x_489_; lean_object* v_j_490_; lean_object* v___x_491_; 
v_es_486_ = lean_ctor_get(v_x_483_, 0);
v___x_487_ = lean_box(2);
v___x_488_ = ((size_t)31ULL);
v___x_489_ = lean_usize_land(v_x_484_, v___x_488_);
v_j_490_ = lean_usize_to_nat(v___x_489_);
v___x_491_ = lean_array_get_borrowed(v___x_487_, v_es_486_, v_j_490_);
lean_dec(v_j_490_);
switch(lean_obj_tag(v___x_491_))
{
case 0:
{
lean_object* v_key_492_; uint8_t v___x_493_; 
v_key_492_ = lean_ctor_get(v___x_491_, 0);
v___x_493_ = l_Lean_instBEqMVarId_beq(v_x_485_, v_key_492_);
return v___x_493_;
}
case 1:
{
lean_object* v_node_494_; size_t v___x_495_; size_t v___x_496_; 
v_node_494_ = lean_ctor_get(v___x_491_, 0);
v___x_495_ = ((size_t)5ULL);
v___x_496_ = lean_usize_shift_right(v_x_484_, v___x_495_);
v_x_483_ = v_node_494_;
v_x_484_ = v___x_496_;
goto _start;
}
case 2:
{
uint8_t v___x_498_; 
v___x_498_ = 0;
return v___x_498_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_499_; uint8_t v___x_500_; size_t v_i_501_; uint8_t v___x_502_; 
v_ks_499_ = lean_ctor_get(v_x_483_, 0);
v___x_500_ = 0;
v_i_501_ = ((size_t)0ULL);
v___x_502_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg(v_ks_499_, v_x_485_, v___x_500_, v_i_501_);
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_x_503_, lean_object* v_x_504_, lean_object* v_x_505_){
_start:
{
size_t v_x_170107__boxed_506_; uint8_t v_res_507_; lean_object* v_r_508_; 
v_x_170107__boxed_506_ = lean_unbox_usize(v_x_504_);
lean_dec(v_x_504_);
v_res_507_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg(v_x_503_, v_x_170107__boxed_506_, v_x_505_);
lean_dec(v_x_505_);
lean_dec_ref(v_x_503_);
v_r_508_ = lean_box(v_res_507_);
return v_r_508_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg(lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
uint64_t v___x_511_; size_t v___x_512_; uint8_t v___x_513_; 
v___x_511_ = l_Lean_instHashableMVarId_hash(v_x_510_);
v___x_512_ = lean_uint64_to_usize(v___x_511_);
v___x_513_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg(v_x_509_, v___x_512_, v_x_510_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg___boxed(lean_object* v_x_514_, lean_object* v_x_515_){
_start:
{
uint8_t v_res_516_; lean_object* v_r_517_; 
v_res_516_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg(v_x_514_, v_x_515_);
lean_dec(v_x_515_);
lean_dec_ref(v_x_514_);
v_r_517_ = lean_box(v_res_516_);
return v_r_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg(lean_object* v_mvarId_518_, lean_object* v___y_519_){
_start:
{
lean_object* v___x_521_; lean_object* v_mctx_522_; lean_object* v_eAssignment_523_; uint8_t v___x_524_; uint8_t v_tag_525_; lean_object* v___x_526_; 
v___x_521_ = lean_st_ref_get(v___y_519_);
v_mctx_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc_ref(v_mctx_522_);
lean_dec(v___x_521_);
v_eAssignment_523_ = lean_ctor_get(v_mctx_522_, 8);
lean_inc_ref(v_eAssignment_523_);
lean_dec_ref(v_mctx_522_);
v___x_524_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg(v_eAssignment_523_, v_mvarId_518_);
lean_dec_ref(v_eAssignment_523_);
v_tag_525_ = 0;
v___x_526_ = lean_box(v___x_524_);
struct lean_results_1 _res = {v___x_526_, v_tag_525_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg___boxed(lean_object* v_mvarId_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg(v_mvarId_527_, v___y_528_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v___y_528_);
lean_dec(v_mvarId_527_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__5(lean_object* v_as_531_, size_t v_i_532_, size_t v_stop_533_, lean_object* v_b_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_a_547_; uint8_t v___x_552_; 
v___x_552_ = lean_usize_dec_eq(v_i_532_, v_stop_533_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___y_555_; uint8_t v___y_556_; 
v___x_553_ = lean_array_uget_borrowed(v_as_531_, v_i_532_);
v___x_554_ = l_Lean_Expr_mvarId_x21(v___x_553_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg(v___x_554_, v___y_542_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
lean_dec(v___x_554_);
if (v___y_556_ == 0)
{
uint8_t v___x_557_; 
v___x_557_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
if (v___x_557_ == 0)
{
lean_object* v___x_558_; 
lean_inc(v___x_553_);
v___x_558_ = lean_array_push(v_b_534_, v___x_553_);
v_a_547_ = v___x_558_;
goto v___jp_546_;
}
else
{
v_a_547_ = v_b_534_;
goto v___jp_546_;
}
}
else
{
uint8_t v_tag_559_; 
lean_dec_ref(v_b_534_);
v_tag_559_ = 1;
struct lean_results_1 _res = {v___y_555_, v_tag_559_};
return _res;
}
}
else
{
uint8_t v_tag_560_; 
v_tag_560_ = 0;
struct lean_results_1 _res = {v_b_534_, v_tag_560_};
return _res;
}
v___jp_546_:
{
size_t v___x_548_; size_t v___x_549_; 
v___x_548_ = ((size_t)1ULL);
v___x_549_ = lean_usize_add(v_i_532_, v___x_548_);
v_i_532_ = v___x_549_;
v_b_534_ = v_a_547_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__5___boxed(lean_object* v_as_561_, lean_object* v_i_562_, lean_object* v_stop_563_, lean_object* v_b_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
size_t v_i_boxed_576_; size_t v_stop_boxed_577_; lean_object* v_res_578_; 
v_i_boxed_576_ = lean_unbox_usize(v_i_562_);
lean_dec(v_i_562_);
v_stop_boxed_577_ = lean_unbox_usize(v_stop_563_);
lean_dec(v_stop_563_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__5(v_as_561_, v_i_boxed_576_, v_stop_boxed_577_, v_b_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_);
v_res_578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_578_, 0, _res.v0);
}
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v_as_561_);
return v_res_578_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__2(void){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__1));
v___x_583_ = l_Lean_stringToMessageData(v___x_582_);
return v___x_583_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__3));
v___x_586_ = l_Lean_stringToMessageData(v___x_585_);
return v___x_586_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2(lean_object* v___x_587_, lean_object* v_e_588_, lean_object* v_as_589_, size_t v_sz_590_, size_t v_i_591_, lean_object* v_b_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_a_605_; uint8_t v___x_610_; 
v___x_610_ = lean_usize_dec_lt(v_i_591_, v_sz_590_);
if (v___x_610_ == 0)
{
uint8_t v_tag_611_; 
lean_dec_ref(v_e_588_);
lean_dec(v___x_587_);
v_tag_611_ = 0;
struct lean_results_1 _res = {v_b_592_, v_tag_611_};
return _res;
}
else
{
lean_object* v_snd_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_677_; 
v_snd_612_ = lean_ctor_get(v_b_592_, 1);
v_isSharedCheck_677_ = !lean_is_exclusive(v_b_592_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; 
v_unused_678_ = lean_ctor_get(v_b_592_, 0);
lean_dec(v_unused_678_);
v___x_614_ = v_b_592_;
v_isShared_615_ = v_isSharedCheck_677_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_snd_612_);
lean_dec(v_b_592_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_677_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v_array_616_; lean_object* v_start_617_; lean_object* v_stop_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v_array_616_ = lean_ctor_get(v_snd_612_, 0);
v_start_617_ = lean_ctor_get(v_snd_612_, 1);
v_stop_618_ = lean_ctor_get(v_snd_612_, 2);
v___x_619_ = lean_box(0);
v___x_620_ = lean_nat_dec_lt(v_start_617_, v_stop_618_);
if (v___x_620_ == 0)
{
lean_object* v___x_622_; 
lean_dec_ref(v_e_588_);
lean_dec(v___x_587_);
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v___x_619_);
v___x_622_ = v___x_614_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_snd_612_);
v___x_622_ = v_reuseFailAlloc_624_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
uint8_t v_tag_623_; 
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_622_, v_tag_623_};
return _res;
}
}
else
{
lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_673_; 
lean_inc(v_stop_618_);
lean_inc(v_start_617_);
lean_inc_ref(v_array_616_);
v_isSharedCheck_673_ = !lean_is_exclusive(v_snd_612_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; lean_object* v_unused_675_; lean_object* v_unused_676_; 
v_unused_674_ = lean_ctor_get(v_snd_612_, 2);
lean_dec(v_unused_674_);
v_unused_675_ = lean_ctor_get(v_snd_612_, 1);
lean_dec(v_unused_675_);
v_unused_676_ = lean_ctor_get(v_snd_612_, 0);
lean_dec(v_unused_676_);
v___x_626_ = v_snd_612_;
v_isShared_627_ = v_isSharedCheck_673_;
goto v_resetjp_625_;
}
else
{
lean_dec(v_snd_612_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_673_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v_a_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_633_; 
v_a_628_ = lean_array_uget_borrowed(v_as_589_, v_i_591_);
v___x_629_ = lean_array_fget(v_array_616_, v_start_617_);
v___x_630_ = lean_unsigned_to_nat(1u);
v___x_631_ = lean_nat_add(v_start_617_, v___x_630_);
lean_dec(v_start_617_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 1, v___x_631_);
v___x_633_ = v___x_626_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_array_616_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_672_, 2, v_stop_618_);
v___x_633_ = v_reuseFailAlloc_672_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
lean_object* v___x_640_; lean_object* v___y_641_; uint8_t v___y_642_; 
v___x_640_ = l_Lean_Expr_mvarId_x21(v_a_628_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg(v___x_640_, v___y_600_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
lean_dec(v___x_640_);
if (v___y_642_ == 0)
{
uint8_t v___x_645_; uint8_t v___x_646_; 
v___x_645_ = lean_unbox(v___x_629_);
lean_dec(v___x_629_);
v___x_646_ = l_Lean_BinderInfo_isInstImplicit(v___x_645_);
if (v___x_646_ == 0)
{
lean_dec(v___y_641_);
lean_del_object(v___x_614_);
goto v___jp_643_;
}
else
{
uint8_t v___x_647_; 
v___x_647_ = lean_unbox(v___y_641_);
lean_dec(v___y_641_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; 
lean_inc(v_a_628_);
v___x_648_ = lean_infer_type(v_a_628_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
if (lean_ptr_tag(v___x_648_) == 0)
{
lean_object* v_a_649_; lean_object* v___y_650_; uint8_t v___y_651_; 
v_a_649_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_a_649_);
lean_dec_ref_known(v___x_648_, 1);
lean_inc(v_a_628_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstanceAndAssign___redArg(v_a_628_, v_a_649_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
if (v___y_651_ == 0)
{
uint8_t v___x_652_; 
v___x_652_ = lean_unbox(v___y_650_);
lean_dec(v___y_650_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___y_660_; uint8_t v___y_661_; 
v___x_653_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__2);
v___x_654_ = l_Lean_MessageData_ofName(v___x_587_);
v___x_655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_655_, 0, v___x_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
v___x_656_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4);
v___x_657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_657_, 0, v___x_655_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
v___x_658_ = l_Lean_indentExpr(v_e_588_);
v___x_659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_659_, 0, v___x_657_);
lean_ctor_set(v___x_659_, 1, v___x_658_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_597_);
v___y_660_ = _res.v0;
v___y_661_ = _res.v1;
}
if (v___y_661_ == 0)
{
uint8_t v_verbose_662_; 
v_verbose_662_ = lean_ctor_get_uint8(v___y_660_, 0);
lean_dec(v___y_660_);
if (v_verbose_662_ == 0)
{
lean_dec_ref_known(v___x_659_, 2);
goto v___jp_634_;
}
else
{
lean_object* v___y_663_; uint8_t v___y_664_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_659_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
if (v___y_664_ == 0)
{
lean_dec(v___y_663_);
goto v___jp_634_;
}
else
{
uint8_t v_tag_665_; 
lean_dec_ref(v___x_633_);
lean_del_object(v___x_614_);
v_tag_665_ = 1;
struct lean_results_1 _res = {v___y_663_, v_tag_665_};
return _res;
}
}
}
else
{
uint8_t v_tag_666_; 
lean_dec_ref_known(v___x_659_, 2);
lean_dec_ref(v___x_633_);
lean_del_object(v___x_614_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_660_, v_tag_666_};
return _res;
}
}
else
{
lean_object* v___x_667_; 
lean_del_object(v___x_614_);
v___x_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_667_, 0, v___x_619_);
lean_ctor_set(v___x_667_, 1, v___x_633_);
v_a_605_ = v___x_667_;
goto v___jp_604_;
}
}
else
{
uint8_t v_tag_668_; 
lean_dec_ref(v___x_633_);
lean_del_object(v___x_614_);
lean_dec_ref(v_e_588_);
lean_dec(v___x_587_);
v_tag_668_ = 1;
struct lean_results_1 _res = {v___y_650_, v_tag_668_};
return _res;
}
}
else
{
lean_object* v_a_669_; uint8_t v_tag_670_; 
lean_dec_ref(v___x_633_);
lean_del_object(v___x_614_);
lean_dec_ref(v_e_588_);
lean_dec(v___x_587_);
v_a_669_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_a_669_);
lean_dec_ref_known(v___x_648_, 1);
v_tag_670_ = 1;
struct lean_results_1 _res = {v_a_669_, v_tag_670_};
return _res;
}
}
else
{
lean_del_object(v___x_614_);
goto v___jp_643_;
}
}
v___jp_643_:
{
lean_object* v___x_644_; 
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_619_);
lean_ctor_set(v___x_644_, 1, v___x_633_);
v_a_605_ = v___x_644_;
goto v___jp_604_;
}
}
else
{
uint8_t v_tag_671_; 
lean_dec_ref(v___x_633_);
lean_dec(v___x_629_);
lean_del_object(v___x_614_);
lean_dec_ref(v_e_588_);
lean_dec(v___x_587_);
v_tag_671_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_671_};
return _res;
}
v___jp_634_:
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__0));
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 1, v___x_633_);
lean_ctor_set(v___x_614_, 0, v___x_635_);
v___x_637_ = v___x_614_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v___x_633_);
v___x_637_ = v_reuseFailAlloc_639_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
uint8_t v_tag_638_; 
v_tag_638_ = 0;
struct lean_results_1 _res = {v___x_637_, v_tag_638_};
return _res;
}
}
}
}
}
}
}
v___jp_604_:
{
size_t v___x_606_; size_t v___x_607_; 
v___x_606_ = ((size_t)1ULL);
v___x_607_ = lean_usize_add(v_i_591_, v___x_606_);
v_i_591_ = v___x_607_;
v_b_592_ = v_a_605_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___boxed(lean_object** _args){
lean_object* v___x_679_ = _args[0];
lean_object* v_e_680_ = _args[1];
lean_object* v_as_681_ = _args[2];
lean_object* v_sz_682_ = _args[3];
lean_object* v_i_683_ = _args[4];
lean_object* v_b_684_ = _args[5];
lean_object* v___y_685_ = _args[6];
lean_object* v___y_686_ = _args[7];
lean_object* v___y_687_ = _args[8];
lean_object* v___y_688_ = _args[9];
lean_object* v___y_689_ = _args[10];
lean_object* v___y_690_ = _args[11];
lean_object* v___y_691_ = _args[12];
lean_object* v___y_692_ = _args[13];
lean_object* v___y_693_ = _args[14];
lean_object* v___y_694_ = _args[15];
lean_object* v___y_695_ = _args[16];
_start:
{
size_t v_sz_boxed_696_; size_t v_i_boxed_697_; lean_object* v_res_698_; 
v_sz_boxed_696_ = lean_unbox_usize(v_sz_682_);
lean_dec(v_sz_682_);
v_i_boxed_697_ = lean_unbox_usize(v_i_683_);
lean_dec(v_i_683_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2(v___x_679_, v_e_680_, v_as_681_, v_sz_boxed_696_, v_i_boxed_697_, v_b_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v_as_681_);
return v_res_698_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3(void){
_start:
{
lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_703_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__2));
v___x_704_ = l_Lean_stringToMessageData(v___x_703_);
return v___x_704_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__5(void){
_start:
{
lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_706_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__4));
v___x_707_ = l_Lean_stringToMessageData(v___x_706_);
return v___x_707_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__7(void){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__6));
v___x_710_ = l_Lean_stringToMessageData(v___x_709_);
return v___x_710_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__13(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_719_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10));
v___x_720_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__12));
v___x_721_ = l_Lean_Name_append(v___x_720_, v___x_719_);
return v___x_721_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__15(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__14));
v___x_724_ = l_Lean_stringToMessageData(v___x_723_);
return v___x_724_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__19(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_732_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__18));
v___x_733_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__17));
v___x_734_ = l_Lean_mkConst(v___x_733_, v___x_732_);
return v___x_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem___lam__1(lean_object* v_e_737_, lean_object* v_thm_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v___y_762_; uint8_t v___y_763_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_737_, v___y_739_);
v___y_762_ = _res.v0;
v___y_763_ = _res.v1;
}
if (v___y_763_ == 0)
{
lean_object* v___y_764_; uint8_t v___y_765_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getMaxGeneration___redArg(v___y_741_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
if (v___y_765_ == 0)
{
uint8_t v___x_766_; 
v___x_766_ = lean_nat_dec_lt(v___y_762_, v___y_764_);
lean_dec(v___y_764_);
lean_dec(v___y_762_);
if (v___x_766_ == 0)
{
lean_object* v___x_767_; uint8_t v_tag_768_; 
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
v___x_767_ = lean_box(0);
v_tag_768_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_768_};
return _res;
}
else
{
lean_object* v___y_769_; uint8_t v___y_770_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkMaxExtInstancesExceeded___redArg(v___y_739_, v___y_741_);
v___y_769_ = _res.v0;
v___y_770_ = _res.v1;
}
if (v___y_770_ == 0)
{
uint8_t v___x_771_; 
v___x_771_ = lean_unbox(v___y_769_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_772_ = l_Lean_Expr_cleanupAnnotations(v_e_737_);
v___x_773_ = l_Lean_Expr_isApp(v___x_772_);
if (v___x_773_ == 0)
{
lean_dec_ref(v___x_772_);
lean_dec(v___y_769_);
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
goto v___jp_759_;
}
else
{
lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_774_ = l_Lean_Expr_appFnCleanup___redArg(v___x_772_);
v___x_775_ = l_Lean_Expr_isApp(v___x_774_);
if (v___x_775_ == 0)
{
lean_dec_ref(v___x_774_);
lean_dec_ref(v___x_772_);
lean_dec(v___y_769_);
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
goto v___jp_759_;
}
else
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = l_Lean_Expr_appFnCleanup___redArg(v___x_774_);
v___x_777_ = l_Lean_Expr_isApp(v___x_776_);
if (v___x_777_ == 0)
{
lean_dec_ref(v___x_776_);
lean_dec_ref(v___x_774_);
lean_dec_ref(v___x_772_);
lean_dec(v___y_769_);
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
goto v___jp_759_;
}
else
{
lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_778_ = l_Lean_Expr_appFnCleanup___redArg(v___x_776_);
v___x_779_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__1));
v___x_780_ = l_Lean_Expr_isConstOf(v___x_778_, v___x_779_);
lean_dec_ref(v___x_778_);
if (v___x_780_ == 0)
{
lean_dec_ref(v___x_776_);
lean_dec_ref(v___x_774_);
lean_dec_ref(v___x_772_);
lean_dec(v___y_769_);
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
goto v___jp_759_;
}
else
{
lean_object* v_arg_781_; lean_object* v_arg_782_; lean_object* v_arg_783_; lean_object* v_declName_784_; lean_object* v___y_786_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_884_; lean_object* v_a_885_; lean_object* v___y_914_; uint8_t v___y_915_; 
v_arg_781_ = lean_ctor_get(v___x_772_, 1);
lean_inc_ref(v_arg_781_);
lean_dec_ref(v___x_772_);
v_arg_782_ = lean_ctor_get(v___x_774_, 1);
lean_inc_ref(v_arg_782_);
lean_dec_ref(v___x_774_);
v_arg_783_ = lean_ctor_get(v___x_776_, 1);
lean_inc_ref(v_arg_783_);
lean_dec_ref(v___x_776_);
v_declName_784_ = lean_ctor_get(v_thm_738_, 0);
lean_inc_n(v_declName_784_, 2);
lean_dec_ref(v_thm_738_);
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v_declName_784_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_914_ = _res.v0;
v___y_915_ = _res.v1;
}
if (v___y_915_ == 0)
{
lean_object* v___y_917_; lean_object* v___x_985_; 
lean_inc(v___y_914_);
v___x_985_ = lean_infer_type(v___y_914_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
if (lean_ptr_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v___x_987_; uint8_t v_transparency_988_; lean_object* v___x_989_; uint8_t v___x_990_; uint8_t v___x_991_; uint8_t v___x_992_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_985_, 1);
v___x_987_ = l_Lean_Meta_Context_config(v___y_745_);
v_transparency_988_ = lean_ctor_get_uint8(v___x_987_, 9);
lean_dec_ref(v___x_987_);
v___x_989_ = lean_box(0);
v___x_990_ = 0;
v___x_991_ = 1;
v___x_992_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_988_, v___x_991_);
if (v___x_992_ == 0)
{
lean_object* v_keyedConfig_993_; uint8_t v_trackZetaDelta_994_; lean_object* v_zetaDeltaSet_995_; lean_object* v_lctx_996_; lean_object* v_localInstances_997_; lean_object* v_defEqCtx_x3f_998_; lean_object* v_synthPendingDepth_999_; lean_object* v_customCanUnfoldPredicate_x3f_1000_; uint8_t v_univApprox_1001_; uint8_t v_inTypeClassResolution_1002_; uint8_t v_cacheInferType_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; 
v_keyedConfig_993_ = lean_ctor_get(v___y_745_, 0);
v_trackZetaDelta_994_ = lean_ctor_get_uint8(v___y_745_, sizeof(void*)*7);
v_zetaDeltaSet_995_ = lean_ctor_get(v___y_745_, 1);
v_lctx_996_ = lean_ctor_get(v___y_745_, 2);
v_localInstances_997_ = lean_ctor_get(v___y_745_, 3);
v_defEqCtx_x3f_998_ = lean_ctor_get(v___y_745_, 4);
v_synthPendingDepth_999_ = lean_ctor_get(v___y_745_, 5);
v_customCanUnfoldPredicate_x3f_1000_ = lean_ctor_get(v___y_745_, 6);
v_univApprox_1001_ = lean_ctor_get_uint8(v___y_745_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1002_ = lean_ctor_get_uint8(v___y_745_, sizeof(void*)*7 + 2);
v_cacheInferType_1003_ = lean_ctor_get_uint8(v___y_745_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_993_);
v___x_1004_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_991_, v_keyedConfig_993_);
lean_inc(v_customCanUnfoldPredicate_x3f_1000_);
lean_inc(v_synthPendingDepth_999_);
lean_inc(v_defEqCtx_x3f_998_);
lean_inc_ref(v_localInstances_997_);
lean_inc_ref(v_lctx_996_);
lean_inc(v_zetaDeltaSet_995_);
v___x_1005_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1005_, 0, v___x_1004_);
lean_ctor_set(v___x_1005_, 1, v_zetaDeltaSet_995_);
lean_ctor_set(v___x_1005_, 2, v_lctx_996_);
lean_ctor_set(v___x_1005_, 3, v_localInstances_997_);
lean_ctor_set(v___x_1005_, 4, v_defEqCtx_x3f_998_);
lean_ctor_set(v___x_1005_, 5, v_synthPendingDepth_999_);
lean_ctor_set(v___x_1005_, 6, v_customCanUnfoldPredicate_x3f_1000_);
lean_ctor_set_uint8(v___x_1005_, sizeof(void*)*7, v_trackZetaDelta_994_);
lean_ctor_set_uint8(v___x_1005_, sizeof(void*)*7 + 1, v_univApprox_1001_);
lean_ctor_set_uint8(v___x_1005_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1002_);
lean_ctor_set_uint8(v___x_1005_, sizeof(void*)*7 + 3, v_cacheInferType_1003_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_986_, v___x_989_, v___x_990_, v___x_1005_, v___y_746_, v___y_747_, v___y_748_);
v___x_1006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1006_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1005_, 7);
v___y_917_ = v___x_1006_;
goto v___jp_916_;
}
else
{
lean_object* v___x_1007_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_986_, v___x_989_, v___x_990_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___x_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1007_, 0, _res.v0);
}
v___y_917_ = v___x_1007_;
goto v___jp_916_;
}
}
else
{
lean_object* v_a_1008_; uint8_t v_tag_1009_; 
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_a_1008_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___x_985_, 1);
v_tag_1009_ = 1;
struct lean_results_1 _res = {v_a_1008_, v_tag_1009_};
return _res;
}
v___jp_916_:
{
if (lean_ptr_tag(v___y_917_) == 0)
{
lean_object* v_a_918_; lean_object* v_snd_919_; lean_object* v_fst_920_; lean_object* v_fst_921_; lean_object* v_snd_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_982_; 
v_a_918_ = lean_ctor_get(v___y_917_, 0);
lean_inc(v_a_918_);
lean_dec_ref_known(v___y_917_, 1);
v_snd_919_ = lean_ctor_get(v_a_918_, 1);
lean_inc(v_snd_919_);
v_fst_920_ = lean_ctor_get(v_a_918_, 0);
lean_inc(v_fst_920_);
lean_dec(v_a_918_);
v_fst_921_ = lean_ctor_get(v_snd_919_, 0);
v_snd_922_ = lean_ctor_get(v_snd_919_, 1);
v_isSharedCheck_982_ = !lean_is_exclusive(v_snd_919_);
if (v_isSharedCheck_982_ == 0)
{
v___x_924_ = v_snd_919_;
v_isShared_925_ = v_isSharedCheck_982_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_snd_922_);
lean_inc(v_fst_921_);
lean_dec(v_snd_919_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_982_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_926_ = l_Lean_Expr_cleanupAnnotations(v_snd_922_);
v___x_927_ = l_Lean_Expr_isApp(v___x_926_);
if (v___x_927_ == 0)
{
lean_dec_ref(v___x_926_);
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
goto v___jp_756_;
}
else
{
lean_object* v___x_928_; uint8_t v___x_929_; 
v___x_928_ = l_Lean_Expr_appFnCleanup___redArg(v___x_926_);
v___x_929_ = l_Lean_Expr_isApp(v___x_928_);
if (v___x_929_ == 0)
{
lean_dec_ref(v___x_928_);
lean_dec_ref(v___x_926_);
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
goto v___jp_756_;
}
else
{
lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_930_ = l_Lean_Expr_appFnCleanup___redArg(v___x_928_);
v___x_931_ = l_Lean_Expr_isApp(v___x_930_);
if (v___x_931_ == 0)
{
lean_dec_ref(v___x_930_);
lean_dec_ref(v___x_928_);
lean_dec_ref(v___x_926_);
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
goto v___jp_756_;
}
else
{
lean_object* v___x_932_; uint8_t v___x_933_; 
v___x_932_ = l_Lean_Expr_appFnCleanup___redArg(v___x_930_);
v___x_933_ = l_Lean_Expr_isConstOf(v___x_932_, v___x_779_);
lean_dec_ref(v___x_932_);
if (v___x_933_ == 0)
{
lean_dec_ref(v___x_930_);
lean_dec_ref(v___x_928_);
lean_dec_ref(v___x_926_);
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
goto v___jp_756_;
}
else
{
lean_object* v_arg_934_; lean_object* v_arg_935_; lean_object* v_arg_936_; lean_object* v___y_937_; uint8_t v___y_938_; 
v_arg_934_ = lean_ctor_get(v___x_926_, 1);
lean_inc_ref(v_arg_934_);
lean_dec_ref(v___x_926_);
v_arg_935_ = lean_ctor_get(v___x_928_, 1);
lean_inc_ref(v_arg_935_);
lean_dec_ref(v___x_928_);
v_arg_936_ = lean_ctor_get(v___x_930_, 1);
lean_inc_ref(v_arg_936_);
lean_dec_ref(v___x_930_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_arg_783_, v_arg_936_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_937_ = _res.v0;
v___y_938_ = _res.v1;
}
if (v___y_938_ == 0)
{
uint8_t v___x_939_; 
v___x_939_ = lean_unbox(v___y_937_);
lean_dec(v___y_937_);
if (v___x_939_ == 0)
{
lean_dec_ref(v_arg_935_);
lean_dec_ref(v_arg_934_);
lean_del_object(v___x_924_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
v___y_786_ = v_snd_922_;
goto v___jp_785_;
}
else
{
lean_object* v___y_940_; uint8_t v___y_941_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_instantiateExtTheorem___lam__0(v___x_766_, v_arg_935_, v_arg_782_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
if (v___y_941_ == 0)
{
uint8_t v___x_942_; 
v___x_942_ = lean_unbox(v___y_940_);
lean_dec(v___y_940_);
if (v___x_942_ == 0)
{
lean_dec_ref(v_arg_934_);
lean_del_object(v___x_924_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
v___y_786_ = v_snd_922_;
goto v___jp_785_;
}
else
{
lean_object* v___y_943_; uint8_t v___y_944_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_instantiateExtTheorem___lam__0(v___x_766_, v_arg_934_, v_arg_781_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (v___y_944_ == 0)
{
uint8_t v___x_945_; 
v___x_945_ = lean_unbox(v___y_943_);
lean_dec(v___y_943_);
if (v___x_945_ == 0)
{
lean_del_object(v___x_924_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v___y_769_);
v___y_786_ = v_snd_922_;
goto v___jp_785_;
}
else
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_951_; 
lean_dec(v_snd_922_);
v___x_946_ = lean_unsigned_to_nat(0u);
v___x_947_ = lean_array_get_size(v_fst_921_);
v___x_948_ = l_Array_toSubarray___redArg(v_fst_921_, v___x_946_, v___x_947_);
v___x_949_ = lean_box(0);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 1, v___x_948_);
lean_ctor_set(v___x_924_, 0, v___x_949_);
v___x_951_ = v___x_924_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_949_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v___x_948_);
v___x_951_ = v_reuseFailAlloc_978_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
size_t v_sz_952_; size_t v___x_953_; lean_object* v___y_954_; uint8_t v___y_955_; 
v_sz_952_ = lean_array_size(v_fst_920_);
v___x_953_ = ((size_t)0ULL);
lean_inc_ref(v_e_737_);
lean_inc(v_declName_784_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2(v_declName_784_, v_e_737_, v_fst_920_, v_sz_952_, v___x_953_, v___x_951_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
if (v___y_955_ == 0)
{
lean_object* v_fst_956_; 
v_fst_956_ = lean_ctor_get(v___y_954_, 0);
lean_inc(v_fst_956_);
lean_dec(v___y_954_);
if (!lean_is_scalar(v_fst_956_))
{
lean_object* v_val_975_; uint8_t v_tag_976_; 
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_val_975_ = lean_ctor_get(v_fst_956_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v_fst_956_, 1);
v_tag_976_ = 0;
struct lean_results_1 _res = {v_val_975_, v_tag_976_};
return _res;
}
else
{
lean_object* v___x_957_; lean_object* v___y_958_; uint8_t v___y_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v___x_957_ = l_Lean_mkAppN(v___y_914_, v_fst_920_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg(v___x_957_, v___y_746_);
v___y_958_ = _res.v0;
v___y_959_ = _res.v1;
}
lean_inc_ref(v_e_737_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_737_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
lean_object* v___y_962_; uint8_t v___y_963_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v___y_743_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_964_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__19, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__19_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__19);
lean_inc_ref(v_e_737_);
v___x_965_ = l_Lean_mkApp4(v___x_964_, v_e_737_, v___y_962_, v___y_960_, v___y_958_);
v___x_966_ = lean_array_get_size(v_fst_920_);
v___x_967_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__20));
v___x_968_ = lean_nat_dec_lt(v___x_946_, v___x_966_);
if (v___x_968_ == 0)
{
lean_dec(v_fst_920_);
v___y_884_ = v___x_965_;
v_a_885_ = v___x_967_;
goto v___jp_883_;
}
else
{
size_t v___x_969_; lean_object* v___y_970_; uint8_t v___y_971_; 
v___x_969_ = lean_usize_of_nat(v___x_966_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__5(v_fst_920_, v___x_953_, v___x_969_, v___x_967_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
lean_dec(v_fst_920_);
if (v___y_971_ == 0)
{
v___y_884_ = v___x_965_;
v_a_885_ = v___y_970_;
goto v___jp_883_;
}
else
{
uint8_t v_tag_972_; 
lean_dec_ref(v___x_965_);
lean_dec(v_declName_784_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_972_ = 1;
struct lean_results_1 _res = {v___y_970_, v_tag_972_};
return _res;
}
}
}
else
{
uint8_t v_tag_973_; 
lean_dec(v___y_960_);
lean_dec(v___y_958_);
lean_dec(v_fst_920_);
lean_dec(v_declName_784_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_973_ = 1;
struct lean_results_1 _res = {v___y_962_, v_tag_973_};
return _res;
}
}
else
{
uint8_t v_tag_974_; 
lean_dec(v___y_958_);
lean_dec(v_fst_920_);
lean_dec(v_declName_784_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_974_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_974_};
return _res;
}
}
}
else
{
uint8_t v_tag_977_; 
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_977_ = 1;
struct lean_results_1 _res = {v___y_954_, v_tag_977_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_979_; 
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_979_ = 1;
struct lean_results_1 _res = {v___y_943_, v_tag_979_};
return _res;
}
}
}
else
{
uint8_t v_tag_980_; 
lean_dec_ref(v_arg_934_);
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_980_ = 1;
struct lean_results_1 _res = {v___y_940_, v_tag_980_};
return _res;
}
}
}
else
{
uint8_t v_tag_981_; 
lean_dec_ref(v_arg_935_);
lean_dec_ref(v_arg_934_);
lean_del_object(v___x_924_);
lean_dec(v_snd_922_);
lean_dec(v_fst_921_);
lean_dec(v_fst_920_);
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_981_ = 1;
struct lean_results_1 _res = {v___y_937_, v_tag_981_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v_a_983_; uint8_t v_tag_984_; 
lean_dec(v___y_914_);
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_a_983_ = lean_ctor_get(v___y_917_, 0);
lean_inc(v_a_983_);
lean_dec_ref_known(v___y_917_, 1);
v_tag_984_ = 1;
struct lean_results_1 _res = {v_a_983_, v_tag_984_};
return _res;
}
}
}
else
{
uint8_t v_tag_1010_; 
lean_dec(v_declName_784_);
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec_ref(v_arg_781_);
lean_dec(v___y_769_);
lean_dec_ref(v_e_737_);
v_tag_1010_ = 1;
struct lean_results_1 _res = {v___y_914_, v_tag_1010_};
return _res;
}
v___jp_785_:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___y_798_; uint8_t v___y_799_; 
v___x_787_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3);
v___x_788_ = l_Lean_MessageData_ofName(v_declName_784_);
v___x_789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_787_);
lean_ctor_set(v___x_789_, 1, v___x_788_);
v___x_790_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4);
v___x_791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_791_, 0, v___x_789_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = l_Lean_indentExpr(v_e_737_);
v___x_793_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_791_);
lean_ctor_set(v___x_793_, 1, v___x_792_);
v___x_794_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__5, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__5_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__5);
v___x_795_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_793_);
lean_ctor_set(v___x_795_, 1, v___x_794_);
v___x_796_ = l_Lean_indentExpr(v___y_786_);
v___x_797_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_797_, 0, v___x_795_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_743_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
uint8_t v_verbose_800_; 
v_verbose_800_ = lean_ctor_get_uint8(v___y_798_, 0);
lean_dec(v___y_798_);
if (v_verbose_800_ == 0)
{
lean_dec_ref_known(v___x_797_, 2);
goto v___jp_753_;
}
else
{
lean_object* v___y_801_; uint8_t v___y_802_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_797_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
if (v___y_802_ == 0)
{
lean_dec(v___y_801_);
goto v___jp_753_;
}
else
{
struct lean_results_1 _res = {v___y_801_, v___y_802_};
return _res;
}
}
}
else
{
uint8_t v_tag_803_; 
lean_dec_ref_known(v___x_797_, 2);
v_tag_803_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_803_};
return _res;
}
}
v___jp_804_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___y_814_; uint8_t v___y_815_; 
v___x_805_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__3);
v___x_806_ = l_Lean_MessageData_ofName(v_declName_784_);
v___x_807_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_807_, 0, v___x_805_);
lean_ctor_set(v___x_807_, 1, v___x_806_);
v___x_808_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__2___closed__4);
v___x_809_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_807_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v___x_810_ = l_Lean_indentExpr(v_e_737_);
v___x_811_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_809_);
lean_ctor_set(v___x_811_, 1, v___x_810_);
v___x_812_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__7, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__7_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__7);
v___x_813_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_813_, 0, v___x_811_);
lean_ctor_set(v___x_813_, 1, v___x_812_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_743_);
v___y_814_ = _res.v0;
v___y_815_ = _res.v1;
}
if (v___y_815_ == 0)
{
uint8_t v_verbose_816_; 
v_verbose_816_ = lean_ctor_get_uint8(v___y_814_, 0);
lean_dec(v___y_814_);
if (v_verbose_816_ == 0)
{
lean_dec_ref_known(v___x_813_, 2);
goto v___jp_750_;
}
else
{
lean_object* v___y_817_; uint8_t v___y_818_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_813_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_817_ = _res.v0;
v___y_818_ = _res.v1;
}
if (v___y_818_ == 0)
{
lean_dec(v___y_817_);
goto v___jp_750_;
}
else
{
struct lean_results_1 _res = {v___y_817_, v___y_818_};
return _res;
}
}
}
else
{
uint8_t v_tag_819_; 
lean_dec_ref_known(v___x_813_, 2);
v_tag_819_ = 1;
struct lean_results_1 _res = {v___y_814_, v_tag_819_};
return _res;
}
}
v___jp_820_:
{
lean_object* v___y_829_; uint8_t v___y_830_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_737_, v___y_823_);
v___y_829_ = _res.v0;
v___y_830_ = _res.v1;
}
lean_dec_ref(v_e_737_);
if (v___y_830_ == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___y_835_; uint8_t v___y_836_; 
v___x_831_ = lean_unsigned_to_nat(1u);
v___x_832_ = lean_nat_add(v___y_829_, v___x_831_);
lean_dec(v___y_829_);
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v_declName_784_);
v___x_834_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewRawFact___redArg(v___y_821_, v___y_822_, v___x_832_, v___x_833_, v___x_834_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
if (v___y_836_ == 0)
{
lean_object* v___x_837_; lean_object* v_toGoalState_838_; lean_object* v_mvarId_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_881_; 
lean_dec(v___y_835_);
v___x_837_ = lean_st_ref_take(v___y_823_);
v_toGoalState_838_ = lean_ctor_get(v___x_837_, 0);
v_mvarId_839_ = lean_ctor_get(v___x_837_, 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_881_ == 0)
{
v___x_841_ = v___x_837_;
v_isShared_842_ = v_isSharedCheck_881_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_mvarId_839_);
lean_inc(v_toGoalState_838_);
lean_dec(v___x_837_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_881_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v_nextDeclIdx_843_; lean_object* v_enodeMap_844_; lean_object* v_exprs_845_; lean_object* v_parents_846_; lean_object* v_congrTable_847_; lean_object* v_appMap_848_; lean_object* v_indicesFound_849_; lean_object* v_toProcess_850_; lean_object* v_internalizing_851_; uint8_t v_inconsistent_852_; lean_object* v_nextIdx_853_; lean_object* v_newRawFacts_854_; lean_object* v_facts_855_; lean_object* v_extThms_856_; lean_object* v_numExtInstances_857_; lean_object* v_ematch_858_; lean_object* v_inj_859_; lean_object* v_split_860_; lean_object* v_clean_861_; lean_object* v_sstates_862_; lean_object* v_goalStack_863_; uint64_t v_introBase_864_; lean_object* v_numIntros_865_; lean_object* v_relevance_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_880_; 
v_nextDeclIdx_843_ = lean_ctor_get(v_toGoalState_838_, 0);
v_enodeMap_844_ = lean_ctor_get(v_toGoalState_838_, 1);
v_exprs_845_ = lean_ctor_get(v_toGoalState_838_, 2);
v_parents_846_ = lean_ctor_get(v_toGoalState_838_, 3);
v_congrTable_847_ = lean_ctor_get(v_toGoalState_838_, 4);
v_appMap_848_ = lean_ctor_get(v_toGoalState_838_, 5);
v_indicesFound_849_ = lean_ctor_get(v_toGoalState_838_, 6);
v_toProcess_850_ = lean_ctor_get(v_toGoalState_838_, 7);
v_internalizing_851_ = lean_ctor_get(v_toGoalState_838_, 8);
v_inconsistent_852_ = lean_ctor_get_uint8(v_toGoalState_838_, sizeof(void*)*22 + 8);
v_nextIdx_853_ = lean_ctor_get(v_toGoalState_838_, 9);
v_newRawFacts_854_ = lean_ctor_get(v_toGoalState_838_, 10);
v_facts_855_ = lean_ctor_get(v_toGoalState_838_, 11);
v_extThms_856_ = lean_ctor_get(v_toGoalState_838_, 12);
v_numExtInstances_857_ = lean_ctor_get(v_toGoalState_838_, 13);
v_ematch_858_ = lean_ctor_get(v_toGoalState_838_, 14);
v_inj_859_ = lean_ctor_get(v_toGoalState_838_, 15);
v_split_860_ = lean_ctor_get(v_toGoalState_838_, 16);
v_clean_861_ = lean_ctor_get(v_toGoalState_838_, 17);
v_sstates_862_ = lean_ctor_get(v_toGoalState_838_, 18);
v_goalStack_863_ = lean_ctor_get(v_toGoalState_838_, 19);
v_introBase_864_ = lean_ctor_get_uint64(v_toGoalState_838_, sizeof(void*)*22);
v_numIntros_865_ = lean_ctor_get(v_toGoalState_838_, 20);
v_relevance_866_ = lean_ctor_get(v_toGoalState_838_, 21);
v_isSharedCheck_880_ = !lean_is_exclusive(v_toGoalState_838_);
if (v_isSharedCheck_880_ == 0)
{
v___x_868_ = v_toGoalState_838_;
v_isShared_869_ = v_isSharedCheck_880_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_relevance_866_);
lean_inc(v_numIntros_865_);
lean_inc(v_goalStack_863_);
lean_inc(v_sstates_862_);
lean_inc(v_clean_861_);
lean_inc(v_split_860_);
lean_inc(v_inj_859_);
lean_inc(v_ematch_858_);
lean_inc(v_numExtInstances_857_);
lean_inc(v_extThms_856_);
lean_inc(v_facts_855_);
lean_inc(v_newRawFacts_854_);
lean_inc(v_nextIdx_853_);
lean_inc(v_internalizing_851_);
lean_inc(v_toProcess_850_);
lean_inc(v_indicesFound_849_);
lean_inc(v_appMap_848_);
lean_inc(v_congrTable_847_);
lean_inc(v_parents_846_);
lean_inc(v_exprs_845_);
lean_inc(v_enodeMap_844_);
lean_inc(v_nextDeclIdx_843_);
lean_dec(v_toGoalState_838_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_880_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_870_ = lean_box(0);
v___x_871_ = lean_nat_add(v_numExtInstances_857_, v___x_831_);
lean_dec(v_numExtInstances_857_);
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 13, v___x_871_);
v___x_873_ = v___x_868_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_nextDeclIdx_843_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_enodeMap_844_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v_exprs_845_);
lean_ctor_set(v_reuseFailAlloc_879_, 3, v_parents_846_);
lean_ctor_set(v_reuseFailAlloc_879_, 4, v_congrTable_847_);
lean_ctor_set(v_reuseFailAlloc_879_, 5, v_appMap_848_);
lean_ctor_set(v_reuseFailAlloc_879_, 6, v_indicesFound_849_);
lean_ctor_set(v_reuseFailAlloc_879_, 7, v_toProcess_850_);
lean_ctor_set(v_reuseFailAlloc_879_, 8, v_internalizing_851_);
lean_ctor_set(v_reuseFailAlloc_879_, 9, v_nextIdx_853_);
lean_ctor_set(v_reuseFailAlloc_879_, 10, v_newRawFacts_854_);
lean_ctor_set(v_reuseFailAlloc_879_, 11, v_facts_855_);
lean_ctor_set(v_reuseFailAlloc_879_, 12, v_extThms_856_);
lean_ctor_set(v_reuseFailAlloc_879_, 13, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_879_, 14, v_ematch_858_);
lean_ctor_set(v_reuseFailAlloc_879_, 15, v_inj_859_);
lean_ctor_set(v_reuseFailAlloc_879_, 16, v_split_860_);
lean_ctor_set(v_reuseFailAlloc_879_, 17, v_clean_861_);
lean_ctor_set(v_reuseFailAlloc_879_, 18, v_sstates_862_);
lean_ctor_set(v_reuseFailAlloc_879_, 19, v_goalStack_863_);
lean_ctor_set(v_reuseFailAlloc_879_, 20, v_numIntros_865_);
lean_ctor_set(v_reuseFailAlloc_879_, 21, v_relevance_866_);
lean_ctor_set_uint8(v_reuseFailAlloc_879_, sizeof(void*)*22 + 8, v_inconsistent_852_);
lean_ctor_set_uint64(v_reuseFailAlloc_879_, sizeof(void*)*22, v_introBase_864_);
v___x_873_ = v_reuseFailAlloc_879_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_875_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 0, v___x_873_);
v___x_875_ = v___x_841_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_mvarId_839_);
v___x_875_ = v_reuseFailAlloc_878_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_876_; uint8_t v_tag_877_; 
v___x_876_ = lean_st_ref_put(v___y_823_, v___x_875_);
v_tag_877_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_877_};
return _res;
}
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_835_, v___y_836_};
return _res;
}
}
else
{
uint8_t v_tag_882_; 
lean_dec_ref(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v_declName_784_);
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_829_, v_tag_882_};
return _res;
}
}
v___jp_883_:
{
uint8_t v___x_886_; uint8_t v___x_887_; uint8_t v___x_888_; lean_object* v___y_889_; uint8_t v___y_890_; 
v___x_886_ = 1;
v___x_887_ = lean_unbox(v___y_769_);
v___x_888_ = lean_unbox(v___y_769_);
lean_dec(v___y_769_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_a_885_, v___y_884_, v___x_887_, v___x_766_, v___x_888_, v___x_766_, v___x_886_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_889_ = _res.v0;
v___y_890_ = _res.v1;
}
lean_dec_ref(v_a_885_);
if (v___y_890_ == 0)
{
lean_object* v___y_891_; uint8_t v___y_892_; lean_object* v___x_893_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__3___redArg(v___y_889_, v___y_746_);
v___y_891_ = _res.v0;
v___y_892_ = _res.v1;
}
lean_inc(v___y_891_);
v___x_893_ = lean_infer_type(v___y_891_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
if (lean_ptr_tag(v___x_893_) == 0)
{
lean_object* v_a_894_; uint8_t v___x_895_; 
v_a_894_ = lean_ctor_get(v___x_893_, 0);
lean_inc(v_a_894_);
lean_dec_ref_known(v___x_893_, 1);
v___x_895_ = l_Lean_Expr_hasMVar(v___y_891_);
if (v___x_895_ == 0)
{
uint8_t v___x_896_; 
v___x_896_ = l_Lean_Expr_hasMVar(v_a_894_);
if (v___x_896_ == 0)
{
lean_object* v_toCold_897_; lean_object* v_options_898_; uint8_t v_hasTrace_899_; 
v_toCold_897_ = lean_ctor_get(v___y_747_, 0);
v_options_898_ = lean_ctor_get(v_toCold_897_, 2);
v_hasTrace_899_ = lean_ctor_get_uint8(v_options_898_, sizeof(void*)*1);
if (v_hasTrace_899_ == 0)
{
v___y_821_ = v___y_891_;
v___y_822_ = v_a_894_;
v___y_823_ = v___y_739_;
v___y_824_ = v___y_741_;
v___y_825_ = v___y_745_;
v___y_826_ = v___y_746_;
v___y_827_ = v___y_747_;
v___y_828_ = v___y_748_;
goto v___jp_820_;
}
else
{
lean_object* v_inheritedTraceOptions_900_; lean_object* v___x_901_; lean_object* v___x_902_; uint8_t v___x_903_; 
v_inheritedTraceOptions_900_ = lean_ctor_get(v_toCold_897_, 11);
v___x_901_ = ((lean_object*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__10));
v___x_902_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__13, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__13_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__13);
v___x_903_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_900_, v_options_898_, v___x_902_);
if (v___x_903_ == 0)
{
v___y_821_ = v___y_891_;
v___y_822_ = v_a_894_;
v___y_823_ = v___y_739_;
v___y_824_ = v___y_741_;
v___y_825_ = v___y_745_;
v___y_826_ = v___y_746_;
v___y_827_ = v___y_747_;
v___y_828_ = v___y_748_;
goto v___jp_820_;
}
else
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___y_909_; uint8_t v___y_910_; 
lean_inc(v_declName_784_);
v___x_904_ = l_Lean_MessageData_ofName(v_declName_784_);
v___x_905_ = lean_obj_once(&l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__15, &l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__15_once, _init_l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___closed__15);
v___x_906_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_904_);
lean_ctor_set(v___x_906_, 1, v___x_905_);
lean_inc(v_a_894_);
v___x_907_ = l_Lean_MessageData_ofExpr(v_a_894_);
v___x_908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_906_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg(v___x_901_, v___x_908_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v___y_909_ = _res.v0;
v___y_910_ = _res.v1;
}
if (v___y_910_ == 0)
{
lean_dec(v___y_909_);
v___y_821_ = v___y_891_;
v___y_822_ = v_a_894_;
v___y_823_ = v___y_739_;
v___y_824_ = v___y_741_;
v___y_825_ = v___y_745_;
v___y_826_ = v___y_746_;
v___y_827_ = v___y_747_;
v___y_828_ = v___y_748_;
goto v___jp_820_;
}
else
{
lean_dec(v_a_894_);
lean_dec(v___y_891_);
lean_dec(v_declName_784_);
lean_dec_ref(v_e_737_);
struct lean_results_1 _res = {v___y_909_, v___y_910_};
return _res;
}
}
}
}
else
{
lean_dec(v_a_894_);
lean_dec(v___y_891_);
goto v___jp_804_;
}
}
else
{
lean_dec(v_a_894_);
lean_dec(v___y_891_);
goto v___jp_804_;
}
}
else
{
lean_object* v_a_911_; uint8_t v_tag_912_; 
lean_dec(v___y_891_);
lean_dec(v_declName_784_);
lean_dec_ref(v_e_737_);
v_a_911_ = lean_ctor_get(v___x_893_, 0);
lean_inc(v_a_911_);
lean_dec_ref_known(v___x_893_, 1);
v_tag_912_ = 1;
struct lean_results_1 _res = {v_a_911_, v_tag_912_};
return _res;
}
}
else
{
uint8_t v_tag_913_; 
lean_dec(v_declName_784_);
lean_dec_ref(v_e_737_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_889_, v_tag_913_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1011_; uint8_t v_tag_1012_; 
lean_dec(v___y_769_);
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
v___x_1011_ = lean_box(0);
v_tag_1012_ = 0;
struct lean_results_1 _res = {v___x_1011_, v_tag_1012_};
return _res;
}
}
else
{
uint8_t v_tag_1013_; 
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
v_tag_1013_ = 1;
struct lean_results_1 _res = {v___y_769_, v_tag_1013_};
return _res;
}
}
}
else
{
uint8_t v_tag_1014_; 
lean_dec(v___y_762_);
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
v_tag_1014_ = 1;
struct lean_results_1 _res = {v___y_764_, v_tag_1014_};
return _res;
}
}
else
{
uint8_t v_tag_1015_; 
lean_dec_ref(v_thm_738_);
lean_dec_ref(v_e_737_);
v_tag_1015_ = 1;
struct lean_results_1 _res = {v___y_762_, v_tag_1015_};
return _res;
}
v___jp_750_:
{
lean_object* v___x_751_; uint8_t v_tag_752_; 
v___x_751_ = lean_box(0);
v_tag_752_ = 0;
struct lean_results_1 _res = {v___x_751_, v_tag_752_};
return _res;
}
v___jp_753_:
{
lean_object* v___x_754_; uint8_t v_tag_755_; 
v___x_754_ = lean_box(0);
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
v___jp_756_:
{
lean_object* v___x_757_; uint8_t v_tag_758_; 
v___x_757_ = lean_box(0);
v_tag_758_ = 0;
struct lean_results_1 _res = {v___x_757_, v_tag_758_};
return _res;
}
v___jp_759_:
{
lean_object* v___x_760_; uint8_t v_tag_761_; 
v___x_760_ = lean_box(0);
v_tag_761_ = 0;
struct lean_results_1 _res = {v___x_760_, v_tag_761_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___boxed(lean_object* v_e_1016_, lean_object* v_thm_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_instantiateExtTheorem___lam__1(v_e_1016_, v_thm_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec(v___y_1018_);
return v_res_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem(lean_object* v_thm_1030_, lean_object* v_e_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v___f_1043_; uint8_t v___x_1044_; 
v___f_1043_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_instantiateExtTheorem___lam__1___boxed), 13, 2);
lean_closure_set(v___f_1043_, 0, v_e_1031_);
lean_closure_set(v___f_1043_, 1, v_thm_1030_);
v___x_1044_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__6___redArg(v___f_1043_, v___x_1044_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instantiateExtTheorem___boxed(lean_object* v_thm_1047_, lean_object* v_e_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_instantiateExtTheorem(v_thm_1047_, v_e_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec(v_a_1049_);
return v_res_1060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0(lean_object* v_mvarId_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___redArg(v_mvarId_1061_, v___y_1069_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0___boxed(lean_object* v_mvarId_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0(v_mvarId_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec(v_mvarId_1075_);
return v_res_1087_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1(lean_object* v_mvarId_1088_, lean_object* v_val_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___redArg(v_mvarId_1088_, v_val_1089_, v___y_1097_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1___boxed(lean_object* v_mvarId_1103_, lean_object* v_val_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1(v_mvarId_1103_, v_val_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec(v___y_1105_);
return v_res_1116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4(lean_object* v_cls_1117_, lean_object* v_msg_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___redArg(v_cls_1117_, v_msg_1118_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4___boxed(lean_object* v_cls_1132_, lean_object* v_msg_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v_res_1145_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__4(v_cls_1132_, v_msg_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v_res_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1145_, 0, _res.v0);
}
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
lean_dec(v___y_1134_);
return v_res_1145_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0(lean_object* v_00_u03b2_1146_, lean_object* v_x_1147_, lean_object* v_x_1148_){
_start:
{
uint8_t v___x_1149_; 
v___x_1149_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___redArg(v_x_1147_, v_x_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1150_, lean_object* v_x_1151_, lean_object* v_x_1152_){
_start:
{
uint8_t v_res_1153_; lean_object* v_r_1154_; 
v_res_1153_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0(v_00_u03b2_1150_, v_x_1151_, v_x_1152_);
lean_dec(v_x_1152_);
lean_dec_ref(v_x_1151_);
v_r_1154_ = lean_box(v_res_1153_);
return v_r_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2(lean_object* v_00_u03b2_1155_, lean_object* v_x_1156_, lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2___redArg(v_x_1156_, v_x_1157_, v_x_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_1160_, lean_object* v_x_1161_, size_t v_x_1162_, lean_object* v_x_1163_){
_start:
{
uint8_t v___x_1164_; 
v___x_1164_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___redArg(v_x_1161_, v_x_1162_, v_x_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_1165_, lean_object* v_x_1166_, lean_object* v_x_1167_, lean_object* v_x_1168_){
_start:
{
size_t v_x_171269__boxed_1169_; uint8_t v_res_1170_; lean_object* v_r_1171_; 
v_x_171269__boxed_1169_ = lean_unbox_usize(v_x_1167_);
lean_dec(v_x_1167_);
v_res_1170_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3(v_00_u03b2_1165_, v_x_1166_, v_x_171269__boxed_1169_, v_x_1168_);
lean_dec(v_x_1168_);
lean_dec_ref(v_x_1166_);
v_r_1171_ = lean_box(v_res_1170_);
return v_r_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_1172_, lean_object* v_x_1173_, size_t v_x_1174_, size_t v_x_1175_, lean_object* v_x_1176_, lean_object* v_x_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___redArg(v_x_1173_, v_x_1174_, v_x_1175_, v_x_1176_, v_x_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_1179_, lean_object* v_x_1180_, lean_object* v_x_1181_, lean_object* v_x_1182_, lean_object* v_x_1183_, lean_object* v_x_1184_){
_start:
{
size_t v_x_171280__boxed_1185_; size_t v_x_171281__boxed_1186_; lean_object* v_res_1187_; 
v_x_171280__boxed_1185_ = lean_unbox_usize(v_x_1181_);
lean_dec(v_x_1181_);
v_x_171281__boxed_1186_ = lean_unbox_usize(v_x_1182_);
lean_dec(v_x_1182_);
v_res_1187_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6(v_00_u03b2_1179_, v_x_1180_, v_x_171280__boxed_1185_, v_x_171281__boxed_1186_, v_x_1183_, v_x_1184_);
return v_res_1187_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9(lean_object* v_00_u03b2_1188_, lean_object* v_keys_1189_, lean_object* v_vals_1190_, lean_object* v_heq_1191_, lean_object* v_k_1192_, uint8_t v_miss_1193_, size_t v_i_1194_){
_start:
{
uint8_t v___x_1195_; 
v___x_1195_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___redArg(v_keys_1189_, v_k_1192_, v_miss_1193_, v_i_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9___boxed(lean_object* v_00_u03b2_1196_, lean_object* v_keys_1197_, lean_object* v_vals_1198_, lean_object* v_heq_1199_, lean_object* v_k_1200_, lean_object* v_miss_1201_, lean_object* v_i_1202_){
_start:
{
uint8_t v_miss_boxed_1203_; size_t v_i_boxed_1204_; uint8_t v_res_1205_; lean_object* v_r_1206_; 
v_miss_boxed_1203_ = lean_unbox(v_miss_1201_);
v_i_boxed_1204_ = lean_unbox_usize(v_i_1202_);
lean_dec(v_i_1202_);
v_res_1205_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__0_spec__0_spec__3_spec__9(v_00_u03b2_1196_, v_keys_1197_, v_vals_1198_, v_heq_1199_, v_k_1200_, v_miss_boxed_1203_, v_i_boxed_1204_);
lean_dec(v_k_1200_);
lean_dec_ref(v_vals_1198_);
lean_dec_ref(v_keys_1197_);
v_r_1206_ = lean_box(v_res_1205_);
return v_r_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12(lean_object* v_00_u03b2_1207_, lean_object* v_n_1208_, lean_object* v_k_1209_, lean_object* v_v_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12___redArg(v_n_1208_, v_k_1209_, v_v_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13(lean_object* v_00_u03b2_1212_, size_t v_depth_1213_, lean_object* v_keys_1214_, lean_object* v_vals_1215_, lean_object* v_heq_1216_, lean_object* v_i_1217_, lean_object* v_entries_1218_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___redArg(v_depth_1213_, v_keys_1214_, v_vals_1215_, v_i_1217_, v_entries_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13___boxed(lean_object* v_00_u03b2_1220_, lean_object* v_depth_1221_, lean_object* v_keys_1222_, lean_object* v_vals_1223_, lean_object* v_heq_1224_, lean_object* v_i_1225_, lean_object* v_entries_1226_){
_start:
{
size_t v_depth_boxed_1227_; lean_object* v_res_1228_; 
v_depth_boxed_1227_ = lean_unbox_usize(v_depth_1221_);
lean_dec(v_depth_1221_);
v_res_1228_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__13(v_00_u03b2_1220_, v_depth_boxed_1227_, v_keys_1222_, v_vals_1223_, v_heq_1224_, v_i_1225_, v_entries_1226_);
lean_dec_ref(v_vals_1223_);
lean_dec_ref(v_keys_1222_);
return v_res_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12_spec__13(lean_object* v_00_u03b2_1229_, lean_object* v_x_1230_, lean_object* v_x_1231_, lean_object* v_x_1232_, lean_object* v_x_1233_){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_instantiateExtTheorem_spec__1_spec__2_spec__6_spec__12_spec__13___redArg(v_x_1230_, v_x_1231_, v_x_1232_, v_x_1233_);
return v___x_1234_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Ext(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Ext(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Ext(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Ext(builtin);
}
#ifdef __cplusplus
}
#endif
