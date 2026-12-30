// Lean compiler output
// Module: Lean.Meta.Tactic.AuxLemma
// Imports: public import Lean.AddDecl public import Lean.DefEqAttrib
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_MessageData_nil;
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_defeqAttr;
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_DeclNameGenerator_mkUniqueName(lean_object*, lean_object*, lean_object*);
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
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object*);
extern lean_object* l_Lean_nativeComputationRefExt;
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_instBEqAuxLemmaKey_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instBEqAuxLemmaKey_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instBEqAuxLemmaKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instBEqAuxLemmaKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instBEqAuxLemmaKey___closed__0 = (const lean_object*)&l_Lean_Meta_instBEqAuxLemmaKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instBEqAuxLemmaKey = (const lean_object*)&l_Lean_Meta_instBEqAuxLemmaKey___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Meta_instHashableAuxLemmaKey_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instHashableAuxLemmaKey_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_instHashableAuxLemmaKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instHashableAuxLemmaKey_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instHashableAuxLemmaKey___closed__0 = (const lean_object*)&l_Lean_Meta_instHashableAuxLemmaKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instHashableAuxLemmaKey = (const lean_object*)&l_Lean_Meta_instHashableAuxLemmaKey___closed__0_value;
static lean_once_cell_t l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0;
static lean_once_cell_t l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedAuxLemmas_default;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedAuxLemmas;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "auxLemmasExt"};
static const lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(95, 124, 117, 209, 228, 238, 156, 196)}};
static const lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_auxLemmasExt;
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_mkAuxLemma___lam__2(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot add attribute `["};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` to declaration `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__6_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__8 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__8_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0;
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1;
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2;
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3;
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4;
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5;
static lean_once_cell_t l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkAuxLemma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_proof"};
static const lean_object* l_Lean_Meta_mkAuxLemma___closed__0 = (const lean_object*)&l_Lean_Meta_mkAuxLemma___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkAuxLemma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkAuxLemma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 32, 192, 173, 72, 22, 234, 250)}};
static const lean_object* l_Lean_Meta_mkAuxLemma___closed__1 = (const lean_object*)&l_Lean_Meta_mkAuxLemma___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxLemma(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_instBEqAuxLemmaKey_beq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_type_3_; uint8_t v_isPrivate_4_; uint8_t v_defeq_5_; lean_object* v_type_6_; uint8_t v_isPrivate_7_; uint8_t v_defeq_8_; uint8_t v___y_10_; uint8_t v___x_11_; 
v_type_3_ = lean_ctor_get(v_x_1_, 0);
v_isPrivate_4_ = lean_ctor_get_uint8(v_x_1_, sizeof(void*)*1);
v_defeq_5_ = lean_ctor_get_uint8(v_x_1_, sizeof(void*)*1 + 1);
v_type_6_ = lean_ctor_get(v_x_2_, 0);
v_isPrivate_7_ = lean_ctor_get_uint8(v_x_2_, sizeof(void*)*1);
v_defeq_8_ = lean_ctor_get_uint8(v_x_2_, sizeof(void*)*1 + 1);
v___x_11_ = lean_expr_eqv(v_type_3_, v_type_6_);
if (v___x_11_ == 0)
{
return v___x_11_;
}
else
{
if (v_isPrivate_7_ == 0)
{
if (v_isPrivate_4_ == 0)
{
v___y_10_ = v___x_11_;
goto v___jp_9_;
}
else
{
return v_isPrivate_7_;
}
}
else
{
if (v_isPrivate_4_ == 0)
{
return v_isPrivate_4_;
}
else
{
v___y_10_ = v_isPrivate_4_;
goto v___jp_9_;
}
}
}
v___jp_9_:
{
if (v_defeq_8_ == 0)
{
if (v_defeq_5_ == 0)
{
return v___y_10_;
}
else
{
return v_defeq_8_;
}
}
else
{
return v_defeq_5_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instBEqAuxLemmaKey_beq___boxed(lean_object* v_x_12_, lean_object* v_x_13_){
_start:
{
uint8_t v_res_14_; lean_object* v_r_15_; 
v_res_14_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_12_, v_x_13_);
lean_dec_ref(v_x_13_);
lean_dec_ref(v_x_12_);
v_r_15_ = lean_box(v_res_14_);
return v_r_15_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_instHashableAuxLemmaKey_hash(lean_object* v_t_18_){
_start:
{
lean_object* v_type_19_; uint8_t v_isPrivate_20_; uint8_t v_defeq_21_; uint64_t v___x_22_; uint64_t v___y_24_; 
v_type_19_ = lean_ctor_get(v_t_18_, 0);
v_isPrivate_20_ = lean_ctor_get_uint8(v_t_18_, sizeof(void*)*1);
v_defeq_21_ = lean_ctor_get_uint8(v_t_18_, sizeof(void*)*1 + 1);
v___x_22_ = l_Lean_Expr_hash(v_type_19_);
if (v_isPrivate_20_ == 0)
{
uint64_t v___x_30_; 
v___x_30_ = 13ULL;
v___y_24_ = v___x_30_;
goto v___jp_23_;
}
else
{
uint64_t v___x_31_; 
v___x_31_ = 11ULL;
v___y_24_ = v___x_31_;
goto v___jp_23_;
}
v___jp_23_:
{
uint64_t v___x_25_; 
v___x_25_ = lean_uint64_mix_hash(v___x_22_, v___y_24_);
if (v_defeq_21_ == 0)
{
uint64_t v___x_26_; uint64_t v___x_27_; 
v___x_26_ = 13ULL;
v___x_27_ = lean_uint64_mix_hash(v___x_25_, v___x_26_);
return v___x_27_;
}
else
{
uint64_t v___x_28_; uint64_t v___x_29_; 
v___x_28_ = 11ULL;
v___x_29_ = lean_uint64_mix_hash(v___x_25_, v___x_28_);
return v___x_29_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instHashableAuxLemmaKey_hash___boxed(lean_object* v_t_32_){
_start:
{
uint64_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_t_32_);
lean_dec_ref(v_t_32_);
v_r_34_ = lean_box_uint64(v_res_33_);
return v_r_34_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0(void){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_37_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1(void){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
return v___x_39_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedAuxLemmas_default(void){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1);
return v___x_40_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedAuxLemmas(void){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Meta_instInhabitedAuxLemmas_default;
return v___x_41_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(lean_object* v___x_42_){
_start:
{
uint8_t v_tag_44_; 
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_44_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object* v___x_45_, lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(v___x_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
return v_res_47_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_48_; lean_object* v___f_49_; 
v___x_48_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__1);
v___f_49_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_49_, 0, v___x_48_);
return v___f_49_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v___f_58_ = lean_obj_once(&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_);
v___x_59_ = lean_box(0);
v___x_60_ = lean_box(1);
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_));
v___x_62_ = 0;
return l_Lean_registerEnvExtension___redArg(v___f_58_, v___x_59_, v___x_60_, v___x_61_, v___x_62_, v___x_62_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_();
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(lean_object* v_kind_67_, lean_object* v___y_68_){
_start:
{
lean_object* v___x_70_; lean_object* v_auxDeclNGen_71_; lean_object* v___x_72_; lean_object* v_env_73_; lean_object* v___x_74_; lean_object* v_fst_75_; lean_object* v_snd_76_; lean_object* v___x_77_; lean_object* v_env_78_; lean_object* v_nextMacroScope_79_; lean_object* v_ngen_80_; lean_object* v_traceState_81_; lean_object* v_cache_82_; lean_object* v_recordedDeps_83_; lean_object* v_messages_84_; lean_object* v_infoState_85_; lean_object* v_snapshotTasks_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_95_; 
v___x_70_ = lean_st_ref_get(v___y_68_);
v_auxDeclNGen_71_ = lean_ctor_get(v___x_70_, 3);
lean_inc_ref(v_auxDeclNGen_71_);
lean_dec(v___x_70_);
v___x_72_ = lean_st_ref_get(v___y_68_);
v_env_73_ = lean_ctor_get(v___x_72_, 0);
lean_inc_ref(v_env_73_);
lean_dec(v___x_72_);
v___x_74_ = l_Lean_DeclNameGenerator_mkUniqueName(v_env_73_, v_auxDeclNGen_71_, v_kind_67_);
v_fst_75_ = lean_ctor_get(v___x_74_, 0);
lean_inc(v_fst_75_);
v_snd_76_ = lean_ctor_get(v___x_74_, 1);
lean_inc(v_snd_76_);
lean_dec_ref(v___x_74_);
v___x_77_ = lean_st_ref_take(v___y_68_);
v_env_78_ = lean_ctor_get(v___x_77_, 0);
v_nextMacroScope_79_ = lean_ctor_get(v___x_77_, 1);
v_ngen_80_ = lean_ctor_get(v___x_77_, 2);
v_traceState_81_ = lean_ctor_get(v___x_77_, 4);
v_cache_82_ = lean_ctor_get(v___x_77_, 5);
v_recordedDeps_83_ = lean_ctor_get(v___x_77_, 6);
v_messages_84_ = lean_ctor_get(v___x_77_, 7);
v_infoState_85_ = lean_ctor_get(v___x_77_, 8);
v_snapshotTasks_86_ = lean_ctor_get(v___x_77_, 9);
v_isSharedCheck_95_ = !lean_is_exclusive(v___x_77_);
if (v_isSharedCheck_95_ == 0)
{
lean_object* v_unused_96_; 
v_unused_96_ = lean_ctor_get(v___x_77_, 3);
lean_dec(v_unused_96_);
v___x_88_ = v___x_77_;
v_isShared_89_ = v_isSharedCheck_95_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_snapshotTasks_86_);
lean_inc(v_infoState_85_);
lean_inc(v_messages_84_);
lean_inc(v_recordedDeps_83_);
lean_inc(v_cache_82_);
lean_inc(v_traceState_81_);
lean_inc(v_ngen_80_);
lean_inc(v_nextMacroScope_79_);
lean_inc(v_env_78_);
lean_dec(v___x_77_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_95_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v___x_91_; 
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 3, v_snd_76_);
v___x_91_ = v___x_88_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_env_78_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v_nextMacroScope_79_);
lean_ctor_set(v_reuseFailAlloc_94_, 2, v_ngen_80_);
lean_ctor_set(v_reuseFailAlloc_94_, 3, v_snd_76_);
lean_ctor_set(v_reuseFailAlloc_94_, 4, v_traceState_81_);
lean_ctor_set(v_reuseFailAlloc_94_, 5, v_cache_82_);
lean_ctor_set(v_reuseFailAlloc_94_, 6, v_recordedDeps_83_);
lean_ctor_set(v_reuseFailAlloc_94_, 7, v_messages_84_);
lean_ctor_set(v_reuseFailAlloc_94_, 8, v_infoState_85_);
lean_ctor_set(v_reuseFailAlloc_94_, 9, v_snapshotTasks_86_);
v___x_91_ = v_reuseFailAlloc_94_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
lean_object* v___x_92_; uint8_t v_tag_93_; 
v___x_92_ = lean_st_ref_put(v___y_68_, v___x_91_);
v_tag_93_ = 0;
struct lean_results_1 _res = {v_fst_75_, v_tag_93_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg___boxed(lean_object* v_kind_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v_kind_97_, v___y_98_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v___y_98_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0(lean_object* v_kind_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
return l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v_kind_101_, v___y_105_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___boxed(lean_object* v_kind_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0(v_kind_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
return v_res_115_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_117_, 0, v___x_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg(){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___boxed(lean_object* v___dummy_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg();
return v_res_121_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0(void){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg();
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3(lean_object* v_00_u03b2_123_){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(lean_object* v_x_125_, lean_object* v_x_126_, lean_object* v_x_127_, lean_object* v_x_128_){
_start:
{
lean_object* v_ks_129_; lean_object* v_vs_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_154_; 
v_ks_129_ = lean_ctor_get(v_x_125_, 0);
v_vs_130_ = lean_ctor_get(v_x_125_, 1);
v_isSharedCheck_154_ = !lean_is_exclusive(v_x_125_);
if (v_isSharedCheck_154_ == 0)
{
v___x_132_ = v_x_125_;
v_isShared_133_ = v_isSharedCheck_154_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_vs_130_);
lean_inc(v_ks_129_);
lean_dec(v_x_125_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_154_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_134_ = lean_array_get_size(v_ks_129_);
v___x_135_ = lean_nat_dec_lt(v_x_126_, v___x_134_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_139_; 
lean_dec(v_x_126_);
v___x_136_ = lean_array_push(v_ks_129_, v_x_127_);
v___x_137_ = lean_array_push(v_vs_130_, v_x_128_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v___x_137_);
lean_ctor_set(v___x_132_, 0, v___x_136_);
v___x_139_ = v___x_132_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_136_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v___x_137_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
else
{
lean_object* v_k_x27_141_; uint8_t v___x_142_; 
v_k_x27_141_ = lean_array_fget_borrowed(v_ks_129_, v_x_126_);
v___x_142_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_127_, v_k_x27_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_144_; 
if (v_isShared_133_ == 0)
{
v___x_144_ = v___x_132_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v_ks_129_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_vs_130_);
v___x_144_ = v_reuseFailAlloc_148_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_145_ = lean_unsigned_to_nat(1u);
v___x_146_ = lean_nat_add(v_x_126_, v___x_145_);
lean_dec(v_x_126_);
v_x_125_ = v___x_144_;
v_x_126_ = v___x_146_;
goto _start;
}
}
else
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_152_; 
v___x_149_ = lean_array_fset(v_ks_129_, v_x_126_, v_x_127_);
v___x_150_ = lean_array_fset(v_vs_130_, v_x_126_, v_x_128_);
lean_dec(v_x_126_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v___x_150_);
lean_ctor_set(v___x_132_, 0, v___x_149_);
v___x_152_ = v___x_132_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v___x_150_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
return v___x_152_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(lean_object* v_n_155_, lean_object* v_k_156_, lean_object* v_v_157_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = lean_unsigned_to_nat(0u);
v___x_159_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(v_n_155_, v___x_158_, v_k_156_, v_v_157_);
return v___x_159_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(lean_object* v_x_161_, size_t v_x_162_, size_t v_x_163_, lean_object* v_x_164_, lean_object* v_x_165_){
_start:
{
if (lean_ptr_tag(v_x_161_) == 0)
{
lean_object* v_es_166_; size_t v___x_167_; size_t v___x_168_; lean_object* v_j_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v_es_166_ = lean_ctor_get(v_x_161_, 0);
v___x_167_ = ((size_t)31ULL);
v___x_168_ = lean_usize_land(v_x_162_, v___x_167_);
v_j_169_ = lean_usize_to_nat(v___x_168_);
v___x_170_ = lean_array_get_size(v_es_166_);
v___x_171_ = lean_nat_dec_lt(v_j_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_dec(v_j_169_);
lean_dec(v_x_165_);
lean_dec_ref(v_x_164_);
return v_x_161_;
}
else
{
lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_211_; 
lean_inc_ref(v_es_166_);
v_isSharedCheck_211_ = !lean_is_exclusive(v_x_161_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; 
v_unused_212_ = lean_ctor_get(v_x_161_, 0);
lean_dec(v_unused_212_);
v___x_173_ = v_x_161_;
v_isShared_174_ = v_isSharedCheck_211_;
goto v_resetjp_172_;
}
else
{
lean_dec(v_x_161_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_211_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v_xs_175_; lean_object* v_v_176_; lean_object* v___x_177_; lean_object* v_xs_x27_178_; lean_object* v___y_180_; 
v_xs_175_ = lean_ensure_exclusive_array(v_es_166_);
v_v_176_ = lean_array_fget_borrowed(v_xs_175_, v_j_169_);
v___x_177_ = lean_box(0);
v_xs_x27_178_ = lean_array_fset_exclusive_no_dec(v_xs_175_, v_j_169_, v___x_177_);
switch(lean_obj_tag(v_v_176_))
{
case 0:
{
lean_object* v_key_185_; lean_object* v_val_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_196_; 
v_key_185_ = lean_ctor_get(v_v_176_, 0);
v_val_186_ = lean_ctor_get(v_v_176_, 1);
v_isSharedCheck_196_ = !lean_is_exclusive(v_v_176_);
if (v_isSharedCheck_196_ == 0)
{
v___x_188_ = v_v_176_;
v_isShared_189_ = v_isSharedCheck_196_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_val_186_);
lean_inc(v_key_185_);
lean_dec(v_v_176_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_196_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
uint8_t v___x_190_; 
v___x_190_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_164_, v_key_185_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; lean_object* v___x_192_; 
lean_del_object(v___x_188_);
v___x_191_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_185_, v_val_186_, v_x_164_, v_x_165_);
v___x_192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
v___y_180_ = v___x_192_;
goto v___jp_179_;
}
else
{
lean_object* v___x_194_; 
lean_dec(v_val_186_);
lean_dec(v_key_185_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v_x_165_);
lean_ctor_set(v___x_188_, 0, v_x_164_);
v___x_194_ = v___x_188_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_x_164_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_x_165_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
v___y_180_ = v___x_194_;
goto v___jp_179_;
}
}
}
}
case 1:
{
lean_object* v_node_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_209_; 
v_node_197_ = lean_ctor_get(v_v_176_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v_v_176_);
if (v_isSharedCheck_209_ == 0)
{
v___x_199_ = v_v_176_;
v_isShared_200_ = v_isSharedCheck_209_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_node_197_);
lean_dec(v_v_176_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_209_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
size_t v___x_201_; size_t v___x_202_; size_t v___x_203_; size_t v___x_204_; lean_object* v___x_205_; lean_object* v___x_207_; 
v___x_201_ = ((size_t)5ULL);
v___x_202_ = lean_usize_shift_right(v_x_162_, v___x_201_);
v___x_203_ = ((size_t)1ULL);
v___x_204_ = lean_usize_add(v_x_163_, v___x_203_);
v___x_205_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_node_197_, v___x_202_, v___x_204_, v_x_164_, v_x_165_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v___x_205_);
v___x_207_ = v___x_199_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
v___y_180_ = v___x_207_;
goto v___jp_179_;
}
}
}
case 2:
{
lean_object* v___x_210_; 
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v_x_164_);
lean_ctor_set(v___x_210_, 1, v_x_165_);
v___y_180_ = v___x_210_;
goto v___jp_179_;
}
default: LEAN_UNREACHABLE();
}
v___jp_179_:
{
lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_181_ = lean_array_fset(v_xs_x27_178_, v_j_169_, v___y_180_);
lean_dec(v_j_169_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_181_);
v___x_183_ = v___x_173_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_181_);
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
else
{
lean_object* v_ks_213_; lean_object* v_vs_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_232_; 
v_ks_213_ = lean_ctor_get(v_x_161_, 0);
v_vs_214_ = lean_ctor_get(v_x_161_, 1);
v_isSharedCheck_232_ = !lean_is_exclusive(v_x_161_);
if (v_isSharedCheck_232_ == 0)
{
v___x_216_ = v_x_161_;
v_isShared_217_ = v_isSharedCheck_232_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_vs_214_);
lean_inc(v_ks_213_);
lean_dec(v_x_161_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_232_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_219_; 
if (v_isShared_217_ == 0)
{
v___x_219_ = v___x_216_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v_ks_213_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v_vs_214_);
v___x_219_ = v_reuseFailAlloc_231_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v_newNode_220_; size_t v___x_221_; uint8_t v___x_222_; 
v_newNode_220_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(v___x_219_, v_x_164_, v_x_165_);
v___x_221_ = ((size_t)7ULL);
v___x_222_ = lean_usize_dec_le(v___x_221_, v_x_163_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_223_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_220_);
v___x_224_ = lean_unsigned_to_nat(4u);
v___x_225_ = lean_nat_dec_lt(v___x_223_, v___x_224_);
lean_dec(v___x_223_);
if (v___x_225_ == 0)
{
lean_object* v_ks_226_; lean_object* v_vs_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v_ks_226_ = lean_ctor_get(v_newNode_220_, 0);
lean_inc_ref(v_ks_226_);
v_vs_227_ = lean_ctor_get(v_newNode_220_, 1);
lean_inc_ref(v_vs_227_);
lean_dec_ref(v_newNode_220_);
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0);
v___x_230_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_x_163_, v_ks_226_, v_vs_227_, v___x_228_, v___x_229_);
lean_dec_ref(v_vs_227_);
lean_dec_ref(v_ks_226_);
return v___x_230_;
}
else
{
return v_newNode_220_;
}
}
else
{
return v_newNode_220_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(size_t v_depth_233_, lean_object* v_keys_234_, lean_object* v_vals_235_, lean_object* v_i_236_, lean_object* v_entries_237_){
_start:
{
lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_238_ = lean_array_get_size(v_keys_234_);
v___x_239_ = lean_nat_dec_lt(v_i_236_, v___x_238_);
if (v___x_239_ == 0)
{
lean_dec(v_i_236_);
return v_entries_237_;
}
else
{
lean_object* v_k_240_; lean_object* v_v_241_; uint64_t v___x_242_; size_t v_h_243_; size_t v___x_244_; lean_object* v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v___x_248_; size_t v_h_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v_k_240_ = lean_array_fget_borrowed(v_keys_234_, v_i_236_);
v_v_241_ = lean_array_fget_borrowed(v_vals_235_, v_i_236_);
v___x_242_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_k_240_);
v_h_243_ = lean_uint64_to_usize(v___x_242_);
v___x_244_ = ((size_t)5ULL);
v___x_245_ = lean_unsigned_to_nat(1u);
v___x_246_ = ((size_t)1ULL);
v___x_247_ = lean_usize_sub(v_depth_233_, v___x_246_);
v___x_248_ = lean_usize_mul(v___x_244_, v___x_247_);
v_h_249_ = lean_usize_shift_right(v_h_243_, v___x_248_);
v___x_250_ = lean_nat_add(v_i_236_, v___x_245_);
lean_dec(v_i_236_);
lean_inc(v_v_241_);
lean_inc(v_k_240_);
v___x_251_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_entries_237_, v_h_249_, v_depth_233_, v_k_240_, v_v_241_);
v_i_236_ = v___x_250_;
v_entries_237_ = v___x_251_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_depth_253_, lean_object* v_keys_254_, lean_object* v_vals_255_, lean_object* v_i_256_, lean_object* v_entries_257_){
_start:
{
size_t v_depth_boxed_258_; lean_object* v_res_259_; 
v_depth_boxed_258_ = lean_unbox_usize(v_depth_253_);
lean_dec(v_depth_253_);
v_res_259_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_depth_boxed_258_, v_keys_254_, v_vals_255_, v_i_256_, v_entries_257_);
lean_dec_ref(v_vals_255_);
lean_dec_ref(v_keys_254_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___boxed(lean_object* v_x_260_, lean_object* v_x_261_, lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v_x_264_){
_start:
{
size_t v_x_5582__boxed_265_; size_t v_x_5583__boxed_266_; lean_object* v_res_267_; 
v_x_5582__boxed_265_ = lean_unbox_usize(v_x_261_);
lean_dec(v_x_261_);
v_x_5583__boxed_266_ = lean_unbox_usize(v_x_262_);
lean_dec(v_x_262_);
v_res_267_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_260_, v_x_5582__boxed_265_, v_x_5583__boxed_266_, v_x_263_, v_x_264_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(lean_object* v_x_268_, lean_object* v_x_269_, lean_object* v_x_270_){
_start:
{
uint64_t v___x_271_; size_t v___x_272_; size_t v___x_273_; lean_object* v___x_274_; 
v___x_271_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_x_269_);
v___x_272_ = lean_uint64_to_usize(v___x_271_);
v___x_273_ = ((size_t)1ULL);
v___x_274_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_268_, v___x_272_, v___x_273_, v_x_269_, v_x_270_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___lam__0(lean_object* v_a_275_, lean_object* v_levelParams_276_, lean_object* v___x_277_, lean_object* v_x_278_){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v_a_275_);
lean_ctor_set(v___x_279_, 1, v_levelParams_276_);
v___x_280_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(v_x_278_, v___x_277_, v___x_279_);
return v___x_280_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_mkAuxLemma___lam__2(lean_object* v___x_281_, uint8_t v___x_282_, lean_object* v_x_283_){
_start:
{
if (lean_ptr_tag(v_x_283_) == 4)
{
lean_object* v_declName_284_; uint8_t v___x_285_; 
v_declName_284_ = lean_ctor_get(v_x_283_, 0);
v___x_285_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_284_, v___x_281_);
return v___x_285_;
}
else
{
return v___x_282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___lam__2___boxed(lean_object* v___x_286_, lean_object* v___x_287_, lean_object* v_x_288_){
_start:
{
uint8_t v___x_5760__boxed_289_; uint8_t v_res_290_; lean_object* v_r_291_; 
v___x_5760__boxed_289_ = lean_unbox(v___x_287_);
v_res_290_ = l_Lean_Meta_mkAuxLemma___lam__2(v___x_286_, v___x_5760__boxed_289_, v_x_288_);
lean_dec_ref(v_x_288_);
lean_dec(v___x_286_);
v_r_291_ = lean_box(v_res_290_);
return v_r_291_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(lean_object* v_x_292_, lean_object* v_x_293_){
_start:
{
if (!lean_is_scalar(v_x_292_))
{
if (!lean_is_scalar(v_x_293_))
{
lean_object* v_head_297_; lean_object* v_tail_298_; lean_object* v_head_299_; lean_object* v_tail_300_; uint8_t v___x_301_; 
v_head_297_ = lean_ctor_get(v_x_292_, 0);
v_tail_298_ = lean_ctor_get(v_x_292_, 1);
v_head_299_ = lean_ctor_get(v_x_293_, 0);
v_tail_300_ = lean_ctor_get(v_x_293_, 1);
v___x_301_ = lean_name_eq(v_head_297_, v_head_299_);
if (v___x_301_ == 0)
{
return v___x_301_;
}
else
{
v_x_292_ = v_tail_298_;
v_x_293_ = v_tail_300_;
goto _start;
}
}
else
{
uint8_t v___x_296_; 
v___x_296_ = 0;
return v___x_296_;
}
}
else
{
if (!lean_is_scalar(v_x_293_))
{
uint8_t v___x_295_; 
v___x_295_ = 0;
return v___x_295_;
}
else
{
uint8_t v___x_294_; 
v___x_294_ = 1;
return v___x_294_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6___boxed(lean_object* v_x_303_, lean_object* v_x_304_){
_start:
{
uint8_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_x_303_, v_x_304_);
lean_dec(v_x_304_);
lean_dec(v_x_303_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(lean_object* v_keys_307_, lean_object* v_vals_308_, lean_object* v_k_309_, lean_object* v_miss_310_, size_t v_i_311_){
_start:
{
size_t v___x_312_; uint8_t v___x_313_; 
v___x_312_ = lean_array_size(v_keys_307_);
v___x_313_ = lean_usize_dec_lt(v_i_311_, v___x_312_);
if (v___x_313_ == 0)
{
lean_inc(v_miss_310_);
return v_miss_310_;
}
else
{
lean_object* v_key_314_; uint8_t v___x_315_; 
v_key_314_ = lean_array_uget_borrowed(v_keys_307_, v_i_311_);
v___x_315_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_k_309_, v_key_314_);
if (v___x_315_ == 0)
{
size_t v___x_316_; size_t v___x_317_; 
v___x_316_ = ((size_t)1ULL);
v___x_317_ = lean_usize_add(v_i_311_, v___x_316_);
v_i_311_ = v___x_317_;
goto _start;
}
else
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = lean_array_uget_borrowed(v_vals_308_, v_i_311_);
lean_inc(v___x_319_);
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
return v___x_320_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg___boxed(lean_object* v_keys_321_, lean_object* v_vals_322_, lean_object* v_k_323_, lean_object* v_miss_324_, lean_object* v_i_325_){
_start:
{
size_t v_i_boxed_326_; lean_object* v_res_327_; 
v_i_boxed_326_ = lean_unbox_usize(v_i_325_);
lean_dec(v_i_325_);
v_res_327_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_keys_321_, v_vals_322_, v_k_323_, v_miss_324_, v_i_boxed_326_);
lean_dec(v_miss_324_);
lean_dec_ref(v_k_323_);
lean_dec_ref(v_vals_322_);
lean_dec_ref(v_keys_321_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(lean_object* v_x_328_, size_t v_x_329_, lean_object* v_x_330_){
_start:
{
if (lean_ptr_tag(v_x_328_) == 0)
{
lean_object* v_es_331_; lean_object* v___x_332_; size_t v___x_333_; size_t v___x_334_; lean_object* v_j_335_; lean_object* v___x_336_; 
v_es_331_ = lean_ctor_get(v_x_328_, 0);
v___x_332_ = lean_box(2);
v___x_333_ = ((size_t)31ULL);
v___x_334_ = lean_usize_land(v_x_329_, v___x_333_);
v_j_335_ = lean_usize_to_nat(v___x_334_);
v___x_336_ = lean_array_get_borrowed(v___x_332_, v_es_331_, v_j_335_);
lean_dec(v_j_335_);
switch(lean_obj_tag(v___x_336_))
{
case 0:
{
lean_object* v_key_337_; lean_object* v_val_338_; uint8_t v___x_339_; 
v_key_337_ = lean_ctor_get(v___x_336_, 0);
v_val_338_ = lean_ctor_get(v___x_336_, 1);
v___x_339_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_330_, v_key_337_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; 
v___x_340_ = lean_box(0);
return v___x_340_;
}
else
{
lean_object* v___x_341_; 
lean_inc(v_val_338_);
v___x_341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_341_, 0, v_val_338_);
return v___x_341_;
}
}
case 1:
{
lean_object* v_node_342_; size_t v___x_343_; size_t v___x_344_; 
v_node_342_ = lean_ctor_get(v___x_336_, 0);
v___x_343_ = ((size_t)5ULL);
v___x_344_ = lean_usize_shift_right(v_x_329_, v___x_343_);
v_x_328_ = v_node_342_;
v_x_329_ = v___x_344_;
goto _start;
}
case 2:
{
lean_object* v___x_346_; 
v___x_346_ = lean_box(0);
return v___x_346_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_347_; lean_object* v_vs_348_; lean_object* v___x_349_; size_t v_i_350_; lean_object* v___x_351_; 
v_ks_347_ = lean_ctor_get(v_x_328_, 0);
v_vs_348_ = lean_ctor_get(v_x_328_, 1);
v___x_349_ = lean_box(0);
v_i_350_ = ((size_t)0ULL);
v___x_351_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_ks_347_, v_vs_348_, v_x_330_, v___x_349_, v_i_350_);
return v___x_351_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg___boxed(lean_object* v_x_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
size_t v_x_5816__boxed_355_; lean_object* v_res_356_; 
v_x_5816__boxed_355_ = lean_unbox_usize(v_x_353_);
lean_dec(v_x_353_);
v_res_356_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_352_, v_x_5816__boxed_355_, v_x_354_);
lean_dec_ref(v_x_354_);
lean_dec_ref(v_x_352_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(lean_object* v_x_357_, lean_object* v_x_358_){
_start:
{
uint64_t v___x_359_; size_t v___x_360_; lean_object* v___x_361_; 
v___x_359_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_x_358_);
v___x_360_ = lean_uint64_to_usize(v___x_359_);
v___x_361_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_357_, v___x_360_, v_x_358_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg___boxed(lean_object* v_x_362_, lean_object* v_x_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v_x_362_, v_x_363_);
lean_dec_ref(v_x_363_);
lean_dec_ref(v_x_362_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(lean_object* v_msgData_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v___x_371_; lean_object* v_env_372_; uint8_t v___x_373_; lean_object* v_env_374_; lean_object* v___x_375_; lean_object* v_toCold_376_; lean_object* v_mctx_377_; lean_object* v_lctx_378_; lean_object* v_options_379_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v_tag_382_; 
v___x_371_ = lean_st_ref_get(v___y_369_);
v_env_372_ = lean_ctor_get(v___x_371_, 0);
lean_inc_ref(v_env_372_);
lean_dec(v___x_371_);
v___x_373_ = 0;
v_env_374_ = l_Lean_Environment_setRecordingDeps(v_env_372_, v___x_373_);
v___x_375_ = lean_st_ref_get(v___y_367_);
v_toCold_376_ = lean_ctor_get(v___y_368_, 0);
v_mctx_377_ = lean_ctor_get(v___x_375_, 0);
lean_inc_ref(v_mctx_377_);
lean_dec(v___x_375_);
v_lctx_378_ = lean_ctor_get(v___y_366_, 2);
v_options_379_ = lean_ctor_get(v_toCold_376_, 2);
lean_inc_ref(v_options_379_);
lean_inc_ref(v_lctx_378_);
v___x_380_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_380_, 0, v_env_374_);
lean_ctor_set(v___x_380_, 1, v_mctx_377_);
lean_ctor_set(v___x_380_, 2, v_lctx_378_);
lean_ctor_set(v___x_380_, 3, v_options_379_);
v___x_381_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v_msgData_365_);
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13___boxed(lean_object* v_msgData_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(v_msgData_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
return v_res_389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(lean_object* v_msg_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v_ref_396_; lean_object* v___y_397_; uint8_t v___y_398_; lean_object* v___x_399_; uint8_t v_tag_400_; 
v_ref_396_ = lean_ctor_get(v___y_393_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(v_msg_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
lean_inc(v_ref_396_);
v___x_399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_399_, 0, v_ref_396_);
lean_ctor_set(v___x_399_, 1, v___y_397_);
v_tag_400_ = 1;
struct lean_results_1 _res = {v___x_399_, v_tag_400_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg___boxed(lean_object* v_msg_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v_msg_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
return v_res_407_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__0));
v___x_410_ = l_Lean_stringToMessageData(v___x_409_);
return v___x_410_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__2));
v___x_413_ = l_Lean_stringToMessageData(v___x_412_);
return v___x_413_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__4));
v___x_416_ = l_Lean_stringToMessageData(v___x_415_);
return v___x_416_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__6));
v___x_419_ = l_Lean_stringToMessageData(v___x_418_);
return v___x_419_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__8));
v___x_422_ = l_Lean_stringToMessageData(v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(lean_object* v_attrName_423_, lean_object* v_declName_424_, lean_object* v_asyncPrefix_x3f_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_){
_start:
{
lean_object* v___y_432_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_425_))
{
lean_object* v_val_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v_val_447_ = lean_ctor_get(v_asyncPrefix_x3f_425_, 0);
lean_inc(v_val_447_);
lean_dec_ref_known(v_asyncPrefix_x3f_425_, 1);
v___x_448_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7);
v___x_449_ = l_Lean_MessageData_ofName(v_val_447_);
v___x_450_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_448_);
lean_ctor_set(v___x_450_, 1, v___x_449_);
v___x_451_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9);
v___x_452_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_452_, 0, v___x_450_);
lean_ctor_set(v___x_452_, 1, v___x_451_);
v___y_432_ = v___x_452_;
goto v___jp_431_;
}
else
{
lean_object* v___x_446_; 
v___x_446_ = l_Lean_MessageData_nil;
v___y_432_ = v___x_446_;
goto v___jp_431_;
}
v___jp_431_:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_433_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1);
v___x_434_ = l_Lean_MessageData_ofName(v_attrName_423_);
v___x_435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_435_, 0, v___x_433_);
lean_ctor_set(v___x_435_, 1, v___x_434_);
v___x_436_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3);
v___x_437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_435_);
lean_ctor_set(v___x_437_, 1, v___x_436_);
v___x_438_ = 0;
v___x_439_ = l_Lean_MessageData_ofConstName(v_declName_424_, v___x_438_);
v___x_440_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_437_);
lean_ctor_set(v___x_440_, 1, v___x_439_);
v___x_441_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5);
v___x_442_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_440_);
lean_ctor_set(v___x_442_, 1, v___x_441_);
v___x_443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_442_);
lean_ctor_set(v___x_443_, 1, v___y_432_);
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v___x_443_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___boxed(lean_object* v_attrName_453_, lean_object* v_declName_454_, lean_object* v_asyncPrefix_x3f_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_attrName_453_, v_declName_454_, v_asyncPrefix_x3f_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
return v_res_461_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_463_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0));
v___x_464_ = l_Lean_stringToMessageData(v___x_463_);
return v___x_464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(lean_object* v_attrName_465_, lean_object* v_declName_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_472_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1);
v___x_473_ = l_Lean_MessageData_ofName(v_attrName_465_);
v___x_474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_472_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
v___x_475_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3);
v___x_476_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_474_);
lean_ctor_set(v___x_476_, 1, v___x_475_);
v___x_477_ = 0;
v___x_478_ = l_Lean_MessageData_ofConstName(v_declName_466_, v___x_477_);
v___x_479_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_476_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
v___x_480_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1);
v___x_481_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_481_, 0, v___x_479_);
lean_ctor_set(v___x_481_, 1, v___x_480_);
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v___x_481_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___boxed(lean_object* v_attrName_484_, lean_object* v_declName_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
lean_object* v_res_491_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_attrName_484_, v_declName_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_);
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0(lean_object* v_addEntryFn_492_, lean_object* v_decl_493_, lean_object* v_s_494_){
_start:
{
lean_object* v_importedEntries_495_; lean_object* v_state_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_504_; 
v_importedEntries_495_ = lean_ctor_get(v_s_494_, 0);
v_state_496_ = lean_ctor_get(v_s_494_, 1);
v_isSharedCheck_504_ = !lean_is_exclusive(v_s_494_);
if (v_isSharedCheck_504_ == 0)
{
v___x_498_ = v_s_494_;
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_state_496_);
lean_inc(v_importedEntries_495_);
lean_dec(v_s_494_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v_state_500_; lean_object* v___x_502_; 
v_state_500_ = lean_apply_2(v_addEntryFn_492_, v_state_496_, v_decl_493_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 1, v_state_500_);
v___x_502_ = v___x_498_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_importedEntries_495_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_state_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg(){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___boxed(lean_object* v___dummy_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
return v_res_510_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0(void){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_511_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
return v___x_512_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1(void){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
return v___x_514_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2(void){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
return v___x_515_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3(void){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
lean_ctor_set(v___x_517_, 1, v___x_516_);
return v___x_517_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4(void){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_518_ = lean_unsigned_to_nat(0u);
v___x_519_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_520_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
lean_ctor_set(v___x_520_, 2, v___x_518_);
return v___x_520_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5(void){
_start:
{
lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_521_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
return v___x_522_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_523_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
v___x_524_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5);
v___x_525_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4);
v___x_526_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3);
v___x_527_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_528_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
v___x_529_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_529_, 0, v___x_528_);
lean_ctor_set(v___x_529_, 1, v___x_527_);
lean_ctor_set(v___x_529_, 2, v___x_526_);
lean_ctor_set(v___x_529_, 3, v___x_527_);
lean_ctor_set(v___x_529_, 4, v___x_527_);
lean_ctor_set(v___x_529_, 5, v___x_527_);
lean_ctor_set(v___x_529_, 6, v___x_525_);
lean_ctor_set(v___x_529_, 7, v___x_524_);
lean_ctor_set(v___x_529_, 8, v___x_523_);
return v___x_529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(lean_object* v_attr_530_, lean_object* v_decl_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___x_592_; lean_object* v_env_593_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___x_609_; 
v___x_592_ = lean_st_ref_get(v___y_535_);
v_env_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc_ref(v_env_593_);
lean_dec(v___x_592_);
v___x_609_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_593_, v_decl_531_);
if (!lean_is_scalar(v___x_609_))
{
lean_object* v_attr_610_; lean_object* v_toAttributeImplCore_611_; lean_object* v_name_612_; 
lean_dec_ref_known(v___x_609_, 1);
lean_dec_ref(v_env_593_);
v_attr_610_ = lean_ctor_get(v_attr_530_, 0);
lean_inc_ref(v_attr_610_);
lean_dec_ref(v_attr_530_);
v_toAttributeImplCore_611_ = lean_ctor_get(v_attr_610_, 0);
lean_inc_ref(v_toAttributeImplCore_611_);
lean_dec_ref(v_attr_610_);
v_name_612_ = lean_ctor_get(v_toAttributeImplCore_611_, 1);
lean_inc(v_name_612_);
lean_dec_ref(v_toAttributeImplCore_611_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_name_612_, v_decl_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
}
else
{
v___y_595_ = v___y_532_;
v___y_596_ = v___y_533_;
v___y_597_ = v___y_534_;
v___y_598_ = v___y_535_;
goto v___jp_594_;
}
v___jp_537_:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v_mctx_553_; lean_object* v_zetaDeltaFVarIds_554_; lean_object* v_postponed_555_; lean_object* v_diag_556_; lean_object* v___x_558_; uint8_t v_isShared_559_; uint8_t v_isSharedCheck_567_; 
v___x_549_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_550_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_550_, 0, v___y_548_);
lean_ctor_set(v___x_550_, 1, v___y_547_);
lean_ctor_set(v___x_550_, 2, v___y_540_);
lean_ctor_set(v___x_550_, 3, v___y_546_);
lean_ctor_set(v___x_550_, 4, v___y_541_);
lean_ctor_set(v___x_550_, 5, v___x_549_);
lean_ctor_set(v___x_550_, 6, v___y_543_);
lean_ctor_set(v___x_550_, 7, v___y_539_);
lean_ctor_set(v___x_550_, 8, v___y_545_);
lean_ctor_set(v___x_550_, 9, v___y_542_);
v___x_551_ = lean_st_ref_put(v___y_544_, v___x_550_);
v___x_552_ = lean_st_ref_take(v___y_538_);
v_mctx_553_ = lean_ctor_get(v___x_552_, 0);
v_zetaDeltaFVarIds_554_ = lean_ctor_get(v___x_552_, 2);
v_postponed_555_ = lean_ctor_get(v___x_552_, 3);
v_diag_556_ = lean_ctor_get(v___x_552_, 4);
v_isSharedCheck_567_ = !lean_is_exclusive(v___x_552_);
if (v_isSharedCheck_567_ == 0)
{
lean_object* v_unused_568_; 
v_unused_568_ = lean_ctor_get(v___x_552_, 1);
lean_dec(v_unused_568_);
v___x_558_ = v___x_552_;
v_isShared_559_ = v_isSharedCheck_567_;
goto v_resetjp_557_;
}
else
{
lean_inc(v_diag_556_);
lean_inc(v_postponed_555_);
lean_inc(v_zetaDeltaFVarIds_554_);
lean_inc(v_mctx_553_);
lean_dec(v___x_552_);
v___x_558_ = lean_box(0);
v_isShared_559_ = v_isSharedCheck_567_;
goto v_resetjp_557_;
}
v_resetjp_557_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_560_ = lean_box(0);
v___x_561_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_559_ == 0)
{
lean_ctor_set(v___x_558_, 1, v___x_561_);
v___x_563_ = v___x_558_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v_mctx_553_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_566_, 2, v_zetaDeltaFVarIds_554_);
lean_ctor_set(v_reuseFailAlloc_566_, 3, v_postponed_555_);
lean_ctor_set(v_reuseFailAlloc_566_, 4, v_diag_556_);
v___x_563_ = v_reuseFailAlloc_566_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_object* v___x_564_; uint8_t v_tag_565_; 
v___x_564_ = lean_st_ref_put(v___y_538_, v___x_563_);
v_tag_565_ = 0;
struct lean_results_1 _res = {v___x_560_, v_tag_565_};
return _res;
}
}
}
v___jp_569_:
{
lean_object* v___x_572_; lean_object* v_ext_573_; lean_object* v_toEnvExtension_574_; lean_object* v_env_575_; lean_object* v_nextMacroScope_576_; lean_object* v_ngen_577_; lean_object* v_auxDeclNGen_578_; lean_object* v_traceState_579_; lean_object* v_recordedDeps_580_; lean_object* v_messages_581_; lean_object* v_infoState_582_; lean_object* v_snapshotTasks_583_; lean_object* v_addEntryFn_584_; lean_object* v_asyncMode_585_; uint8_t v_logWrites_586_; lean_object* v___f_587_; uint8_t v___x_588_; 
v___x_572_ = lean_st_ref_take(v___y_571_);
v_ext_573_ = lean_ctor_get(v_attr_530_, 1);
lean_inc_ref(v_ext_573_);
lean_dec_ref(v_attr_530_);
v_toEnvExtension_574_ = lean_ctor_get(v_ext_573_, 0);
lean_inc_ref(v_toEnvExtension_574_);
v_env_575_ = lean_ctor_get(v___x_572_, 0);
lean_inc_ref(v_env_575_);
v_nextMacroScope_576_ = lean_ctor_get(v___x_572_, 1);
lean_inc(v_nextMacroScope_576_);
v_ngen_577_ = lean_ctor_get(v___x_572_, 2);
lean_inc_ref(v_ngen_577_);
v_auxDeclNGen_578_ = lean_ctor_get(v___x_572_, 3);
lean_inc_ref(v_auxDeclNGen_578_);
v_traceState_579_ = lean_ctor_get(v___x_572_, 4);
lean_inc_ref(v_traceState_579_);
v_recordedDeps_580_ = lean_ctor_get(v___x_572_, 6);
lean_inc_ref(v_recordedDeps_580_);
v_messages_581_ = lean_ctor_get(v___x_572_, 7);
lean_inc_ref(v_messages_581_);
v_infoState_582_ = lean_ctor_get(v___x_572_, 8);
lean_inc_ref(v_infoState_582_);
v_snapshotTasks_583_ = lean_ctor_get(v___x_572_, 9);
lean_inc_ref(v_snapshotTasks_583_);
lean_dec(v___x_572_);
v_addEntryFn_584_ = lean_ctor_get(v_ext_573_, 3);
lean_inc(v_addEntryFn_584_);
lean_dec_ref(v_ext_573_);
v_asyncMode_585_ = lean_ctor_get(v_toEnvExtension_574_, 2);
lean_inc(v_asyncMode_585_);
v_logWrites_586_ = lean_ctor_get_uint8(v_toEnvExtension_574_, sizeof(void*)*6);
lean_inc(v_decl_531_);
v___f_587_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_587_, 0, v_addEntryFn_584_);
lean_closure_set(v___f_587_, 1, v_decl_531_);
v___x_588_ = 1;
if (v_logWrites_586_ == 0)
{
lean_object* v___x_589_; 
v___x_589_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_574_, v_env_575_, v___f_587_, v_asyncMode_585_, v_decl_531_, v___x_588_);
lean_dec(v_asyncMode_585_);
v___y_538_ = v___y_570_;
v___y_539_ = v_messages_581_;
v___y_540_ = v_ngen_577_;
v___y_541_ = v_traceState_579_;
v___y_542_ = v_snapshotTasks_583_;
v___y_543_ = v_recordedDeps_580_;
v___y_544_ = v___y_571_;
v___y_545_ = v_infoState_582_;
v___y_546_ = v_auxDeclNGen_578_;
v___y_547_ = v_nextMacroScope_576_;
v___y_548_ = v___x_589_;
goto v___jp_537_;
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; 
lean_inc_ref(v_toEnvExtension_574_);
v___x_590_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_574_, v_env_575_);
lean_dec_ref(v_env_575_);
v___x_591_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_574_, v___x_590_, v___f_587_, v_asyncMode_585_, v_decl_531_, v___x_588_);
lean_dec(v_asyncMode_585_);
v___y_538_ = v___y_570_;
v___y_539_ = v_messages_581_;
v___y_540_ = v_ngen_577_;
v___y_541_ = v_traceState_579_;
v___y_542_ = v_snapshotTasks_583_;
v___y_543_ = v_recordedDeps_580_;
v___y_544_ = v___y_571_;
v___y_545_ = v_infoState_582_;
v___y_546_ = v_auxDeclNGen_578_;
v___y_547_ = v_nextMacroScope_576_;
v___y_548_ = v___x_591_;
goto v___jp_537_;
}
}
v___jp_594_:
{
lean_object* v_ext_599_; lean_object* v_toEnvExtension_600_; lean_object* v_attr_601_; lean_object* v_asyncMode_602_; uint8_t v___x_603_; 
v_ext_599_ = lean_ctor_get(v_attr_530_, 1);
v_toEnvExtension_600_ = lean_ctor_get(v_ext_599_, 0);
v_attr_601_ = lean_ctor_get(v_attr_530_, 0);
v_asyncMode_602_ = lean_ctor_get(v_toEnvExtension_600_, 2);
lean_inc(v_decl_531_);
lean_inc_ref(v_env_593_);
v___x_603_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_593_, v_decl_531_, v_asyncMode_602_);
if (v___x_603_ == 0)
{
lean_object* v_toAttributeImplCore_604_; lean_object* v_name_605_; lean_object* v___x_606_; 
lean_inc_ref(v_attr_601_);
lean_dec_ref(v_attr_530_);
v_toAttributeImplCore_604_ = lean_ctor_get(v_attr_601_, 0);
lean_inc_ref(v_toAttributeImplCore_604_);
lean_dec_ref(v_attr_601_);
v_name_605_ = lean_ctor_get(v_toAttributeImplCore_604_, 1);
lean_inc(v_name_605_);
lean_dec_ref(v_toAttributeImplCore_604_);
v___x_606_ = l_Lean_Environment_asyncPrefix_x3f(v_env_593_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_name_605_, v_decl_531_, v___x_606_, v___y_595_, v___y_596_, v___y_597_, v___y_598_);
}
else
{
lean_dec_ref(v_env_593_);
v___y_570_ = v___y_596_;
v___y_571_ = v___y_598_;
goto v___jp_569_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___boxed(lean_object* v_attr_615_, lean_object* v_decl_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v_res_622_; 
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v_attr_615_, v_decl_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v_res_622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_622_, 0, _res.v0);
}
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
return v_res_622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxLemma(lean_object* v_levelParams_626_, lean_object* v_type_627_, lean_object* v_value_628_, lean_object* v_kind_x3f_629_, uint8_t v_cache_630_, uint8_t v_inferRfl_631_, uint8_t v_forceExpose_632_, uint8_t v_defeq_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_nextMacroScope_640_; lean_object* v_ngen_641_; lean_object* v_auxDeclNGen_642_; lean_object* v_traceState_643_; lean_object* v_recordedDeps_644_; lean_object* v_messages_645_; lean_object* v_infoState_646_; lean_object* v_snapshotTasks_647_; lean_object* v___y_648_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v_nextMacroScope_672_; lean_object* v_ngen_673_; lean_object* v_auxDeclNGen_674_; lean_object* v_traceState_675_; lean_object* v_recordedDeps_676_; lean_object* v_messages_677_; lean_object* v_infoState_678_; lean_object* v_snapshotTasks_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v_env_706_; lean_object* v___x_707_; lean_object* v_asyncMode_708_; uint8_t v_logWrites_709_; uint8_t v_isExporting_710_; lean_object* v___x_711_; uint8_t v___y_713_; uint8_t v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; uint8_t v___y_743_; uint8_t v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; uint8_t v___y_755_; uint8_t v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; uint8_t v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_780_; uint8_t v___y_781_; lean_object* v___y_782_; uint8_t v___y_795_; uint8_t v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; uint8_t v___y_825_; uint8_t v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_837_; lean_object* v___y_838_; uint8_t v___y_839_; uint8_t v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_854_; lean_object* v___y_855_; uint8_t v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_870_; uint8_t v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; uint8_t v___x_888_; lean_object* v___x_889_; lean_object* v___y_891_; uint8_t v___y_892_; lean_object* v___y_893_; uint8_t v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_907_; uint8_t v___y_908_; uint8_t v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; uint8_t v___y_919_; lean_object* v___y_920_; uint8_t v___y_921_; uint8_t v___y_925_; 
v___x_703_ = l_Lean_Meta_instInhabitedAuxLemmas_default;
v___x_704_ = lean_box(1);
v___x_705_ = lean_st_ref_get(v_a_637_);
v_env_706_ = lean_ctor_get(v___x_705_, 0);
lean_inc_ref(v_env_706_);
lean_dec(v___x_705_);
v___x_707_ = l_Lean_Meta_auxLemmasExt;
v_asyncMode_708_ = lean_ctor_get(v___x_707_, 2);
v_logWrites_709_ = lean_ctor_get_uint8(v___x_707_, sizeof(void*)*6);
v_isExporting_710_ = lean_ctor_get_uint8(v_env_706_, sizeof(void*)*13);
v___x_711_ = lean_box(0);
v___x_888_ = 0;
v___x_889_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_703_, v___x_707_, v_env_706_, v_asyncMode_708_, v___x_711_, v___x_888_);
if (v_isExporting_710_ == 0)
{
uint8_t v___x_934_; 
v___x_934_ = 1;
v___y_925_ = v___x_934_;
goto v___jp_924_;
}
else
{
v___y_925_ = v___x_888_;
goto v___jp_924_;
}
v___jp_639_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v_mctx_656_; lean_object* v_zetaDeltaFVarIds_657_; lean_object* v_postponed_658_; lean_object* v_diag_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_669_; 
v___x_652_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_653_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_653_, 0, v___y_651_);
lean_ctor_set(v___x_653_, 1, v_nextMacroScope_640_);
lean_ctor_set(v___x_653_, 2, v_ngen_641_);
lean_ctor_set(v___x_653_, 3, v_auxDeclNGen_642_);
lean_ctor_set(v___x_653_, 4, v_traceState_643_);
lean_ctor_set(v___x_653_, 5, v___x_652_);
lean_ctor_set(v___x_653_, 6, v_recordedDeps_644_);
lean_ctor_set(v___x_653_, 7, v_messages_645_);
lean_ctor_set(v___x_653_, 8, v_infoState_646_);
lean_ctor_set(v___x_653_, 9, v_snapshotTasks_647_);
v___x_654_ = lean_st_ref_put(v___y_649_, v___x_653_);
v___x_655_ = lean_st_ref_take(v___y_648_);
v_mctx_656_ = lean_ctor_get(v___x_655_, 0);
v_zetaDeltaFVarIds_657_ = lean_ctor_get(v___x_655_, 2);
v_postponed_658_ = lean_ctor_get(v___x_655_, 3);
v_diag_659_ = lean_ctor_get(v___x_655_, 4);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_655_);
if (v_isSharedCheck_669_ == 0)
{
lean_object* v_unused_670_; 
v_unused_670_ = lean_ctor_get(v___x_655_, 1);
lean_dec(v_unused_670_);
v___x_661_ = v___x_655_;
v_isShared_662_ = v_isSharedCheck_669_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_diag_659_);
lean_inc(v_postponed_658_);
lean_inc(v_zetaDeltaFVarIds_657_);
lean_inc(v_mctx_656_);
lean_dec(v___x_655_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_669_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_663_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v___x_663_);
v___x_665_ = v___x_661_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_mctx_656_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_zetaDeltaFVarIds_657_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_postponed_658_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v_diag_659_);
v___x_665_ = v_reuseFailAlloc_668_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
lean_object* v___x_666_; uint8_t v_tag_667_; 
v___x_666_ = lean_st_ref_put(v___y_648_, v___x_665_);
v_tag_667_ = 0;
struct lean_results_1 _res = {v___y_650_, v_tag_667_};
return _res;
}
}
}
v___jp_671_:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v_mctx_688_; lean_object* v_zetaDeltaFVarIds_689_; lean_object* v_postponed_690_; lean_object* v_diag_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_701_; 
v___x_684_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_685_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_685_, 0, v___y_683_);
lean_ctor_set(v___x_685_, 1, v_nextMacroScope_672_);
lean_ctor_set(v___x_685_, 2, v_ngen_673_);
lean_ctor_set(v___x_685_, 3, v_auxDeclNGen_674_);
lean_ctor_set(v___x_685_, 4, v_traceState_675_);
lean_ctor_set(v___x_685_, 5, v___x_684_);
lean_ctor_set(v___x_685_, 6, v_recordedDeps_676_);
lean_ctor_set(v___x_685_, 7, v_messages_677_);
lean_ctor_set(v___x_685_, 8, v_infoState_678_);
lean_ctor_set(v___x_685_, 9, v_snapshotTasks_679_);
v___x_686_ = lean_st_ref_put(v___y_682_, v___x_685_);
v___x_687_ = lean_st_ref_take(v___y_681_);
v_mctx_688_ = lean_ctor_get(v___x_687_, 0);
v_zetaDeltaFVarIds_689_ = lean_ctor_get(v___x_687_, 2);
v_postponed_690_ = lean_ctor_get(v___x_687_, 3);
v_diag_691_ = lean_ctor_get(v___x_687_, 4);
v_isSharedCheck_701_ = !lean_is_exclusive(v___x_687_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; 
v_unused_702_ = lean_ctor_get(v___x_687_, 1);
lean_dec(v_unused_702_);
v___x_693_ = v___x_687_;
v_isShared_694_ = v_isSharedCheck_701_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_diag_691_);
lean_inc(v_postponed_690_);
lean_inc(v_zetaDeltaFVarIds_689_);
lean_inc(v_mctx_688_);
lean_dec(v___x_687_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_701_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
v___x_695_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 1, v___x_695_);
v___x_697_ = v___x_693_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v_mctx_688_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_700_, 2, v_zetaDeltaFVarIds_689_);
lean_ctor_set(v_reuseFailAlloc_700_, 3, v_postponed_690_);
lean_ctor_set(v_reuseFailAlloc_700_, 4, v_diag_691_);
v___x_697_ = v_reuseFailAlloc_700_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; uint8_t v_tag_699_; 
v___x_698_ = lean_st_ref_put(v___y_681_, v___x_697_);
v_tag_699_ = 0;
struct lean_results_1 _res = {v___y_680_, v_tag_699_};
return _res;
}
}
}
v___jp_712_:
{
if (v___y_714_ == 0)
{
lean_object* v___x_719_; 
v___x_719_ = lean_st_ref_take(v___y_718_);
if (v_logWrites_709_ == 0)
{
lean_object* v_env_720_; lean_object* v_nextMacroScope_721_; lean_object* v_ngen_722_; lean_object* v_auxDeclNGen_723_; lean_object* v_traceState_724_; lean_object* v_recordedDeps_725_; lean_object* v_messages_726_; lean_object* v_infoState_727_; lean_object* v_snapshotTasks_728_; lean_object* v___x_729_; 
v_env_720_ = lean_ctor_get(v___x_719_, 0);
lean_inc_ref(v_env_720_);
v_nextMacroScope_721_ = lean_ctor_get(v___x_719_, 1);
lean_inc(v_nextMacroScope_721_);
v_ngen_722_ = lean_ctor_get(v___x_719_, 2);
lean_inc_ref(v_ngen_722_);
v_auxDeclNGen_723_ = lean_ctor_get(v___x_719_, 3);
lean_inc_ref(v_auxDeclNGen_723_);
v_traceState_724_ = lean_ctor_get(v___x_719_, 4);
lean_inc_ref(v_traceState_724_);
v_recordedDeps_725_ = lean_ctor_get(v___x_719_, 6);
lean_inc_ref(v_recordedDeps_725_);
v_messages_726_ = lean_ctor_get(v___x_719_, 7);
lean_inc_ref(v_messages_726_);
v_infoState_727_ = lean_ctor_get(v___x_719_, 8);
lean_inc_ref(v_infoState_727_);
v_snapshotTasks_728_ = lean_ctor_get(v___x_719_, 9);
lean_inc_ref(v_snapshotTasks_728_);
lean_dec(v___x_719_);
v___x_729_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_707_, v_env_720_, v___y_715_, v_asyncMode_708_, v___x_711_, v___y_713_);
v_nextMacroScope_640_ = v_nextMacroScope_721_;
v_ngen_641_ = v_ngen_722_;
v_auxDeclNGen_642_ = v_auxDeclNGen_723_;
v_traceState_643_ = v_traceState_724_;
v_recordedDeps_644_ = v_recordedDeps_725_;
v_messages_645_ = v_messages_726_;
v_infoState_646_ = v_infoState_727_;
v_snapshotTasks_647_ = v_snapshotTasks_728_;
v___y_648_ = v___y_717_;
v___y_649_ = v___y_718_;
v___y_650_ = v___y_716_;
v___y_651_ = v___x_729_;
goto v___jp_639_;
}
else
{
lean_object* v_env_730_; lean_object* v_nextMacroScope_731_; lean_object* v_ngen_732_; lean_object* v_auxDeclNGen_733_; lean_object* v_traceState_734_; lean_object* v_recordedDeps_735_; lean_object* v_messages_736_; lean_object* v_infoState_737_; lean_object* v_snapshotTasks_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v_env_730_ = lean_ctor_get(v___x_719_, 0);
lean_inc_ref(v_env_730_);
v_nextMacroScope_731_ = lean_ctor_get(v___x_719_, 1);
lean_inc(v_nextMacroScope_731_);
v_ngen_732_ = lean_ctor_get(v___x_719_, 2);
lean_inc_ref(v_ngen_732_);
v_auxDeclNGen_733_ = lean_ctor_get(v___x_719_, 3);
lean_inc_ref(v_auxDeclNGen_733_);
v_traceState_734_ = lean_ctor_get(v___x_719_, 4);
lean_inc_ref(v_traceState_734_);
v_recordedDeps_735_ = lean_ctor_get(v___x_719_, 6);
lean_inc_ref(v_recordedDeps_735_);
v_messages_736_ = lean_ctor_get(v___x_719_, 7);
lean_inc_ref(v_messages_736_);
v_infoState_737_ = lean_ctor_get(v___x_719_, 8);
lean_inc_ref(v_infoState_737_);
v_snapshotTasks_738_ = lean_ctor_get(v___x_719_, 9);
lean_inc_ref(v_snapshotTasks_738_);
lean_dec(v___x_719_);
v___x_739_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_707_, v_env_730_);
lean_dec_ref(v_env_730_);
v___x_740_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_707_, v___x_739_, v___y_715_, v_asyncMode_708_, v___x_711_, v___y_713_);
v_nextMacroScope_640_ = v_nextMacroScope_731_;
v_ngen_641_ = v_ngen_732_;
v_auxDeclNGen_642_ = v_auxDeclNGen_733_;
v_traceState_643_ = v_traceState_734_;
v_recordedDeps_644_ = v_recordedDeps_735_;
v_messages_645_ = v_messages_736_;
v_infoState_646_ = v_infoState_737_;
v_snapshotTasks_647_ = v_snapshotTasks_738_;
v___y_648_ = v___y_717_;
v___y_649_ = v___y_718_;
v___y_650_ = v___y_716_;
v___y_651_ = v___x_740_;
goto v___jp_639_;
}
}
else
{
uint8_t v_tag_741_; 
lean_dec_ref(v___y_715_);
v_tag_741_ = 0;
struct lean_results_1 _res = {v___y_716_, v_tag_741_};
return _res;
}
}
v___jp_742_:
{
if (v_inferRfl_631_ == 0)
{
v___y_713_ = v___y_743_;
v___y_714_ = v___y_744_;
v___y_715_ = v___y_745_;
v___y_716_ = v___y_746_;
v___y_717_ = v___y_748_;
v___y_718_ = v___y_750_;
goto v___jp_712_;
}
else
{
lean_object* v___y_751_; uint8_t v___y_752_; 
lean_inc(v___y_746_);
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr(v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
if (v___y_752_ == 0)
{
lean_dec(v___y_751_);
v___y_713_ = v___y_743_;
v___y_714_ = v___y_744_;
v___y_715_ = v___y_745_;
v___y_716_ = v___y_746_;
v___y_717_ = v___y_748_;
v___y_718_ = v___y_750_;
goto v___jp_712_;
}
else
{
uint8_t v_tag_753_; 
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_753_};
return _res;
}
}
}
v___jp_754_:
{
lean_object* v___y_760_; uint8_t v___y_761_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_759_, v_forceExpose_632_, v_a_636_, v_a_637_);
v___y_760_ = _res.v0;
v___y_761_ = _res.v1;
}
if (v___y_761_ == 0)
{
lean_dec(v___y_760_);
if (v_defeq_633_ == 0)
{
v___y_743_ = v___y_755_;
v___y_744_ = v___y_756_;
v___y_745_ = v___y_757_;
v___y_746_ = v___y_758_;
v___y_747_ = v_a_634_;
v___y_748_ = v_a_635_;
v___y_749_ = v_a_636_;
v___y_750_ = v_a_637_;
goto v___jp_742_;
}
else
{
lean_object* v___x_762_; lean_object* v___y_763_; uint8_t v___y_764_; 
v___x_762_ = l_Lean_defeqAttr;
lean_inc(v___y_758_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v___x_762_, v___y_758_, v_a_634_, v_a_635_, v_a_636_, v_a_637_);
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
if (v___y_764_ == 0)
{
lean_dec(v___y_763_);
v___y_743_ = v___y_755_;
v___y_744_ = v___y_756_;
v___y_745_ = v___y_757_;
v___y_746_ = v___y_758_;
v___y_747_ = v_a_634_;
v___y_748_ = v_a_635_;
v___y_749_ = v_a_636_;
v___y_750_ = v_a_637_;
goto v___jp_742_;
}
else
{
uint8_t v_tag_765_; 
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
v_tag_765_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_765_};
return _res;
}
}
}
else
{
uint8_t v_tag_766_; 
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_760_, v_tag_766_};
return _res;
}
}
v___jp_767_:
{
uint8_t v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_771_ = 1;
lean_inc_n(v___y_770_, 2);
v___x_772_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_772_, 0, v___y_770_);
lean_ctor_set(v___x_772_, 1, v_levelParams_626_);
lean_ctor_set(v___x_772_, 2, v_type_627_);
v___x_773_ = lean_box(0);
v___x_774_ = 0;
v___x_775_ = lean_box(0);
v___x_776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_776_, 0, v___y_770_);
lean_ctor_set(v___x_776_, 1, v___x_775_);
v___x_777_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_777_, 0, v___x_772_);
lean_ctor_set(v___x_777_, 1, v_value_628_);
lean_ctor_set(v___x_777_, 2, v___x_773_);
lean_ctor_set(v___x_777_, 3, v___x_776_);
lean_ctor_set_uint8(v___x_777_, sizeof(void*)*4, v___x_774_);
v___x_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
v___y_755_ = v___x_771_;
v___y_756_ = v___y_768_;
v___y_757_ = v___y_769_;
v___y_758_ = v___y_770_;
v___y_759_ = v___x_778_;
goto v___jp_754_;
}
v___jp_779_:
{
lean_object* v___y_783_; uint8_t v___y_784_; lean_object* v___f_785_; uint8_t v___x_786_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v___y_782_, v_a_637_);
v___y_783_ = _res.v0;
v___y_784_ = _res.v1;
}
lean_inc(v_levelParams_626_);
lean_inc(v___y_783_);
v___f_785_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__0), 4, 3);
lean_closure_set(v___f_785_, 0, v___y_783_);
lean_closure_set(v___f_785_, 1, v_levelParams_626_);
lean_closure_set(v___f_785_, 2, v___y_780_);
lean_inc_ref(v_env_706_);
v___x_786_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_type_627_);
if (v___x_786_ == 0)
{
uint8_t v___x_787_; 
v___x_787_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_value_628_);
if (v___x_787_ == 0)
{
uint8_t v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_788_ = 1;
lean_inc_n(v___y_783_, 2);
v___x_789_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_789_, 0, v___y_783_);
lean_ctor_set(v___x_789_, 1, v_levelParams_626_);
lean_ctor_set(v___x_789_, 2, v_type_627_);
v___x_790_ = lean_box(0);
v___x_791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_791_, 0, v___y_783_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_792_, 0, v___x_789_);
lean_ctor_set(v___x_792_, 1, v_value_628_);
lean_ctor_set(v___x_792_, 2, v___x_791_);
v___x_793_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
v___y_755_ = v___x_788_;
v___y_756_ = v___y_781_;
v___y_757_ = v___f_785_;
v___y_758_ = v___y_783_;
v___y_759_ = v___x_793_;
goto v___jp_754_;
}
else
{
v___y_768_ = v___y_781_;
v___y_769_ = v___f_785_;
v___y_770_ = v___y_783_;
goto v___jp_767_;
}
}
else
{
lean_dec_ref(v_env_706_);
v___y_768_ = v___y_781_;
v___y_769_ = v___f_785_;
v___y_770_ = v___y_783_;
goto v___jp_767_;
}
}
v___jp_794_:
{
if (v___y_796_ == 0)
{
lean_object* v___x_801_; 
v___x_801_ = lean_st_ref_take(v___y_800_);
if (v_logWrites_709_ == 0)
{
lean_object* v_env_802_; lean_object* v_nextMacroScope_803_; lean_object* v_ngen_804_; lean_object* v_auxDeclNGen_805_; lean_object* v_traceState_806_; lean_object* v_recordedDeps_807_; lean_object* v_messages_808_; lean_object* v_infoState_809_; lean_object* v_snapshotTasks_810_; lean_object* v___x_811_; 
v_env_802_ = lean_ctor_get(v___x_801_, 0);
lean_inc_ref(v_env_802_);
v_nextMacroScope_803_ = lean_ctor_get(v___x_801_, 1);
lean_inc(v_nextMacroScope_803_);
v_ngen_804_ = lean_ctor_get(v___x_801_, 2);
lean_inc_ref(v_ngen_804_);
v_auxDeclNGen_805_ = lean_ctor_get(v___x_801_, 3);
lean_inc_ref(v_auxDeclNGen_805_);
v_traceState_806_ = lean_ctor_get(v___x_801_, 4);
lean_inc_ref(v_traceState_806_);
v_recordedDeps_807_ = lean_ctor_get(v___x_801_, 6);
lean_inc_ref(v_recordedDeps_807_);
v_messages_808_ = lean_ctor_get(v___x_801_, 7);
lean_inc_ref(v_messages_808_);
v_infoState_809_ = lean_ctor_get(v___x_801_, 8);
lean_inc_ref(v_infoState_809_);
v_snapshotTasks_810_ = lean_ctor_get(v___x_801_, 9);
lean_inc_ref(v_snapshotTasks_810_);
lean_dec(v___x_801_);
v___x_811_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_707_, v_env_802_, v___y_798_, v_asyncMode_708_, v___x_711_, v___y_795_);
v_nextMacroScope_672_ = v_nextMacroScope_803_;
v_ngen_673_ = v_ngen_804_;
v_auxDeclNGen_674_ = v_auxDeclNGen_805_;
v_traceState_675_ = v_traceState_806_;
v_recordedDeps_676_ = v_recordedDeps_807_;
v_messages_677_ = v_messages_808_;
v_infoState_678_ = v_infoState_809_;
v_snapshotTasks_679_ = v_snapshotTasks_810_;
v___y_680_ = v___y_797_;
v___y_681_ = v___y_799_;
v___y_682_ = v___y_800_;
v___y_683_ = v___x_811_;
goto v___jp_671_;
}
else
{
lean_object* v_env_812_; lean_object* v_nextMacroScope_813_; lean_object* v_ngen_814_; lean_object* v_auxDeclNGen_815_; lean_object* v_traceState_816_; lean_object* v_recordedDeps_817_; lean_object* v_messages_818_; lean_object* v_infoState_819_; lean_object* v_snapshotTasks_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v_env_812_ = lean_ctor_get(v___x_801_, 0);
lean_inc_ref(v_env_812_);
v_nextMacroScope_813_ = lean_ctor_get(v___x_801_, 1);
lean_inc(v_nextMacroScope_813_);
v_ngen_814_ = lean_ctor_get(v___x_801_, 2);
lean_inc_ref(v_ngen_814_);
v_auxDeclNGen_815_ = lean_ctor_get(v___x_801_, 3);
lean_inc_ref(v_auxDeclNGen_815_);
v_traceState_816_ = lean_ctor_get(v___x_801_, 4);
lean_inc_ref(v_traceState_816_);
v_recordedDeps_817_ = lean_ctor_get(v___x_801_, 6);
lean_inc_ref(v_recordedDeps_817_);
v_messages_818_ = lean_ctor_get(v___x_801_, 7);
lean_inc_ref(v_messages_818_);
v_infoState_819_ = lean_ctor_get(v___x_801_, 8);
lean_inc_ref(v_infoState_819_);
v_snapshotTasks_820_ = lean_ctor_get(v___x_801_, 9);
lean_inc_ref(v_snapshotTasks_820_);
lean_dec(v___x_801_);
v___x_821_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_707_, v_env_812_);
lean_dec_ref(v_env_812_);
v___x_822_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_707_, v___x_821_, v___y_798_, v_asyncMode_708_, v___x_711_, v___y_795_);
v_nextMacroScope_672_ = v_nextMacroScope_813_;
v_ngen_673_ = v_ngen_814_;
v_auxDeclNGen_674_ = v_auxDeclNGen_815_;
v_traceState_675_ = v_traceState_816_;
v_recordedDeps_676_ = v_recordedDeps_817_;
v_messages_677_ = v_messages_818_;
v_infoState_678_ = v_infoState_819_;
v_snapshotTasks_679_ = v_snapshotTasks_820_;
v___y_680_ = v___y_797_;
v___y_681_ = v___y_799_;
v___y_682_ = v___y_800_;
v___y_683_ = v___x_822_;
goto v___jp_671_;
}
}
else
{
uint8_t v_tag_823_; 
lean_dec_ref(v___y_798_);
v_tag_823_ = 0;
struct lean_results_1 _res = {v___y_797_, v_tag_823_};
return _res;
}
}
v___jp_824_:
{
if (v_inferRfl_631_ == 0)
{
v___y_795_ = v___y_826_;
v___y_796_ = v___y_825_;
v___y_797_ = v___y_827_;
v___y_798_ = v___y_828_;
v___y_799_ = v___y_830_;
v___y_800_ = v___y_832_;
goto v___jp_794_;
}
else
{
lean_object* v___y_833_; uint8_t v___y_834_; 
lean_inc(v___y_827_);
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr(v___y_827_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
v___y_833_ = _res.v0;
v___y_834_ = _res.v1;
}
if (v___y_834_ == 0)
{
lean_dec(v___y_833_);
v___y_795_ = v___y_826_;
v___y_796_ = v___y_825_;
v___y_797_ = v___y_827_;
v___y_798_ = v___y_828_;
v___y_799_ = v___y_830_;
v___y_800_ = v___y_832_;
goto v___jp_794_;
}
else
{
uint8_t v_tag_835_; 
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
v_tag_835_ = 1;
struct lean_results_1 _res = {v___y_833_, v_tag_835_};
return _res;
}
}
}
v___jp_836_:
{
lean_object* v___y_846_; uint8_t v___y_847_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_845_, v_forceExpose_632_, v___y_838_, v___y_837_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
if (v___y_847_ == 0)
{
lean_dec(v___y_846_);
if (v_defeq_633_ == 0)
{
v___y_825_ = v___y_840_;
v___y_826_ = v___y_839_;
v___y_827_ = v___y_841_;
v___y_828_ = v___y_844_;
v___y_829_ = v___y_842_;
v___y_830_ = v___y_843_;
v___y_831_ = v___y_838_;
v___y_832_ = v___y_837_;
goto v___jp_824_;
}
else
{
lean_object* v___x_848_; lean_object* v___y_849_; uint8_t v___y_850_; 
v___x_848_ = l_Lean_defeqAttr;
lean_inc(v___y_841_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v___x_848_, v___y_841_, v___y_842_, v___y_843_, v___y_838_, v___y_837_);
v___y_849_ = _res.v0;
v___y_850_ = _res.v1;
}
if (v___y_850_ == 0)
{
lean_dec(v___y_849_);
v___y_825_ = v___y_840_;
v___y_826_ = v___y_839_;
v___y_827_ = v___y_841_;
v___y_828_ = v___y_844_;
v___y_829_ = v___y_842_;
v___y_830_ = v___y_843_;
v___y_831_ = v___y_838_;
v___y_832_ = v___y_837_;
goto v___jp_824_;
}
else
{
uint8_t v_tag_851_; 
lean_dec_ref(v___y_844_);
lean_dec(v___y_841_);
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_849_, v_tag_851_};
return _res;
}
}
}
else
{
uint8_t v_tag_852_; 
lean_dec_ref(v___y_844_);
lean_dec(v___y_841_);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_846_, v_tag_852_};
return _res;
}
}
v___jp_853_:
{
uint8_t v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_861_ = 1;
lean_inc_n(v___y_858_, 2);
v___x_862_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_862_, 0, v___y_858_);
lean_ctor_set(v___x_862_, 1, v_levelParams_626_);
lean_ctor_set(v___x_862_, 2, v_type_627_);
v___x_863_ = lean_box(0);
v___x_864_ = 0;
v___x_865_ = lean_box(0);
v___x_866_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_866_, 0, v___y_858_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v___x_867_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_867_, 0, v___x_862_);
lean_ctor_set(v___x_867_, 1, v_value_628_);
lean_ctor_set(v___x_867_, 2, v___x_863_);
lean_ctor_set(v___x_867_, 3, v___x_866_);
lean_ctor_set_uint8(v___x_867_, sizeof(void*)*4, v___x_864_);
v___x_868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
v___y_837_ = v___y_854_;
v___y_838_ = v___y_855_;
v___y_839_ = v___x_861_;
v___y_840_ = v___y_856_;
v___y_841_ = v___y_858_;
v___y_842_ = v___y_857_;
v___y_843_ = v___y_859_;
v___y_844_ = v___y_860_;
v___y_845_ = v___x_868_;
goto v___jp_836_;
}
v___jp_869_:
{
lean_object* v___y_877_; uint8_t v___y_878_; lean_object* v___f_879_; uint8_t v___x_880_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v___y_872_, v___y_876_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
lean_inc(v_levelParams_626_);
lean_inc(v___y_877_);
v___f_879_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__0), 4, 3);
lean_closure_set(v___f_879_, 0, v___y_877_);
lean_closure_set(v___f_879_, 1, v_levelParams_626_);
lean_closure_set(v___f_879_, 2, v___y_870_);
lean_inc_ref(v_env_706_);
v___x_880_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_type_627_);
if (v___x_880_ == 0)
{
uint8_t v___x_881_; 
v___x_881_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_value_628_);
if (v___x_881_ == 0)
{
uint8_t v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_882_ = 1;
lean_inc_n(v___y_877_, 2);
v___x_883_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_883_, 0, v___y_877_);
lean_ctor_set(v___x_883_, 1, v_levelParams_626_);
lean_ctor_set(v___x_883_, 2, v_type_627_);
v___x_884_ = lean_box(0);
v___x_885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_885_, 0, v___y_877_);
lean_ctor_set(v___x_885_, 1, v___x_884_);
v___x_886_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_886_, 0, v___x_883_);
lean_ctor_set(v___x_886_, 1, v_value_628_);
lean_ctor_set(v___x_886_, 2, v___x_885_);
v___x_887_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
v___y_837_ = v___y_876_;
v___y_838_ = v___y_875_;
v___y_839_ = v___x_882_;
v___y_840_ = v___y_871_;
v___y_841_ = v___y_877_;
v___y_842_ = v___y_873_;
v___y_843_ = v___y_874_;
v___y_844_ = v___f_879_;
v___y_845_ = v___x_887_;
goto v___jp_836_;
}
else
{
v___y_854_ = v___y_876_;
v___y_855_ = v___y_875_;
v___y_856_ = v___y_871_;
v___y_857_ = v___y_873_;
v___y_858_ = v___y_877_;
v___y_859_ = v___y_874_;
v___y_860_ = v___f_879_;
goto v___jp_853_;
}
}
else
{
lean_dec_ref(v_env_706_);
v___y_854_ = v___y_876_;
v___y_855_ = v___y_875_;
v___y_856_ = v___y_871_;
v___y_857_ = v___y_873_;
v___y_858_ = v___y_877_;
v___y_859_ = v___y_874_;
v___y_860_ = v___f_879_;
goto v___jp_853_;
}
}
v___jp_890_:
{
if (v___y_894_ == 0)
{
lean_dec(v___x_889_);
v___y_870_ = v___y_891_;
v___y_871_ = v___y_892_;
v___y_872_ = v___y_893_;
v___y_873_ = v___y_895_;
v___y_874_ = v___y_896_;
v___y_875_ = v___y_897_;
v___y_876_ = v___y_898_;
goto v___jp_869_;
}
else
{
lean_object* v___x_899_; lean_object* v___x_900_; 
lean_inc_ref(v_type_627_);
v___x_899_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_899_, 0, v_type_627_);
lean_ctor_set_uint8(v___x_899_, sizeof(void*)*1, v___x_888_);
lean_ctor_set_uint8(v___x_899_, sizeof(void*)*1 + 1, v_defeq_633_);
v___x_900_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v___x_889_, v___x_899_);
lean_dec_ref_known(v___x_899_, 1);
lean_dec(v___x_889_);
if (lean_obj_tag(v___x_900_) == 1)
{
lean_object* v_val_901_; lean_object* v_fst_902_; lean_object* v_snd_903_; uint8_t v___x_904_; 
v_val_901_ = lean_ctor_get(v___x_900_, 0);
lean_inc(v_val_901_);
lean_dec_ref_known(v___x_900_, 1);
v_fst_902_ = lean_ctor_get(v_val_901_, 0);
lean_inc(v_fst_902_);
v_snd_903_ = lean_ctor_get(v_val_901_, 1);
lean_inc(v_snd_903_);
lean_dec(v_val_901_);
v___x_904_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_levelParams_626_, v_snd_903_);
lean_dec(v_snd_903_);
if (v___x_904_ == 0)
{
lean_dec(v_fst_902_);
v___y_870_ = v___y_891_;
v___y_871_ = v___y_892_;
v___y_872_ = v___y_893_;
v___y_873_ = v___y_895_;
v___y_874_ = v___y_896_;
v___y_875_ = v___y_897_;
v___y_876_ = v___y_898_;
goto v___jp_869_;
}
else
{
uint8_t v_tag_905_; 
lean_dec(v___y_893_);
lean_dec_ref(v___y_891_);
lean_dec_ref(v_env_706_);
lean_dec_ref(v_value_628_);
lean_dec_ref(v_type_627_);
lean_dec(v_levelParams_626_);
v_tag_905_ = 0;
struct lean_results_1 _res = {v_fst_902_, v_tag_905_};
return _res;
}
}
else
{
lean_dec(v___x_900_);
v___y_870_ = v___y_891_;
v___y_871_ = v___y_892_;
v___y_872_ = v___y_893_;
v___y_873_ = v___y_895_;
v___y_874_ = v___y_896_;
v___y_875_ = v___y_897_;
v___y_876_ = v___y_898_;
goto v___jp_869_;
}
}
}
v___jp_906_:
{
if (v_cache_630_ == 0)
{
lean_dec_ref(v___y_910_);
lean_dec(v___x_889_);
v___y_780_ = v___y_907_;
v___y_781_ = v___y_908_;
v___y_782_ = v___y_911_;
goto v___jp_779_;
}
else
{
if (v___y_908_ == 0)
{
lean_object* v___x_912_; 
v___x_912_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v___x_889_, v___y_910_);
lean_dec_ref(v___y_910_);
if (lean_obj_tag(v___x_912_) == 1)
{
lean_object* v_val_913_; lean_object* v_fst_914_; lean_object* v_snd_915_; uint8_t v___x_916_; 
v_val_913_ = lean_ctor_get(v___x_912_, 0);
lean_inc(v_val_913_);
lean_dec_ref_known(v___x_912_, 1);
v_fst_914_ = lean_ctor_get(v_val_913_, 0);
lean_inc(v_fst_914_);
v_snd_915_ = lean_ctor_get(v_val_913_, 1);
lean_inc(v_snd_915_);
lean_dec(v_val_913_);
v___x_916_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_levelParams_626_, v_snd_915_);
lean_dec(v_snd_915_);
if (v___x_916_ == 0)
{
lean_dec(v_fst_914_);
v___y_891_ = v___y_907_;
v___y_892_ = v___y_908_;
v___y_893_ = v___y_911_;
v___y_894_ = v___y_909_;
v___y_895_ = v_a_634_;
v___y_896_ = v_a_635_;
v___y_897_ = v_a_636_;
v___y_898_ = v_a_637_;
goto v___jp_890_;
}
else
{
uint8_t v_tag_917_; 
lean_dec(v___y_911_);
lean_dec_ref(v___y_907_);
lean_dec(v___x_889_);
lean_dec_ref(v_env_706_);
lean_dec_ref(v_value_628_);
lean_dec_ref(v_type_627_);
lean_dec(v_levelParams_626_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v_fst_914_, v_tag_917_};
return _res;
}
}
else
{
lean_dec(v___x_912_);
v___y_891_ = v___y_907_;
v___y_892_ = v___y_908_;
v___y_893_ = v___y_911_;
v___y_894_ = v___y_909_;
v___y_895_ = v_a_634_;
v___y_896_ = v_a_635_;
v___y_897_ = v_a_636_;
v___y_898_ = v_a_637_;
goto v___jp_890_;
}
}
else
{
lean_dec_ref(v___y_910_);
lean_dec(v___x_889_);
v___y_780_ = v___y_907_;
v___y_781_ = v___y_908_;
v___y_782_ = v___y_911_;
goto v___jp_779_;
}
}
}
v___jp_918_:
{
if (!lean_is_scalar(v_kind_x3f_629_))
{
lean_object* v_val_923_; 
v_val_923_ = lean_ctor_get(v_kind_x3f_629_, 0);
lean_inc(v_val_923_);
lean_dec_ref_known(v_kind_x3f_629_, 1);
lean_inc_ref(v___y_920_);
v___y_907_ = v___y_920_;
v___y_908_ = v___y_921_;
v___y_909_ = v___y_919_;
v___y_910_ = v___y_920_;
v___y_911_ = v_val_923_;
goto v___jp_906_;
}
else
{
lean_object* v___x_922_; 
v___x_922_ = ((lean_object*)(l_Lean_Meta_mkAuxLemma___closed__1));
lean_inc_ref(v___y_920_);
v___y_907_ = v___y_920_;
v___y_908_ = v___y_921_;
v___y_909_ = v___y_919_;
v___y_910_ = v___y_920_;
v___y_911_ = v___x_922_;
goto v___jp_906_;
}
}
v___jp_924_:
{
lean_object* v___x_926_; uint8_t v___x_927_; 
lean_inc_ref(v_type_627_);
v___x_926_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_926_, 0, v_type_627_);
lean_ctor_set_uint8(v___x_926_, sizeof(void*)*1, v___y_925_);
lean_ctor_set_uint8(v___x_926_, sizeof(void*)*1 + 1, v_defeq_633_);
v___x_927_ = l_Lean_Expr_hasNativeComputationAxiom(v_value_628_);
if (v___x_927_ == 0)
{
v___y_919_ = v___y_925_;
v___y_920_ = v___x_926_;
v___y_921_ = v___x_888_;
goto v___jp_918_;
}
else
{
lean_object* v___x_928_; lean_object* v_asyncMode_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___f_932_; lean_object* v___x_933_; 
v___x_928_ = l_Lean_nativeComputationRefExt;
v_asyncMode_929_ = lean_ctor_get(v___x_928_, 2);
v___x_930_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_704_, v___x_928_, v_env_706_, v_asyncMode_929_, v___x_711_, v___x_888_);
v___x_931_ = lean_box(v___x_888_);
v___f_932_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__2___boxed), 3, 2);
lean_closure_set(v___f_932_, 0, v___x_930_);
lean_closure_set(v___f_932_, 1, v___x_931_);
v___x_933_ = lean_find_expr(v___f_932_, v_value_628_);
lean_dec_ref(v___f_932_);
if (!lean_is_scalar(v___x_933_))
{
lean_dec_ref_known(v___x_933_, 1);
v___y_919_ = v___y_925_;
v___y_920_ = v___x_926_;
v___y_921_ = v___x_927_;
goto v___jp_918_;
}
else
{
v___y_919_ = v___y_925_;
v___y_920_ = v___x_926_;
v___y_921_ = v___x_888_;
goto v___jp_918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___boxed(lean_object* v_levelParams_935_, lean_object* v_type_936_, lean_object* v_value_937_, lean_object* v_kind_x3f_938_, lean_object* v_cache_939_, lean_object* v_inferRfl_940_, lean_object* v_forceExpose_941_, lean_object* v_defeq_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
uint8_t v_cache_boxed_948_; uint8_t v_inferRfl_boxed_949_; uint8_t v_forceExpose_boxed_950_; uint8_t v_defeq_boxed_951_; lean_object* v_res_952_; 
v_cache_boxed_948_ = lean_unbox(v_cache_939_);
v_inferRfl_boxed_949_ = lean_unbox(v_inferRfl_940_);
v_forceExpose_boxed_950_ = lean_unbox(v_forceExpose_941_);
v_defeq_boxed_951_ = lean_unbox(v_defeq_942_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxLemma(v_levelParams_935_, v_type_936_, v_value_937_, v_kind_x3f_938_, v_cache_boxed_948_, v_inferRfl_boxed_949_, v_forceExpose_boxed_950_, v_defeq_boxed_951_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v_a_946_);
lean_dec_ref(v_a_945_);
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1(lean_object* v_00_u03b2_953_, lean_object* v_x_954_, lean_object* v_x_955_, lean_object* v_x_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(v_x_954_, v_x_955_, v_x_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3(lean_object* v_00_u03b2_958_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg(){
_start:
{
lean_object* v___x_961_; 
v___x_961_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg___boxed(lean_object* v___dummy_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg();
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2(lean_object* v_00_u03b2_964_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(lean_object* v_00_u03b2_966_, lean_object* v_x_967_, lean_object* v_x_968_){
_start:
{
lean_object* v___x_969_; 
v___x_969_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v_x_967_, v_x_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___boxed(lean_object* v_00_u03b2_970_, lean_object* v_x_971_, lean_object* v_x_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(v_00_u03b2_970_, v_x_971_, v_x_972_);
lean_dec_ref(v_x_972_);
lean_dec_ref(v_x_971_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(lean_object* v_00_u03b2_974_, lean_object* v_x_975_, size_t v_x_976_, size_t v_x_977_, lean_object* v_x_978_, lean_object* v_x_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_975_, v_x_976_, v_x_977_, v_x_978_, v_x_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___boxed(lean_object* v_00_u03b2_981_, lean_object* v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_, lean_object* v_x_985_, lean_object* v_x_986_){
_start:
{
size_t v_x_6897__boxed_987_; size_t v_x_6898__boxed_988_; lean_object* v_res_989_; 
v_x_6897__boxed_987_ = lean_unbox_usize(v_x_983_);
lean_dec(v_x_983_);
v_x_6898__boxed_988_ = lean_unbox_usize(v_x_984_);
lean_dec(v_x_984_);
v_res_989_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(v_00_u03b2_981_, v_x_982_, v_x_6897__boxed_987_, v_x_6898__boxed_988_, v_x_985_, v_x_986_);
return v_res_989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(lean_object* v_00_u03b1_990_, lean_object* v_attrName_991_, lean_object* v_declName_992_, lean_object* v_asyncPrefix_x3f_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_attrName_991_, v_declName_992_, v_asyncPrefix_x3f_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1001_, lean_object* v_attrName_1002_, lean_object* v_declName_1003_, lean_object* v_asyncPrefix_x3f_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(v_00_u03b1_1001_, v_attrName_1002_, v_declName_1003_, v_asyncPrefix_x3f_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(lean_object* v_00_u03b1_1011_, lean_object* v_attrName_1012_, lean_object* v_declName_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_attrName_1012_, v_declName_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1021_, lean_object* v_attrName_1022_, lean_object* v_declName_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(v_00_u03b1_1021_, v_attrName_1022_, v_declName_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(lean_object* v_00_u03b2_1030_, lean_object* v_x_1031_, size_t v_x_1032_, lean_object* v_x_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_1031_, v_x_1032_, v_x_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
size_t v_x_6956__boxed_1039_; lean_object* v_res_1040_; 
v_x_6956__boxed_1039_ = lean_unbox_usize(v_x_1037_);
lean_dec(v_x_1037_);
v_res_1040_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(v_00_u03b2_1035_, v_x_1036_, v_x_6956__boxed_1039_, v_x_1038_);
lean_dec_ref(v_x_1038_);
lean_dec_ref(v_x_1036_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_1041_, lean_object* v_n_1042_, lean_object* v_k_1043_, lean_object* v_v_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(v_n_1042_, v_k_1043_, v_v_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_1046_, size_t v_depth_1047_, lean_object* v_keys_1048_, lean_object* v_vals_1049_, lean_object* v_heq_1050_, lean_object* v_i_1051_, lean_object* v_entries_1052_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_depth_1047_, v_keys_1048_, v_vals_1049_, v_i_1051_, v_entries_1052_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1054_, lean_object* v_depth_1055_, lean_object* v_keys_1056_, lean_object* v_vals_1057_, lean_object* v_heq_1058_, lean_object* v_i_1059_, lean_object* v_entries_1060_){
_start:
{
size_t v_depth_boxed_1061_; lean_object* v_res_1062_; 
v_depth_boxed_1061_ = lean_unbox_usize(v_depth_1055_);
lean_dec(v_depth_1055_);
v_res_1062_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(v_00_u03b2_1054_, v_depth_boxed_1061_, v_keys_1056_, v_vals_1057_, v_heq_1058_, v_i_1059_, v_entries_1060_);
lean_dec_ref(v_vals_1057_);
lean_dec_ref(v_keys_1056_);
return v_res_1062_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(lean_object* v_00_u03b1_1063_, lean_object* v_msg_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v_msg_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_msg_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(v_00_u03b1_1072_, v_msg_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(lean_object* v_00_u03b2_1080_, lean_object* v_keys_1081_, lean_object* v_vals_1082_, lean_object* v_heq_1083_, lean_object* v_k_1084_, lean_object* v_miss_1085_, size_t v_i_1086_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_keys_1081_, v_vals_1082_, v_k_1084_, v_miss_1085_, v_i_1086_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1088_, lean_object* v_keys_1089_, lean_object* v_vals_1090_, lean_object* v_heq_1091_, lean_object* v_k_1092_, lean_object* v_miss_1093_, lean_object* v_i_1094_){
_start:
{
size_t v_i_boxed_1095_; lean_object* v_res_1096_; 
v_i_boxed_1095_ = lean_unbox_usize(v_i_1094_);
lean_dec(v_i_1094_);
v_res_1096_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(v_00_u03b2_1088_, v_keys_1089_, v_vals_1090_, v_heq_1091_, v_k_1092_, v_miss_1093_, v_i_boxed_1095_);
lean_dec(v_miss_1093_);
lean_dec_ref(v_k_1092_);
lean_dec_ref(v_vals_1090_);
lean_dec_ref(v_keys_1089_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9(lean_object* v_00_u03b2_1097_, lean_object* v_x_1098_, lean_object* v_x_1099_, lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(v_x_1098_, v_x_1099_, v_x_1100_, v_x_1101_);
return v___x_1102_;
}
}
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_DefEqAttrib(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_AuxLemma(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DefEqAttrib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_instInhabitedAuxLemmas_default = _init_l_Lean_Meta_instInhabitedAuxLemmas_default();
lean_mark_persistent(l_Lean_Meta_instInhabitedAuxLemmas_default);
l_Lean_Meta_instInhabitedAuxLemmas = _init_l_Lean_Meta_instInhabitedAuxLemmas();
lean_mark_persistent(l_Lean_Meta_instInhabitedAuxLemmas);
res = l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_auxLemmasExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_auxLemmasExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_AuxLemma(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_DefEqAttrib(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_AuxLemma(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DefEqAttrib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_AuxLemma(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_AuxLemma(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_AuxLemma(builtin);
}
#ifdef __cplusplus
}
#endif
