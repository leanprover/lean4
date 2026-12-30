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
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_auxLemmasExt;
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkAuxLemma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_proof"};
static const lean_object* l_Lean_Meta_mkAuxLemma___closed__0 = (const lean_object*)&l_Lean_Meta_mkAuxLemma___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkAuxLemma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkAuxLemma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 32, 192, 173, 72, 22, 234, 250)}};
static const lean_object* l_Lean_Meta_mkAuxLemma___closed__1 = (const lean_object*)&l_Lean_Meta_mkAuxLemma___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(lean_object* v___x_42_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_44_, 0, v___x_42_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object* v___x_45_, lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(v___x_45_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; uint8_t v___x_62_; lean_object* v___x_63_; 
v___f_58_ = lean_obj_once(&l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_);
v___x_59_ = lean_box(0);
v___x_60_ = lean_box(1);
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_));
v___x_62_ = 0;
v___x_63_ = l_Lean_registerEnvExtension___redArg(v___f_58_, v___x_59_, v___x_60_, v___x_61_, v___x_62_, v___x_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2____boxed(lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_();
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(lean_object* v_kind_66_, lean_object* v___y_67_){
_start:
{
lean_object* v___x_69_; lean_object* v_auxDeclNGen_70_; lean_object* v___x_71_; lean_object* v_env_72_; lean_object* v___x_73_; lean_object* v_fst_74_; lean_object* v_snd_75_; lean_object* v___x_76_; lean_object* v_env_77_; lean_object* v_nextMacroScope_78_; lean_object* v_ngen_79_; lean_object* v_traceState_80_; lean_object* v_cache_81_; lean_object* v_recordedDeps_82_; lean_object* v_messages_83_; lean_object* v_infoState_84_; lean_object* v_snapshotTasks_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_94_; 
v___x_69_ = lean_st_ref_get(v___y_67_);
v_auxDeclNGen_70_ = lean_ctor_get(v___x_69_, 3);
lean_inc_ref(v_auxDeclNGen_70_);
lean_dec(v___x_69_);
v___x_71_ = lean_st_ref_get(v___y_67_);
v_env_72_ = lean_ctor_get(v___x_71_, 0);
lean_inc_ref(v_env_72_);
lean_dec(v___x_71_);
v___x_73_ = l_Lean_DeclNameGenerator_mkUniqueName(v_env_72_, v_auxDeclNGen_70_, v_kind_66_);
v_fst_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_fst_74_);
v_snd_75_ = lean_ctor_get(v___x_73_, 1);
lean_inc(v_snd_75_);
lean_dec_ref(v___x_73_);
v___x_76_ = lean_st_ref_take(v___y_67_);
v_env_77_ = lean_ctor_get(v___x_76_, 0);
v_nextMacroScope_78_ = lean_ctor_get(v___x_76_, 1);
v_ngen_79_ = lean_ctor_get(v___x_76_, 2);
v_traceState_80_ = lean_ctor_get(v___x_76_, 4);
v_cache_81_ = lean_ctor_get(v___x_76_, 5);
v_recordedDeps_82_ = lean_ctor_get(v___x_76_, 6);
v_messages_83_ = lean_ctor_get(v___x_76_, 7);
v_infoState_84_ = lean_ctor_get(v___x_76_, 8);
v_snapshotTasks_85_ = lean_ctor_get(v___x_76_, 9);
v_isSharedCheck_94_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_94_ == 0)
{
lean_object* v_unused_95_; 
v_unused_95_ = lean_ctor_get(v___x_76_, 3);
lean_dec(v_unused_95_);
v___x_87_ = v___x_76_;
v_isShared_88_ = v_isSharedCheck_94_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_snapshotTasks_85_);
lean_inc(v_infoState_84_);
lean_inc(v_messages_83_);
lean_inc(v_recordedDeps_82_);
lean_inc(v_cache_81_);
lean_inc(v_traceState_80_);
lean_inc(v_ngen_79_);
lean_inc(v_nextMacroScope_78_);
lean_inc(v_env_77_);
lean_dec(v___x_76_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_94_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_90_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 3, v_snd_75_);
v___x_90_ = v___x_87_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_env_77_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_nextMacroScope_78_);
lean_ctor_set(v_reuseFailAlloc_93_, 2, v_ngen_79_);
lean_ctor_set(v_reuseFailAlloc_93_, 3, v_snd_75_);
lean_ctor_set(v_reuseFailAlloc_93_, 4, v_traceState_80_);
lean_ctor_set(v_reuseFailAlloc_93_, 5, v_cache_81_);
lean_ctor_set(v_reuseFailAlloc_93_, 6, v_recordedDeps_82_);
lean_ctor_set(v_reuseFailAlloc_93_, 7, v_messages_83_);
lean_ctor_set(v_reuseFailAlloc_93_, 8, v_infoState_84_);
lean_ctor_set(v_reuseFailAlloc_93_, 9, v_snapshotTasks_85_);
v___x_90_ = v_reuseFailAlloc_93_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = lean_st_ref_put(v___y_67_, v___x_90_);
v___x_92_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_92_, 0, v_fst_74_);
return v___x_92_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg___boxed(lean_object* v_kind_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v_kind_96_, v___y_97_);
lean_dec(v___y_97_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0(lean_object* v_kind_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v_kind_100_, v___y_104_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___boxed(lean_object* v_kind_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0(v_kind_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
return v_res_113_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg(){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___closed__0);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg___boxed(lean_object* v___dummy_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg();
return v_res_119_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0(void){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___redArg();
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3(lean_object* v_00_u03b2_121_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(lean_object* v_x_123_, lean_object* v_x_124_, lean_object* v_x_125_, lean_object* v_x_126_){
_start:
{
lean_object* v_ks_127_; lean_object* v_vs_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_152_; 
v_ks_127_ = lean_ctor_get(v_x_123_, 0);
v_vs_128_ = lean_ctor_get(v_x_123_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v_x_123_);
if (v_isSharedCheck_152_ == 0)
{
v___x_130_ = v_x_123_;
v_isShared_131_ = v_isSharedCheck_152_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_vs_128_);
lean_inc(v_ks_127_);
lean_dec(v_x_123_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_152_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; uint8_t v___x_133_; 
v___x_132_ = lean_array_get_size(v_ks_127_);
v___x_133_ = lean_nat_dec_lt(v_x_124_, v___x_132_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_137_; 
lean_dec(v_x_124_);
v___x_134_ = lean_array_push(v_ks_127_, v_x_125_);
v___x_135_ = lean_array_push(v_vs_128_, v_x_126_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 1, v___x_135_);
lean_ctor_set(v___x_130_, 0, v___x_134_);
v___x_137_ = v___x_130_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v___x_134_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v___x_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
else
{
lean_object* v_k_x27_139_; uint8_t v___x_140_; 
v_k_x27_139_ = lean_array_fget_borrowed(v_ks_127_, v_x_124_);
v___x_140_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_125_, v_k_x27_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_142_; 
if (v_isShared_131_ == 0)
{
v___x_142_ = v___x_130_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_ks_127_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_vs_128_);
v___x_142_ = v_reuseFailAlloc_146_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_unsigned_to_nat(1u);
v___x_144_ = lean_nat_add(v_x_124_, v___x_143_);
lean_dec(v_x_124_);
v_x_123_ = v___x_142_;
v_x_124_ = v___x_144_;
goto _start;
}
}
else
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; 
v___x_147_ = lean_array_fset(v_ks_127_, v_x_124_, v_x_125_);
v___x_148_ = lean_array_fset(v_vs_128_, v_x_124_, v_x_126_);
lean_dec(v_x_124_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 1, v___x_148_);
lean_ctor_set(v___x_130_, 0, v___x_147_);
v___x_150_ = v___x_130_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___x_148_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(lean_object* v_n_153_, lean_object* v_k_154_, lean_object* v_v_155_){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = lean_unsigned_to_nat(0u);
v___x_157_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(v_n_153_, v___x_156_, v_k_154_, v_v_155_);
return v___x_157_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(lean_object* v_x_159_, size_t v_x_160_, size_t v_x_161_, lean_object* v_x_162_, lean_object* v_x_163_){
_start:
{
if (lean_ptr_tag(v_x_159_) == 0)
{
lean_object* v_es_164_; size_t v___x_165_; size_t v___x_166_; lean_object* v_j_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v_es_164_ = lean_ctor_get(v_x_159_, 0);
v___x_165_ = ((size_t)31ULL);
v___x_166_ = lean_usize_land(v_x_160_, v___x_165_);
v_j_167_ = lean_usize_to_nat(v___x_166_);
v___x_168_ = lean_array_get_size(v_es_164_);
v___x_169_ = lean_nat_dec_lt(v_j_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_dec(v_j_167_);
lean_dec(v_x_163_);
lean_dec_ref(v_x_162_);
return v_x_159_;
}
else
{
lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_209_; 
lean_inc_ref(v_es_164_);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_159_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; 
v_unused_210_ = lean_ctor_get(v_x_159_, 0);
lean_dec(v_unused_210_);
v___x_171_ = v_x_159_;
v_isShared_172_ = v_isSharedCheck_209_;
goto v_resetjp_170_;
}
else
{
lean_dec(v_x_159_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_209_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v_xs_173_; lean_object* v_v_174_; lean_object* v___x_175_; lean_object* v_xs_x27_176_; lean_object* v___y_178_; 
v_xs_173_ = lean_ensure_exclusive_array(v_es_164_);
v_v_174_ = lean_array_fget_borrowed(v_xs_173_, v_j_167_);
v___x_175_ = lean_box(0);
v_xs_x27_176_ = lean_array_fset_exclusive_no_dec(v_xs_173_, v_j_167_, v___x_175_);
switch(lean_obj_tag(v_v_174_))
{
case 0:
{
lean_object* v_key_183_; lean_object* v_val_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_194_; 
v_key_183_ = lean_ctor_get(v_v_174_, 0);
v_val_184_ = lean_ctor_get(v_v_174_, 1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_v_174_);
if (v_isSharedCheck_194_ == 0)
{
v___x_186_ = v_v_174_;
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_val_184_);
lean_inc(v_key_183_);
lean_dec(v_v_174_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
uint8_t v___x_188_; 
v___x_188_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_162_, v_key_183_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; 
lean_del_object(v___x_186_);
v___x_189_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_183_, v_val_184_, v_x_162_, v_x_163_);
v___x_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
v___y_178_ = v___x_190_;
goto v___jp_177_;
}
else
{
lean_object* v___x_192_; 
lean_dec(v_val_184_);
lean_dec(v_key_183_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v_x_163_);
lean_ctor_set(v___x_186_, 0, v_x_162_);
v___x_192_ = v___x_186_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_x_162_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_x_163_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
v___y_178_ = v___x_192_;
goto v___jp_177_;
}
}
}
}
case 1:
{
lean_object* v_node_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_207_; 
v_node_195_ = lean_ctor_get(v_v_174_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_v_174_);
if (v_isSharedCheck_207_ == 0)
{
v___x_197_ = v_v_174_;
v_isShared_198_ = v_isSharedCheck_207_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_node_195_);
lean_dec(v_v_174_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_207_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; size_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_199_ = ((size_t)5ULL);
v___x_200_ = lean_usize_shift_right(v_x_160_, v___x_199_);
v___x_201_ = ((size_t)1ULL);
v___x_202_ = lean_usize_add(v_x_161_, v___x_201_);
v___x_203_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_node_195_, v___x_200_, v___x_202_, v_x_162_, v_x_163_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_203_);
v___x_205_ = v___x_197_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
v___y_178_ = v___x_205_;
goto v___jp_177_;
}
}
}
case 2:
{
lean_object* v___x_208_; 
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v_x_162_);
lean_ctor_set(v___x_208_, 1, v_x_163_);
v___y_178_ = v___x_208_;
goto v___jp_177_;
}
default: LEAN_UNREACHABLE();
}
v___jp_177_:
{
lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_179_ = lean_array_fset(v_xs_x27_176_, v_j_167_, v___y_178_);
lean_dec(v_j_167_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 0, v___x_179_);
v___x_181_ = v___x_171_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_179_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
}
}
else
{
lean_object* v_ks_211_; lean_object* v_vs_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_230_; 
v_ks_211_ = lean_ctor_get(v_x_159_, 0);
v_vs_212_ = lean_ctor_get(v_x_159_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v_x_159_);
if (v_isSharedCheck_230_ == 0)
{
v___x_214_ = v_x_159_;
v_isShared_215_ = v_isSharedCheck_230_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_vs_212_);
lean_inc(v_ks_211_);
lean_dec(v_x_159_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_230_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_217_; 
if (v_isShared_215_ == 0)
{
v___x_217_ = v___x_214_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_ks_211_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_vs_212_);
v___x_217_ = v_reuseFailAlloc_229_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v_newNode_218_; size_t v___x_219_; uint8_t v___x_220_; 
v_newNode_218_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(v___x_217_, v_x_162_, v_x_163_);
v___x_219_ = ((size_t)7ULL);
v___x_220_ = lean_usize_dec_le(v___x_219_, v_x_161_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_221_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_218_);
v___x_222_ = lean_unsigned_to_nat(4u);
v___x_223_ = lean_nat_dec_lt(v___x_221_, v___x_222_);
lean_dec(v___x_221_);
if (v___x_223_ == 0)
{
lean_object* v_ks_224_; lean_object* v_vs_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v_ks_224_ = lean_ctor_get(v_newNode_218_, 0);
lean_inc_ref(v_ks_224_);
v_vs_225_ = lean_ctor_get(v_newNode_218_, 1);
lean_inc_ref(v_vs_225_);
lean_dec_ref(v_newNode_218_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___closed__0);
v___x_228_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_x_161_, v_ks_224_, v_vs_225_, v___x_226_, v___x_227_);
lean_dec_ref(v_vs_225_);
lean_dec_ref(v_ks_224_);
return v___x_228_;
}
else
{
return v_newNode_218_;
}
}
else
{
return v_newNode_218_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(size_t v_depth_231_, lean_object* v_keys_232_, lean_object* v_vals_233_, lean_object* v_i_234_, lean_object* v_entries_235_){
_start:
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_array_get_size(v_keys_232_);
v___x_237_ = lean_nat_dec_lt(v_i_234_, v___x_236_);
if (v___x_237_ == 0)
{
lean_dec(v_i_234_);
return v_entries_235_;
}
else
{
lean_object* v_k_238_; lean_object* v_v_239_; uint64_t v___x_240_; size_t v_h_241_; size_t v___x_242_; lean_object* v___x_243_; size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v_h_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v_k_238_ = lean_array_fget_borrowed(v_keys_232_, v_i_234_);
v_v_239_ = lean_array_fget_borrowed(v_vals_233_, v_i_234_);
v___x_240_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_k_238_);
v_h_241_ = lean_uint64_to_usize(v___x_240_);
v___x_242_ = ((size_t)5ULL);
v___x_243_ = lean_unsigned_to_nat(1u);
v___x_244_ = ((size_t)1ULL);
v___x_245_ = lean_usize_sub(v_depth_231_, v___x_244_);
v___x_246_ = lean_usize_mul(v___x_242_, v___x_245_);
v_h_247_ = lean_usize_shift_right(v_h_241_, v___x_246_);
v___x_248_ = lean_nat_add(v_i_234_, v___x_243_);
lean_dec(v_i_234_);
lean_inc(v_v_239_);
lean_inc(v_k_238_);
v___x_249_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_entries_235_, v_h_247_, v_depth_231_, v_k_238_, v_v_239_);
v_i_234_ = v___x_248_;
v_entries_235_ = v___x_249_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_depth_251_, lean_object* v_keys_252_, lean_object* v_vals_253_, lean_object* v_i_254_, lean_object* v_entries_255_){
_start:
{
size_t v_depth_boxed_256_; lean_object* v_res_257_; 
v_depth_boxed_256_ = lean_unbox_usize(v_depth_251_);
lean_dec(v_depth_251_);
v_res_257_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_depth_boxed_256_, v_keys_252_, v_vals_253_, v_i_254_, v_entries_255_);
lean_dec_ref(v_vals_253_);
lean_dec_ref(v_keys_252_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg___boxed(lean_object* v_x_258_, lean_object* v_x_259_, lean_object* v_x_260_, lean_object* v_x_261_, lean_object* v_x_262_){
_start:
{
size_t v_x_5577__boxed_263_; size_t v_x_5578__boxed_264_; lean_object* v_res_265_; 
v_x_5577__boxed_263_ = lean_unbox_usize(v_x_259_);
lean_dec(v_x_259_);
v_x_5578__boxed_264_ = lean_unbox_usize(v_x_260_);
lean_dec(v_x_260_);
v_res_265_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_258_, v_x_5577__boxed_263_, v_x_5578__boxed_264_, v_x_261_, v_x_262_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(lean_object* v_x_266_, lean_object* v_x_267_, lean_object* v_x_268_){
_start:
{
uint64_t v___x_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v___x_272_; 
v___x_269_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_x_267_);
v___x_270_ = lean_uint64_to_usize(v___x_269_);
v___x_271_ = ((size_t)1ULL);
v___x_272_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_266_, v___x_270_, v___x_271_, v_x_267_, v_x_268_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___lam__0(lean_object* v_a_273_, lean_object* v_levelParams_274_, lean_object* v___x_275_, lean_object* v_x_276_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v_a_273_);
lean_ctor_set(v___x_277_, 1, v_levelParams_274_);
v___x_278_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(v_x_276_, v___x_275_, v___x_277_);
return v___x_278_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_mkAuxLemma___lam__2(lean_object* v___x_279_, uint8_t v___x_280_, lean_object* v_x_281_){
_start:
{
if (lean_ptr_tag(v_x_281_) == 4)
{
lean_object* v_declName_282_; uint8_t v___x_283_; 
v_declName_282_ = lean_ctor_get(v_x_281_, 0);
v___x_283_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_282_, v___x_279_);
return v___x_283_;
}
else
{
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___lam__2___boxed(lean_object* v___x_284_, lean_object* v___x_285_, lean_object* v_x_286_){
_start:
{
uint8_t v___x_5755__boxed_287_; uint8_t v_res_288_; lean_object* v_r_289_; 
v___x_5755__boxed_287_ = lean_unbox(v___x_285_);
v_res_288_ = l_Lean_Meta_mkAuxLemma___lam__2(v___x_284_, v___x_5755__boxed_287_, v_x_286_);
lean_dec_ref(v_x_286_);
lean_dec(v___x_284_);
v_r_289_ = lean_box(v_res_288_);
return v_r_289_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(lean_object* v_x_290_, lean_object* v_x_291_){
_start:
{
if (!lean_is_scalar(v_x_290_))
{
if (!lean_is_scalar(v_x_291_))
{
lean_object* v_head_295_; lean_object* v_tail_296_; lean_object* v_head_297_; lean_object* v_tail_298_; uint8_t v___x_299_; 
v_head_295_ = lean_ctor_get(v_x_290_, 0);
v_tail_296_ = lean_ctor_get(v_x_290_, 1);
v_head_297_ = lean_ctor_get(v_x_291_, 0);
v_tail_298_ = lean_ctor_get(v_x_291_, 1);
v___x_299_ = lean_name_eq(v_head_295_, v_head_297_);
if (v___x_299_ == 0)
{
return v___x_299_;
}
else
{
v_x_290_ = v_tail_296_;
v_x_291_ = v_tail_298_;
goto _start;
}
}
else
{
uint8_t v___x_294_; 
v___x_294_ = 0;
return v___x_294_;
}
}
else
{
if (!lean_is_scalar(v_x_291_))
{
uint8_t v___x_293_; 
v___x_293_ = 0;
return v___x_293_;
}
else
{
uint8_t v___x_292_; 
v___x_292_ = 1;
return v___x_292_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6___boxed(lean_object* v_x_301_, lean_object* v_x_302_){
_start:
{
uint8_t v_res_303_; lean_object* v_r_304_; 
v_res_303_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_x_301_, v_x_302_);
lean_dec(v_x_302_);
lean_dec(v_x_301_);
v_r_304_ = lean_box(v_res_303_);
return v_r_304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(lean_object* v_keys_305_, lean_object* v_vals_306_, lean_object* v_k_307_, lean_object* v_miss_308_, size_t v_i_309_){
_start:
{
size_t v___x_310_; uint8_t v___x_311_; 
v___x_310_ = lean_array_size(v_keys_305_);
v___x_311_ = lean_usize_dec_lt(v_i_309_, v___x_310_);
if (v___x_311_ == 0)
{
lean_inc(v_miss_308_);
return v_miss_308_;
}
else
{
lean_object* v_key_312_; uint8_t v___x_313_; 
v_key_312_ = lean_array_uget_borrowed(v_keys_305_, v_i_309_);
v___x_313_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_k_307_, v_key_312_);
if (v___x_313_ == 0)
{
size_t v___x_314_; size_t v___x_315_; 
v___x_314_ = ((size_t)1ULL);
v___x_315_ = lean_usize_add(v_i_309_, v___x_314_);
v_i_309_ = v___x_315_;
goto _start;
}
else
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_array_uget_borrowed(v_vals_306_, v_i_309_);
lean_inc(v___x_317_);
v___x_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg___boxed(lean_object* v_keys_319_, lean_object* v_vals_320_, lean_object* v_k_321_, lean_object* v_miss_322_, lean_object* v_i_323_){
_start:
{
size_t v_i_boxed_324_; lean_object* v_res_325_; 
v_i_boxed_324_ = lean_unbox_usize(v_i_323_);
lean_dec(v_i_323_);
v_res_325_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_keys_319_, v_vals_320_, v_k_321_, v_miss_322_, v_i_boxed_324_);
lean_dec(v_miss_322_);
lean_dec_ref(v_k_321_);
lean_dec_ref(v_vals_320_);
lean_dec_ref(v_keys_319_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(lean_object* v_x_326_, size_t v_x_327_, lean_object* v_x_328_){
_start:
{
if (lean_ptr_tag(v_x_326_) == 0)
{
lean_object* v_es_329_; lean_object* v___x_330_; size_t v___x_331_; size_t v___x_332_; lean_object* v_j_333_; lean_object* v___x_334_; 
v_es_329_ = lean_ctor_get(v_x_326_, 0);
v___x_330_ = lean_box(2);
v___x_331_ = ((size_t)31ULL);
v___x_332_ = lean_usize_land(v_x_327_, v___x_331_);
v_j_333_ = lean_usize_to_nat(v___x_332_);
v___x_334_ = lean_array_get_borrowed(v___x_330_, v_es_329_, v_j_333_);
lean_dec(v_j_333_);
switch(lean_obj_tag(v___x_334_))
{
case 0:
{
lean_object* v_key_335_; lean_object* v_val_336_; uint8_t v___x_337_; 
v_key_335_ = lean_ctor_get(v___x_334_, 0);
v_val_336_ = lean_ctor_get(v___x_334_, 1);
v___x_337_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_328_, v_key_335_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; 
v___x_338_ = lean_box(0);
return v___x_338_;
}
else
{
lean_object* v___x_339_; 
lean_inc(v_val_336_);
v___x_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_339_, 0, v_val_336_);
return v___x_339_;
}
}
case 1:
{
lean_object* v_node_340_; size_t v___x_341_; size_t v___x_342_; 
v_node_340_ = lean_ctor_get(v___x_334_, 0);
v___x_341_ = ((size_t)5ULL);
v___x_342_ = lean_usize_shift_right(v_x_327_, v___x_341_);
v_x_326_ = v_node_340_;
v_x_327_ = v___x_342_;
goto _start;
}
case 2:
{
lean_object* v___x_344_; 
v___x_344_ = lean_box(0);
return v___x_344_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_345_; lean_object* v_vs_346_; lean_object* v___x_347_; size_t v_i_348_; lean_object* v___x_349_; 
v_ks_345_ = lean_ctor_get(v_x_326_, 0);
v_vs_346_ = lean_ctor_get(v_x_326_, 1);
v___x_347_ = lean_box(0);
v_i_348_ = ((size_t)0ULL);
v___x_349_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_ks_345_, v_vs_346_, v_x_328_, v___x_347_, v_i_348_);
return v___x_349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg___boxed(lean_object* v_x_350_, lean_object* v_x_351_, lean_object* v_x_352_){
_start:
{
size_t v_x_5811__boxed_353_; lean_object* v_res_354_; 
v_x_5811__boxed_353_ = lean_unbox_usize(v_x_351_);
lean_dec(v_x_351_);
v_res_354_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_350_, v_x_5811__boxed_353_, v_x_352_);
lean_dec_ref(v_x_352_);
lean_dec_ref(v_x_350_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(lean_object* v_x_355_, lean_object* v_x_356_){
_start:
{
uint64_t v___x_357_; size_t v___x_358_; lean_object* v___x_359_; 
v___x_357_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_x_356_);
v___x_358_ = lean_uint64_to_usize(v___x_357_);
v___x_359_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_355_, v___x_358_, v_x_356_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg___boxed(lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v_x_360_, v_x_361_);
lean_dec_ref(v_x_361_);
lean_dec_ref(v_x_360_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(lean_object* v_msgData_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v___x_369_; lean_object* v_env_370_; uint8_t v___x_371_; lean_object* v_env_372_; lean_object* v___x_373_; lean_object* v_toCold_374_; lean_object* v_mctx_375_; lean_object* v_lctx_376_; lean_object* v_options_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_369_ = lean_st_ref_get(v___y_367_);
v_env_370_ = lean_ctor_get(v___x_369_, 0);
lean_inc_ref(v_env_370_);
lean_dec(v___x_369_);
v___x_371_ = 0;
v_env_372_ = l_Lean_Environment_setRecordingDeps(v_env_370_, v___x_371_);
v___x_373_ = lean_st_ref_get(v___y_365_);
v_toCold_374_ = lean_ctor_get(v___y_366_, 0);
v_mctx_375_ = lean_ctor_get(v___x_373_, 0);
lean_inc_ref(v_mctx_375_);
lean_dec(v___x_373_);
v_lctx_376_ = lean_ctor_get(v___y_364_, 2);
v_options_377_ = lean_ctor_get(v_toCold_374_, 2);
lean_inc_ref(v_options_377_);
lean_inc_ref(v_lctx_376_);
v___x_378_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_378_, 0, v_env_372_);
lean_ctor_set(v___x_378_, 1, v_mctx_375_);
lean_ctor_set(v___x_378_, 2, v_lctx_376_);
lean_ctor_set(v___x_378_, 3, v_options_377_);
v___x_379_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set(v___x_379_, 1, v_msgData_363_);
v___x_380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13___boxed(lean_object* v_msgData_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(v_msgData_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(lean_object* v_msg_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_ref_394_; lean_object* v___x_395_; lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_404_; 
v_ref_394_ = lean_ctor_get(v___y_391_, 2);
v___x_395_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(v_msg_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_);
v_a_396_ = lean_ctor_get(v___x_395_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_395_);
if (v_isSharedCheck_404_ == 0)
{
v___x_398_ = v___x_395_;
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_dec(v___x_395_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_400_; lean_object* v___x_402_; 
lean_inc(v_ref_394_);
v___x_400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_400_, 0, v_ref_394_);
lean_ctor_set(v___x_400_, 1, v_a_396_);
if (v_isShared_399_ == 0)
{
lean_ctor_set_tag(v___x_398_, 1);
lean_ctor_set(v___x_398_, 0, v___x_400_);
v___x_402_ = v___x_398_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v___x_400_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg___boxed(lean_object* v_msg_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v_msg_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
return v_res_411_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__0));
v___x_414_ = l_Lean_stringToMessageData(v___x_413_);
return v___x_414_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__2));
v___x_417_ = l_Lean_stringToMessageData(v___x_416_);
return v___x_417_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__4));
v___x_420_ = l_Lean_stringToMessageData(v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__6));
v___x_423_ = l_Lean_stringToMessageData(v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__8));
v___x_426_ = l_Lean_stringToMessageData(v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(lean_object* v_attrName_427_, lean_object* v_declName_428_, lean_object* v_asyncPrefix_x3f_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v___y_436_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_429_))
{
lean_object* v_val_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v_val_450_ = lean_ctor_get(v_asyncPrefix_x3f_429_, 0);
lean_inc(v_val_450_);
lean_dec_ref_known(v_asyncPrefix_x3f_429_, 1);
v___x_451_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7);
v___x_452_ = l_Lean_MessageData_ofName(v_val_450_);
v___x_453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_451_);
lean_ctor_set(v___x_453_, 1, v___x_452_);
v___x_454_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9);
v___x_455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_453_);
lean_ctor_set(v___x_455_, 1, v___x_454_);
v___y_436_ = v___x_455_;
goto v___jp_435_;
}
else
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_MessageData_nil;
v___y_436_ = v___x_449_;
goto v___jp_435_;
}
v___jp_435_:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_437_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1);
v___x_438_ = l_Lean_MessageData_ofName(v_attrName_427_);
v___x_439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3);
v___x_441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_439_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = 0;
v___x_443_ = l_Lean_MessageData_ofConstName(v_declName_428_, v___x_442_);
v___x_444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_441_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
v___x_445_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5);
v___x_446_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_444_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
v___x_447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
lean_ctor_set(v___x_447_, 1, v___y_436_);
v___x_448_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v___x_447_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
return v___x_448_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___boxed(lean_object* v_attrName_456_, lean_object* v_declName_457_, lean_object* v_asyncPrefix_x3f_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_attrName_456_, v_declName_457_, v_asyncPrefix_x3f_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_);
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
return v_res_464_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__0));
v___x_467_ = l_Lean_stringToMessageData(v___x_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(lean_object* v_attrName_468_, lean_object* v_declName_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; uint8_t v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_475_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1);
v___x_476_ = l_Lean_MessageData_ofName(v_attrName_468_);
v___x_477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_475_);
lean_ctor_set(v___x_477_, 1, v___x_476_);
v___x_478_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3);
v___x_479_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_477_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
v___x_480_ = 0;
v___x_481_ = l_Lean_MessageData_ofConstName(v_declName_469_, v___x_480_);
v___x_482_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_479_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1);
v___x_484_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_482_);
lean_ctor_set(v___x_484_, 1, v___x_483_);
v___x_485_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v___x_484_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___boxed(lean_object* v_attrName_486_, lean_object* v_declName_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_attrName_486_, v_declName_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0(lean_object* v_addEntryFn_494_, lean_object* v_decl_495_, lean_object* v_s_496_){
_start:
{
lean_object* v_importedEntries_497_; lean_object* v_state_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_506_; 
v_importedEntries_497_ = lean_ctor_get(v_s_496_, 0);
v_state_498_ = lean_ctor_get(v_s_496_, 1);
v_isSharedCheck_506_ = !lean_is_exclusive(v_s_496_);
if (v_isSharedCheck_506_ == 0)
{
v___x_500_ = v_s_496_;
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_state_498_);
lean_inc(v_importedEntries_497_);
lean_dec(v_s_496_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v_state_502_; lean_object* v___x_504_; 
v_state_502_ = lean_apply_2(v_addEntryFn_494_, v_state_498_, v_decl_495_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 1, v_state_502_);
v___x_504_ = v___x_500_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_importedEntries_497_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_state_502_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg(){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___boxed(lean_object* v___dummy_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
return v_res_512_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0(void){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
return v___x_514_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1(void){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_515_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
return v___x_516_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2(void){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
return v___x_517_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3(void){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
return v___x_519_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4(void){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_520_ = lean_unsigned_to_nat(0u);
v___x_521_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_522_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
lean_ctor_set(v___x_522_, 2, v___x_520_);
return v___x_522_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
return v___x_524_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6(void){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_525_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
v___x_526_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5);
v___x_527_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4);
v___x_528_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3);
v___x_529_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_530_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
v___x_531_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
lean_ctor_set(v___x_531_, 1, v___x_529_);
lean_ctor_set(v___x_531_, 2, v___x_528_);
lean_ctor_set(v___x_531_, 3, v___x_529_);
lean_ctor_set(v___x_531_, 4, v___x_529_);
lean_ctor_set(v___x_531_, 5, v___x_529_);
lean_ctor_set(v___x_531_, 6, v___x_527_);
lean_ctor_set(v___x_531_, 7, v___x_526_);
lean_ctor_set(v___x_531_, 8, v___x_525_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(lean_object* v_attr_532_, lean_object* v_decl_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___x_594_; lean_object* v_env_595_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___x_610_; 
v___x_594_ = lean_st_ref_get(v___y_537_);
v_env_595_ = lean_ctor_get(v___x_594_, 0);
lean_inc_ref(v_env_595_);
lean_dec(v___x_594_);
v___x_610_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_595_, v_decl_533_);
if (!lean_is_scalar(v___x_610_))
{
lean_object* v_attr_611_; lean_object* v_toAttributeImplCore_612_; lean_object* v_name_613_; lean_object* v___x_614_; 
lean_dec_ref_known(v___x_610_, 1);
lean_dec_ref(v_env_595_);
v_attr_611_ = lean_ctor_get(v_attr_532_, 0);
lean_inc_ref(v_attr_611_);
lean_dec_ref(v_attr_532_);
v_toAttributeImplCore_612_ = lean_ctor_get(v_attr_611_, 0);
lean_inc_ref(v_toAttributeImplCore_612_);
lean_dec_ref(v_attr_611_);
v_name_613_ = lean_ctor_get(v_toAttributeImplCore_612_, 1);
lean_inc(v_name_613_);
lean_dec_ref(v_toAttributeImplCore_612_);
v___x_614_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_name_613_, v_decl_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
return v___x_614_;
}
else
{
v___y_597_ = v___y_534_;
v___y_598_ = v___y_535_;
v___y_599_ = v___y_536_;
v___y_600_ = v___y_537_;
goto v___jp_596_;
}
v___jp_539_:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v_mctx_555_; lean_object* v_zetaDeltaFVarIds_556_; lean_object* v_postponed_557_; lean_object* v_diag_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_569_; 
v___x_551_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_552_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_552_, 0, v___y_550_);
lean_ctor_set(v___x_552_, 1, v___y_549_);
lean_ctor_set(v___x_552_, 2, v___y_542_);
lean_ctor_set(v___x_552_, 3, v___y_548_);
lean_ctor_set(v___x_552_, 4, v___y_543_);
lean_ctor_set(v___x_552_, 5, v___x_551_);
lean_ctor_set(v___x_552_, 6, v___y_545_);
lean_ctor_set(v___x_552_, 7, v___y_541_);
lean_ctor_set(v___x_552_, 8, v___y_547_);
lean_ctor_set(v___x_552_, 9, v___y_544_);
v___x_553_ = lean_st_ref_put(v___y_546_, v___x_552_);
v___x_554_ = lean_st_ref_take(v___y_540_);
v_mctx_555_ = lean_ctor_get(v___x_554_, 0);
v_zetaDeltaFVarIds_556_ = lean_ctor_get(v___x_554_, 2);
v_postponed_557_ = lean_ctor_get(v___x_554_, 3);
v_diag_558_ = lean_ctor_get(v___x_554_, 4);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_554_);
if (v_isSharedCheck_569_ == 0)
{
lean_object* v_unused_570_; 
v_unused_570_ = lean_ctor_get(v___x_554_, 1);
lean_dec(v_unused_570_);
v___x_560_ = v___x_554_;
v_isShared_561_ = v_isSharedCheck_569_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_diag_558_);
lean_inc(v_postponed_557_);
lean_inc(v_zetaDeltaFVarIds_556_);
lean_inc(v_mctx_555_);
lean_dec(v___x_554_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_569_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_565_; 
v___x_562_ = lean_box(0);
v___x_563_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 1, v___x_563_);
v___x_565_ = v___x_560_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_mctx_555_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_563_);
lean_ctor_set(v_reuseFailAlloc_568_, 2, v_zetaDeltaFVarIds_556_);
lean_ctor_set(v_reuseFailAlloc_568_, 3, v_postponed_557_);
lean_ctor_set(v_reuseFailAlloc_568_, 4, v_diag_558_);
v___x_565_ = v_reuseFailAlloc_568_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_566_ = lean_st_ref_put(v___y_540_, v___x_565_);
v___x_567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_567_, 0, v___x_562_);
return v___x_567_;
}
}
}
v___jp_571_:
{
lean_object* v___x_574_; lean_object* v_ext_575_; lean_object* v_toEnvExtension_576_; lean_object* v_env_577_; lean_object* v_nextMacroScope_578_; lean_object* v_ngen_579_; lean_object* v_auxDeclNGen_580_; lean_object* v_traceState_581_; lean_object* v_recordedDeps_582_; lean_object* v_messages_583_; lean_object* v_infoState_584_; lean_object* v_snapshotTasks_585_; lean_object* v_addEntryFn_586_; lean_object* v_asyncMode_587_; uint8_t v_logWrites_588_; lean_object* v___f_589_; uint8_t v___x_590_; 
v___x_574_ = lean_st_ref_take(v___y_573_);
v_ext_575_ = lean_ctor_get(v_attr_532_, 1);
lean_inc_ref(v_ext_575_);
lean_dec_ref(v_attr_532_);
v_toEnvExtension_576_ = lean_ctor_get(v_ext_575_, 0);
lean_inc_ref(v_toEnvExtension_576_);
v_env_577_ = lean_ctor_get(v___x_574_, 0);
lean_inc_ref(v_env_577_);
v_nextMacroScope_578_ = lean_ctor_get(v___x_574_, 1);
lean_inc(v_nextMacroScope_578_);
v_ngen_579_ = lean_ctor_get(v___x_574_, 2);
lean_inc_ref(v_ngen_579_);
v_auxDeclNGen_580_ = lean_ctor_get(v___x_574_, 3);
lean_inc_ref(v_auxDeclNGen_580_);
v_traceState_581_ = lean_ctor_get(v___x_574_, 4);
lean_inc_ref(v_traceState_581_);
v_recordedDeps_582_ = lean_ctor_get(v___x_574_, 6);
lean_inc_ref(v_recordedDeps_582_);
v_messages_583_ = lean_ctor_get(v___x_574_, 7);
lean_inc_ref(v_messages_583_);
v_infoState_584_ = lean_ctor_get(v___x_574_, 8);
lean_inc_ref(v_infoState_584_);
v_snapshotTasks_585_ = lean_ctor_get(v___x_574_, 9);
lean_inc_ref(v_snapshotTasks_585_);
lean_dec(v___x_574_);
v_addEntryFn_586_ = lean_ctor_get(v_ext_575_, 3);
lean_inc(v_addEntryFn_586_);
lean_dec_ref(v_ext_575_);
v_asyncMode_587_ = lean_ctor_get(v_toEnvExtension_576_, 2);
lean_inc(v_asyncMode_587_);
v_logWrites_588_ = lean_ctor_get_uint8(v_toEnvExtension_576_, sizeof(void*)*6);
lean_inc(v_decl_533_);
v___f_589_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_589_, 0, v_addEntryFn_586_);
lean_closure_set(v___f_589_, 1, v_decl_533_);
v___x_590_ = 1;
if (v_logWrites_588_ == 0)
{
lean_object* v___x_591_; 
v___x_591_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_576_, v_env_577_, v___f_589_, v_asyncMode_587_, v_decl_533_, v___x_590_);
lean_dec(v_asyncMode_587_);
v___y_540_ = v___y_572_;
v___y_541_ = v_messages_583_;
v___y_542_ = v_ngen_579_;
v___y_543_ = v_traceState_581_;
v___y_544_ = v_snapshotTasks_585_;
v___y_545_ = v_recordedDeps_582_;
v___y_546_ = v___y_573_;
v___y_547_ = v_infoState_584_;
v___y_548_ = v_auxDeclNGen_580_;
v___y_549_ = v_nextMacroScope_578_;
v___y_550_ = v___x_591_;
goto v___jp_539_;
}
else
{
lean_object* v___x_592_; lean_object* v___x_593_; 
lean_inc_ref(v_toEnvExtension_576_);
v___x_592_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_576_, v_env_577_);
lean_dec_ref(v_env_577_);
v___x_593_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_576_, v___x_592_, v___f_589_, v_asyncMode_587_, v_decl_533_, v___x_590_);
lean_dec(v_asyncMode_587_);
v___y_540_ = v___y_572_;
v___y_541_ = v_messages_583_;
v___y_542_ = v_ngen_579_;
v___y_543_ = v_traceState_581_;
v___y_544_ = v_snapshotTasks_585_;
v___y_545_ = v_recordedDeps_582_;
v___y_546_ = v___y_573_;
v___y_547_ = v_infoState_584_;
v___y_548_ = v_auxDeclNGen_580_;
v___y_549_ = v_nextMacroScope_578_;
v___y_550_ = v___x_593_;
goto v___jp_539_;
}
}
v___jp_596_:
{
lean_object* v_ext_601_; lean_object* v_toEnvExtension_602_; lean_object* v_attr_603_; lean_object* v_asyncMode_604_; uint8_t v___x_605_; 
v_ext_601_ = lean_ctor_get(v_attr_532_, 1);
v_toEnvExtension_602_ = lean_ctor_get(v_ext_601_, 0);
v_attr_603_ = lean_ctor_get(v_attr_532_, 0);
v_asyncMode_604_ = lean_ctor_get(v_toEnvExtension_602_, 2);
lean_inc(v_decl_533_);
lean_inc_ref(v_env_595_);
v___x_605_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_595_, v_decl_533_, v_asyncMode_604_);
if (v___x_605_ == 0)
{
lean_object* v_toAttributeImplCore_606_; lean_object* v_name_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
lean_inc_ref(v_attr_603_);
lean_dec_ref(v_attr_532_);
v_toAttributeImplCore_606_ = lean_ctor_get(v_attr_603_, 0);
lean_inc_ref(v_toAttributeImplCore_606_);
lean_dec_ref(v_attr_603_);
v_name_607_ = lean_ctor_get(v_toAttributeImplCore_606_, 1);
lean_inc(v_name_607_);
lean_dec_ref(v_toAttributeImplCore_606_);
v___x_608_ = l_Lean_Environment_asyncPrefix_x3f(v_env_595_);
v___x_609_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_name_607_, v_decl_533_, v___x_608_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
return v___x_609_;
}
else
{
lean_dec_ref(v_env_595_);
v___y_572_ = v___y_598_;
v___y_573_ = v___y_600_;
goto v___jp_571_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___boxed(lean_object* v_attr_615_, lean_object* v_decl_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v_attr_615_, v_decl_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma(lean_object* v_levelParams_626_, lean_object* v_type_627_, lean_object* v_value_628_, lean_object* v_kind_x3f_629_, uint8_t v_cache_630_, uint8_t v_inferRfl_631_, uint8_t v_forceExpose_632_, uint8_t v_defeq_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_nextMacroScope_640_; lean_object* v_ngen_641_; lean_object* v_auxDeclNGen_642_; lean_object* v_traceState_643_; lean_object* v_recordedDeps_644_; lean_object* v_messages_645_; lean_object* v_infoState_646_; lean_object* v_snapshotTasks_647_; lean_object* v___y_648_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v_nextMacroScope_672_; lean_object* v_ngen_673_; lean_object* v_auxDeclNGen_674_; lean_object* v_traceState_675_; lean_object* v_recordedDeps_676_; lean_object* v_messages_677_; lean_object* v_infoState_678_; lean_object* v_snapshotTasks_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v_env_706_; lean_object* v___x_707_; lean_object* v_asyncMode_708_; uint8_t v_logWrites_709_; uint8_t v_isExporting_710_; lean_object* v___x_711_; uint8_t v___y_713_; uint8_t v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; uint8_t v___y_743_; uint8_t v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; uint8_t v___y_761_; uint8_t v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; uint8_t v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_798_; uint8_t v___y_799_; lean_object* v___y_800_; uint8_t v___y_819_; uint8_t v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; uint8_t v___y_849_; uint8_t v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_867_; lean_object* v___y_868_; uint8_t v___y_869_; uint8_t v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_896_; lean_object* v___y_897_; uint8_t v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_912_; uint8_t v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_918_; uint8_t v___x_936_; lean_object* v___x_937_; lean_object* v___y_939_; uint8_t v___y_940_; lean_object* v___y_941_; uint8_t v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_961_; uint8_t v___y_962_; uint8_t v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; uint8_t v___y_979_; lean_object* v___y_980_; uint8_t v___y_981_; uint8_t v___y_985_; 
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
v___x_936_ = 0;
v___x_937_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_703_, v___x_707_, v_env_706_, v_asyncMode_708_, v___x_711_, v___x_936_);
if (v_isExporting_710_ == 0)
{
uint8_t v___x_994_; 
v___x_994_ = 1;
v___y_985_ = v___x_994_;
goto v___jp_984_;
}
else
{
v___y_985_ = v___x_936_;
goto v___jp_984_;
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
lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_666_ = lean_st_ref_put(v___y_648_, v___x_665_);
v___x_667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_667_, 0, v___y_650_);
return v___x_667_;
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
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = lean_st_ref_put(v___y_681_, v___x_697_);
v___x_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_699_, 0, v___y_680_);
return v___x_699_;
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
lean_object* v___x_741_; 
lean_dec_ref(v___y_715_);
v___x_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_741_, 0, v___y_716_);
return v___x_741_;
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
lean_object* v___x_751_; 
lean_inc(v___y_746_);
v___x_751_ = l_Lean_inferDefEqAttr(v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
if (lean_ptr_tag(v___x_751_) == 0)
{
lean_dec_ref_known(v___x_751_, 1);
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
lean_object* v_a_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_759_; 
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
v_a_752_ = lean_ctor_get(v___x_751_, 0);
v_isSharedCheck_759_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_759_ == 0)
{
v___x_754_ = v___x_751_;
v_isShared_755_ = v_isSharedCheck_759_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_a_752_);
lean_dec(v___x_751_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_759_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_757_; 
if (v_isShared_755_ == 0)
{
v___x_757_ = v___x_754_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_a_752_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
}
}
}
v___jp_760_:
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_addDecl(v___y_765_, v_forceExpose_632_, v_a_636_, v_a_637_);
if (lean_ptr_tag(v___x_766_) == 0)
{
lean_dec_ref_known(v___x_766_, 1);
if (v_defeq_633_ == 0)
{
v___y_743_ = v___y_761_;
v___y_744_ = v___y_762_;
v___y_745_ = v___y_763_;
v___y_746_ = v___y_764_;
v___y_747_ = v_a_634_;
v___y_748_ = v_a_635_;
v___y_749_ = v_a_636_;
v___y_750_ = v_a_637_;
goto v___jp_742_;
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_767_ = l_Lean_defeqAttr;
lean_inc(v___y_764_);
v___x_768_ = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v___x_767_, v___y_764_, v_a_634_, v_a_635_, v_a_636_, v_a_637_);
if (lean_ptr_tag(v___x_768_) == 0)
{
lean_dec_ref_known(v___x_768_, 1);
v___y_743_ = v___y_761_;
v___y_744_ = v___y_762_;
v___y_745_ = v___y_763_;
v___y_746_ = v___y_764_;
v___y_747_ = v_a_634_;
v___y_748_ = v_a_635_;
v___y_749_ = v_a_636_;
v___y_750_ = v_a_637_;
goto v___jp_742_;
}
else
{
lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_776_; 
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
v_a_769_ = lean_ctor_get(v___x_768_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_768_);
if (v_isSharedCheck_776_ == 0)
{
v___x_771_ = v___x_768_;
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_dec(v___x_768_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_774_; 
if (v_isShared_772_ == 0)
{
v___x_774_ = v___x_771_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_a_769_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
}
else
{
lean_object* v_a_777_; lean_object* v___x_779_; uint8_t v_isShared_780_; uint8_t v_isSharedCheck_784_; 
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
v_a_777_ = lean_ctor_get(v___x_766_, 0);
v_isSharedCheck_784_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_784_ == 0)
{
v___x_779_ = v___x_766_;
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
else
{
lean_inc(v_a_777_);
lean_dec(v___x_766_);
v___x_779_ = lean_box(0);
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
v_resetjp_778_:
{
lean_object* v___x_782_; 
if (v_isShared_780_ == 0)
{
v___x_782_ = v___x_779_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_a_777_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
v___jp_785_:
{
uint8_t v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_789_ = 1;
lean_inc_n(v___y_788_, 2);
v___x_790_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_790_, 0, v___y_788_);
lean_ctor_set(v___x_790_, 1, v_levelParams_626_);
lean_ctor_set(v___x_790_, 2, v_type_627_);
v___x_791_ = lean_box(0);
v___x_792_ = 0;
v___x_793_ = lean_box(0);
v___x_794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_794_, 0, v___y_788_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
v___x_795_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_795_, 0, v___x_790_);
lean_ctor_set(v___x_795_, 1, v_value_628_);
lean_ctor_set(v___x_795_, 2, v___x_791_);
lean_ctor_set(v___x_795_, 3, v___x_794_);
lean_ctor_set_uint8(v___x_795_, sizeof(void*)*4, v___x_792_);
v___x_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
v___y_761_ = v___x_789_;
v___y_762_ = v___y_786_;
v___y_763_ = v___y_787_;
v___y_764_ = v___y_788_;
v___y_765_ = v___x_796_;
goto v___jp_760_;
}
v___jp_797_:
{
lean_object* v___x_801_; lean_object* v_a_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_817_; 
v___x_801_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v___y_800_, v_a_637_);
v_a_802_ = lean_ctor_get(v___x_801_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_801_);
if (v_isSharedCheck_817_ == 0)
{
v___x_804_ = v___x_801_;
v_isShared_805_ = v_isSharedCheck_817_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_a_802_);
lean_dec(v___x_801_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_817_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___f_806_; uint8_t v___x_807_; 
lean_inc(v_levelParams_626_);
lean_inc(v_a_802_);
v___f_806_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__0), 4, 3);
lean_closure_set(v___f_806_, 0, v_a_802_);
lean_closure_set(v___f_806_, 1, v_levelParams_626_);
lean_closure_set(v___f_806_, 2, v___y_798_);
lean_inc_ref(v_env_706_);
v___x_807_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_type_627_);
if (v___x_807_ == 0)
{
uint8_t v___x_808_; 
v___x_808_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_value_628_);
if (v___x_808_ == 0)
{
uint8_t v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_815_; 
v___x_809_ = 1;
lean_inc_n(v_a_802_, 2);
v___x_810_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_810_, 0, v_a_802_);
lean_ctor_set(v___x_810_, 1, v_levelParams_626_);
lean_ctor_set(v___x_810_, 2, v_type_627_);
v___x_811_ = lean_box(0);
v___x_812_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_812_, 0, v_a_802_);
lean_ctor_set(v___x_812_, 1, v___x_811_);
v___x_813_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_813_, 0, v___x_810_);
lean_ctor_set(v___x_813_, 1, v_value_628_);
lean_ctor_set(v___x_813_, 2, v___x_812_);
if (v_isShared_805_ == 0)
{
lean_ctor_set_tag(v___x_804_, 2);
lean_ctor_set(v___x_804_, 0, v___x_813_);
v___x_815_ = v___x_804_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v___x_813_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
v___y_761_ = v___x_809_;
v___y_762_ = v___y_799_;
v___y_763_ = v___f_806_;
v___y_764_ = v_a_802_;
v___y_765_ = v___x_815_;
goto v___jp_760_;
}
}
else
{
lean_del_object(v___x_804_);
v___y_786_ = v___y_799_;
v___y_787_ = v___f_806_;
v___y_788_ = v_a_802_;
goto v___jp_785_;
}
}
else
{
lean_del_object(v___x_804_);
lean_dec_ref(v_env_706_);
v___y_786_ = v___y_799_;
v___y_787_ = v___f_806_;
v___y_788_ = v_a_802_;
goto v___jp_785_;
}
}
}
v___jp_818_:
{
if (v___y_820_ == 0)
{
lean_object* v___x_825_; 
v___x_825_ = lean_st_ref_take(v___y_824_);
if (v_logWrites_709_ == 0)
{
lean_object* v_env_826_; lean_object* v_nextMacroScope_827_; lean_object* v_ngen_828_; lean_object* v_auxDeclNGen_829_; lean_object* v_traceState_830_; lean_object* v_recordedDeps_831_; lean_object* v_messages_832_; lean_object* v_infoState_833_; lean_object* v_snapshotTasks_834_; lean_object* v___x_835_; 
v_env_826_ = lean_ctor_get(v___x_825_, 0);
lean_inc_ref(v_env_826_);
v_nextMacroScope_827_ = lean_ctor_get(v___x_825_, 1);
lean_inc(v_nextMacroScope_827_);
v_ngen_828_ = lean_ctor_get(v___x_825_, 2);
lean_inc_ref(v_ngen_828_);
v_auxDeclNGen_829_ = lean_ctor_get(v___x_825_, 3);
lean_inc_ref(v_auxDeclNGen_829_);
v_traceState_830_ = lean_ctor_get(v___x_825_, 4);
lean_inc_ref(v_traceState_830_);
v_recordedDeps_831_ = lean_ctor_get(v___x_825_, 6);
lean_inc_ref(v_recordedDeps_831_);
v_messages_832_ = lean_ctor_get(v___x_825_, 7);
lean_inc_ref(v_messages_832_);
v_infoState_833_ = lean_ctor_get(v___x_825_, 8);
lean_inc_ref(v_infoState_833_);
v_snapshotTasks_834_ = lean_ctor_get(v___x_825_, 9);
lean_inc_ref(v_snapshotTasks_834_);
lean_dec(v___x_825_);
v___x_835_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_707_, v_env_826_, v___y_822_, v_asyncMode_708_, v___x_711_, v___y_819_);
v_nextMacroScope_672_ = v_nextMacroScope_827_;
v_ngen_673_ = v_ngen_828_;
v_auxDeclNGen_674_ = v_auxDeclNGen_829_;
v_traceState_675_ = v_traceState_830_;
v_recordedDeps_676_ = v_recordedDeps_831_;
v_messages_677_ = v_messages_832_;
v_infoState_678_ = v_infoState_833_;
v_snapshotTasks_679_ = v_snapshotTasks_834_;
v___y_680_ = v___y_821_;
v___y_681_ = v___y_823_;
v___y_682_ = v___y_824_;
v___y_683_ = v___x_835_;
goto v___jp_671_;
}
else
{
lean_object* v_env_836_; lean_object* v_nextMacroScope_837_; lean_object* v_ngen_838_; lean_object* v_auxDeclNGen_839_; lean_object* v_traceState_840_; lean_object* v_recordedDeps_841_; lean_object* v_messages_842_; lean_object* v_infoState_843_; lean_object* v_snapshotTasks_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v_env_836_ = lean_ctor_get(v___x_825_, 0);
lean_inc_ref(v_env_836_);
v_nextMacroScope_837_ = lean_ctor_get(v___x_825_, 1);
lean_inc(v_nextMacroScope_837_);
v_ngen_838_ = lean_ctor_get(v___x_825_, 2);
lean_inc_ref(v_ngen_838_);
v_auxDeclNGen_839_ = lean_ctor_get(v___x_825_, 3);
lean_inc_ref(v_auxDeclNGen_839_);
v_traceState_840_ = lean_ctor_get(v___x_825_, 4);
lean_inc_ref(v_traceState_840_);
v_recordedDeps_841_ = lean_ctor_get(v___x_825_, 6);
lean_inc_ref(v_recordedDeps_841_);
v_messages_842_ = lean_ctor_get(v___x_825_, 7);
lean_inc_ref(v_messages_842_);
v_infoState_843_ = lean_ctor_get(v___x_825_, 8);
lean_inc_ref(v_infoState_843_);
v_snapshotTasks_844_ = lean_ctor_get(v___x_825_, 9);
lean_inc_ref(v_snapshotTasks_844_);
lean_dec(v___x_825_);
v___x_845_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_707_, v_env_836_);
lean_dec_ref(v_env_836_);
v___x_846_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_707_, v___x_845_, v___y_822_, v_asyncMode_708_, v___x_711_, v___y_819_);
v_nextMacroScope_672_ = v_nextMacroScope_837_;
v_ngen_673_ = v_ngen_838_;
v_auxDeclNGen_674_ = v_auxDeclNGen_839_;
v_traceState_675_ = v_traceState_840_;
v_recordedDeps_676_ = v_recordedDeps_841_;
v_messages_677_ = v_messages_842_;
v_infoState_678_ = v_infoState_843_;
v_snapshotTasks_679_ = v_snapshotTasks_844_;
v___y_680_ = v___y_821_;
v___y_681_ = v___y_823_;
v___y_682_ = v___y_824_;
v___y_683_ = v___x_846_;
goto v___jp_671_;
}
}
else
{
lean_object* v___x_847_; 
lean_dec_ref(v___y_822_);
v___x_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_847_, 0, v___y_821_);
return v___x_847_;
}
}
v___jp_848_:
{
if (v_inferRfl_631_ == 0)
{
v___y_819_ = v___y_850_;
v___y_820_ = v___y_849_;
v___y_821_ = v___y_851_;
v___y_822_ = v___y_852_;
v___y_823_ = v___y_854_;
v___y_824_ = v___y_856_;
goto v___jp_818_;
}
else
{
lean_object* v___x_857_; 
lean_inc(v___y_851_);
v___x_857_ = l_Lean_inferDefEqAttr(v___y_851_, v___y_853_, v___y_854_, v___y_855_, v___y_856_);
if (lean_ptr_tag(v___x_857_) == 0)
{
lean_dec_ref_known(v___x_857_, 1);
v___y_819_ = v___y_850_;
v___y_820_ = v___y_849_;
v___y_821_ = v___y_851_;
v___y_822_ = v___y_852_;
v___y_823_ = v___y_854_;
v___y_824_ = v___y_856_;
goto v___jp_818_;
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
lean_dec_ref(v___y_852_);
lean_dec(v___y_851_);
v_a_858_ = lean_ctor_get(v___x_857_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_857_);
if (v_isSharedCheck_865_ == 0)
{
v___x_860_ = v___x_857_;
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_857_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
}
v___jp_866_:
{
lean_object* v___x_876_; 
v___x_876_ = l_Lean_addDecl(v___y_875_, v_forceExpose_632_, v___y_868_, v___y_867_);
if (lean_ptr_tag(v___x_876_) == 0)
{
lean_dec_ref_known(v___x_876_, 1);
if (v_defeq_633_ == 0)
{
v___y_849_ = v___y_870_;
v___y_850_ = v___y_869_;
v___y_851_ = v___y_871_;
v___y_852_ = v___y_874_;
v___y_853_ = v___y_872_;
v___y_854_ = v___y_873_;
v___y_855_ = v___y_868_;
v___y_856_ = v___y_867_;
goto v___jp_848_;
}
else
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = l_Lean_defeqAttr;
lean_inc(v___y_871_);
v___x_878_ = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v___x_877_, v___y_871_, v___y_872_, v___y_873_, v___y_868_, v___y_867_);
if (lean_ptr_tag(v___x_878_) == 0)
{
lean_dec_ref_known(v___x_878_, 1);
v___y_849_ = v___y_870_;
v___y_850_ = v___y_869_;
v___y_851_ = v___y_871_;
v___y_852_ = v___y_874_;
v___y_853_ = v___y_872_;
v___y_854_ = v___y_873_;
v___y_855_ = v___y_868_;
v___y_856_ = v___y_867_;
goto v___jp_848_;
}
else
{
lean_object* v_a_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_886_; 
lean_dec_ref(v___y_874_);
lean_dec(v___y_871_);
v_a_879_ = lean_ctor_get(v___x_878_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_886_ == 0)
{
v___x_881_ = v___x_878_;
v_isShared_882_ = v_isSharedCheck_886_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_a_879_);
lean_dec(v___x_878_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_886_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_884_; 
if (v_isShared_882_ == 0)
{
v___x_884_ = v___x_881_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_a_879_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
}
}
}
else
{
lean_object* v_a_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_894_; 
lean_dec_ref(v___y_874_);
lean_dec(v___y_871_);
v_a_887_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_894_ == 0)
{
v___x_889_ = v___x_876_;
v_isShared_890_ = v_isSharedCheck_894_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_a_887_);
lean_dec(v___x_876_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_894_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v___x_892_; 
if (v_isShared_890_ == 0)
{
v___x_892_ = v___x_889_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v_a_887_);
v___x_892_ = v_reuseFailAlloc_893_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
return v___x_892_;
}
}
}
}
v___jp_895_:
{
uint8_t v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_903_ = 1;
lean_inc_n(v___y_900_, 2);
v___x_904_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_904_, 0, v___y_900_);
lean_ctor_set(v___x_904_, 1, v_levelParams_626_);
lean_ctor_set(v___x_904_, 2, v_type_627_);
v___x_905_ = lean_box(0);
v___x_906_ = 0;
v___x_907_ = lean_box(0);
v___x_908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_908_, 0, v___y_900_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_909_, 0, v___x_904_);
lean_ctor_set(v___x_909_, 1, v_value_628_);
lean_ctor_set(v___x_909_, 2, v___x_905_);
lean_ctor_set(v___x_909_, 3, v___x_908_);
lean_ctor_set_uint8(v___x_909_, sizeof(void*)*4, v___x_906_);
v___x_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
v___y_867_ = v___y_896_;
v___y_868_ = v___y_897_;
v___y_869_ = v___x_903_;
v___y_870_ = v___y_898_;
v___y_871_ = v___y_900_;
v___y_872_ = v___y_899_;
v___y_873_ = v___y_901_;
v___y_874_ = v___y_902_;
v___y_875_ = v___x_910_;
goto v___jp_866_;
}
v___jp_911_:
{
lean_object* v___x_919_; lean_object* v_a_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_935_; 
v___x_919_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v___y_914_, v___y_918_);
v_a_920_ = lean_ctor_get(v___x_919_, 0);
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_935_ == 0)
{
v___x_922_ = v___x_919_;
v_isShared_923_ = v_isSharedCheck_935_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_a_920_);
lean_dec(v___x_919_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_935_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___f_924_; uint8_t v___x_925_; 
lean_inc(v_levelParams_626_);
lean_inc(v_a_920_);
v___f_924_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__0), 4, 3);
lean_closure_set(v___f_924_, 0, v_a_920_);
lean_closure_set(v___f_924_, 1, v_levelParams_626_);
lean_closure_set(v___f_924_, 2, v___y_912_);
lean_inc_ref(v_env_706_);
v___x_925_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_type_627_);
if (v___x_925_ == 0)
{
uint8_t v___x_926_; 
v___x_926_ = l_Lean_Environment_hasUnsafe(v_env_706_, v_value_628_);
if (v___x_926_ == 0)
{
uint8_t v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_933_; 
v___x_927_ = 1;
lean_inc_n(v_a_920_, 2);
v___x_928_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_928_, 0, v_a_920_);
lean_ctor_set(v___x_928_, 1, v_levelParams_626_);
lean_ctor_set(v___x_928_, 2, v_type_627_);
v___x_929_ = lean_box(0);
v___x_930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_930_, 0, v_a_920_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v___x_931_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_931_, 0, v___x_928_);
lean_ctor_set(v___x_931_, 1, v_value_628_);
lean_ctor_set(v___x_931_, 2, v___x_930_);
if (v_isShared_923_ == 0)
{
lean_ctor_set_tag(v___x_922_, 2);
lean_ctor_set(v___x_922_, 0, v___x_931_);
v___x_933_ = v___x_922_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_931_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
v___y_867_ = v___y_918_;
v___y_868_ = v___y_917_;
v___y_869_ = v___x_927_;
v___y_870_ = v___y_913_;
v___y_871_ = v_a_920_;
v___y_872_ = v___y_915_;
v___y_873_ = v___y_916_;
v___y_874_ = v___f_924_;
v___y_875_ = v___x_933_;
goto v___jp_866_;
}
}
else
{
lean_del_object(v___x_922_);
v___y_896_ = v___y_918_;
v___y_897_ = v___y_917_;
v___y_898_ = v___y_913_;
v___y_899_ = v___y_915_;
v___y_900_ = v_a_920_;
v___y_901_ = v___y_916_;
v___y_902_ = v___f_924_;
goto v___jp_895_;
}
}
else
{
lean_del_object(v___x_922_);
lean_dec_ref(v_env_706_);
v___y_896_ = v___y_918_;
v___y_897_ = v___y_917_;
v___y_898_ = v___y_913_;
v___y_899_ = v___y_915_;
v___y_900_ = v_a_920_;
v___y_901_ = v___y_916_;
v___y_902_ = v___f_924_;
goto v___jp_895_;
}
}
}
v___jp_938_:
{
if (v___y_942_ == 0)
{
lean_dec(v___x_937_);
v___y_912_ = v___y_939_;
v___y_913_ = v___y_940_;
v___y_914_ = v___y_941_;
v___y_915_ = v___y_943_;
v___y_916_ = v___y_944_;
v___y_917_ = v___y_945_;
v___y_918_ = v___y_946_;
goto v___jp_911_;
}
else
{
lean_object* v___x_947_; lean_object* v___x_948_; 
lean_inc_ref(v_type_627_);
v___x_947_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_947_, 0, v_type_627_);
lean_ctor_set_uint8(v___x_947_, sizeof(void*)*1, v___x_936_);
lean_ctor_set_uint8(v___x_947_, sizeof(void*)*1 + 1, v_defeq_633_);
v___x_948_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v___x_937_, v___x_947_);
lean_dec_ref_known(v___x_947_, 1);
lean_dec(v___x_937_);
if (lean_obj_tag(v___x_948_) == 1)
{
lean_object* v_val_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_959_; 
v_val_949_ = lean_ctor_get(v___x_948_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_948_);
if (v_isSharedCheck_959_ == 0)
{
v___x_951_ = v___x_948_;
v_isShared_952_ = v_isSharedCheck_959_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_val_949_);
lean_dec(v___x_948_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_959_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v_fst_953_; lean_object* v_snd_954_; uint8_t v___x_955_; 
v_fst_953_ = lean_ctor_get(v_val_949_, 0);
lean_inc(v_fst_953_);
v_snd_954_ = lean_ctor_get(v_val_949_, 1);
lean_inc(v_snd_954_);
lean_dec(v_val_949_);
v___x_955_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_levelParams_626_, v_snd_954_);
lean_dec(v_snd_954_);
if (v___x_955_ == 0)
{
lean_dec(v_fst_953_);
lean_del_object(v___x_951_);
v___y_912_ = v___y_939_;
v___y_913_ = v___y_940_;
v___y_914_ = v___y_941_;
v___y_915_ = v___y_943_;
v___y_916_ = v___y_944_;
v___y_917_ = v___y_945_;
v___y_918_ = v___y_946_;
goto v___jp_911_;
}
else
{
lean_object* v___x_957_; 
lean_dec(v___y_941_);
lean_dec_ref(v___y_939_);
lean_dec_ref(v_env_706_);
lean_dec_ref(v_value_628_);
lean_dec_ref(v_type_627_);
lean_dec(v_levelParams_626_);
if (v_isShared_952_ == 0)
{
lean_ctor_set_tag(v___x_951_, 0);
lean_ctor_set(v___x_951_, 0, v_fst_953_);
v___x_957_ = v___x_951_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_fst_953_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
else
{
lean_dec(v___x_948_);
v___y_912_ = v___y_939_;
v___y_913_ = v___y_940_;
v___y_914_ = v___y_941_;
v___y_915_ = v___y_943_;
v___y_916_ = v___y_944_;
v___y_917_ = v___y_945_;
v___y_918_ = v___y_946_;
goto v___jp_911_;
}
}
}
v___jp_960_:
{
if (v_cache_630_ == 0)
{
lean_dec_ref(v___y_964_);
lean_dec(v___x_937_);
v___y_798_ = v___y_961_;
v___y_799_ = v___y_962_;
v___y_800_ = v___y_965_;
goto v___jp_797_;
}
else
{
if (v___y_962_ == 0)
{
lean_object* v___x_966_; 
v___x_966_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v___x_937_, v___y_964_);
lean_dec_ref(v___y_964_);
if (lean_obj_tag(v___x_966_) == 1)
{
lean_object* v_val_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_977_; 
v_val_967_ = lean_ctor_get(v___x_966_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_977_ == 0)
{
v___x_969_ = v___x_966_;
v_isShared_970_ = v_isSharedCheck_977_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_val_967_);
lean_dec(v___x_966_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_977_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v_fst_971_; lean_object* v_snd_972_; uint8_t v___x_973_; 
v_fst_971_ = lean_ctor_get(v_val_967_, 0);
lean_inc(v_fst_971_);
v_snd_972_ = lean_ctor_get(v_val_967_, 1);
lean_inc(v_snd_972_);
lean_dec(v_val_967_);
v___x_973_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_levelParams_626_, v_snd_972_);
lean_dec(v_snd_972_);
if (v___x_973_ == 0)
{
lean_dec(v_fst_971_);
lean_del_object(v___x_969_);
v___y_939_ = v___y_961_;
v___y_940_ = v___y_962_;
v___y_941_ = v___y_965_;
v___y_942_ = v___y_963_;
v___y_943_ = v_a_634_;
v___y_944_ = v_a_635_;
v___y_945_ = v_a_636_;
v___y_946_ = v_a_637_;
goto v___jp_938_;
}
else
{
lean_object* v___x_975_; 
lean_dec(v___y_965_);
lean_dec_ref(v___y_961_);
lean_dec(v___x_937_);
lean_dec_ref(v_env_706_);
lean_dec_ref(v_value_628_);
lean_dec_ref(v_type_627_);
lean_dec(v_levelParams_626_);
if (v_isShared_970_ == 0)
{
lean_ctor_set_tag(v___x_969_, 0);
lean_ctor_set(v___x_969_, 0, v_fst_971_);
v___x_975_ = v___x_969_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v_fst_971_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
else
{
lean_dec(v___x_966_);
v___y_939_ = v___y_961_;
v___y_940_ = v___y_962_;
v___y_941_ = v___y_965_;
v___y_942_ = v___y_963_;
v___y_943_ = v_a_634_;
v___y_944_ = v_a_635_;
v___y_945_ = v_a_636_;
v___y_946_ = v_a_637_;
goto v___jp_938_;
}
}
else
{
lean_dec_ref(v___y_964_);
lean_dec(v___x_937_);
v___y_798_ = v___y_961_;
v___y_799_ = v___y_962_;
v___y_800_ = v___y_965_;
goto v___jp_797_;
}
}
}
v___jp_978_:
{
if (!lean_is_scalar(v_kind_x3f_629_))
{
lean_object* v_val_983_; 
v_val_983_ = lean_ctor_get(v_kind_x3f_629_, 0);
lean_inc(v_val_983_);
lean_dec_ref_known(v_kind_x3f_629_, 1);
lean_inc_ref(v___y_980_);
v___y_961_ = v___y_980_;
v___y_962_ = v___y_981_;
v___y_963_ = v___y_979_;
v___y_964_ = v___y_980_;
v___y_965_ = v_val_983_;
goto v___jp_960_;
}
else
{
lean_object* v___x_982_; 
v___x_982_ = ((lean_object*)(l_Lean_Meta_mkAuxLemma___closed__1));
lean_inc_ref(v___y_980_);
v___y_961_ = v___y_980_;
v___y_962_ = v___y_981_;
v___y_963_ = v___y_979_;
v___y_964_ = v___y_980_;
v___y_965_ = v___x_982_;
goto v___jp_960_;
}
}
v___jp_984_:
{
lean_object* v___x_986_; uint8_t v___x_987_; 
lean_inc_ref(v_type_627_);
v___x_986_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_986_, 0, v_type_627_);
lean_ctor_set_uint8(v___x_986_, sizeof(void*)*1, v___y_985_);
lean_ctor_set_uint8(v___x_986_, sizeof(void*)*1 + 1, v_defeq_633_);
v___x_987_ = l_Lean_Expr_hasNativeComputationAxiom(v_value_628_);
if (v___x_987_ == 0)
{
v___y_979_ = v___y_985_;
v___y_980_ = v___x_986_;
v___y_981_ = v___x_936_;
goto v___jp_978_;
}
else
{
lean_object* v___x_988_; lean_object* v_asyncMode_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___f_992_; lean_object* v___x_993_; 
v___x_988_ = l_Lean_nativeComputationRefExt;
v_asyncMode_989_ = lean_ctor_get(v___x_988_, 2);
v___x_990_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_704_, v___x_988_, v_env_706_, v_asyncMode_989_, v___x_711_, v___x_936_);
v___x_991_ = lean_box(v___x_936_);
v___f_992_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__2___boxed), 3, 2);
lean_closure_set(v___f_992_, 0, v___x_990_);
lean_closure_set(v___f_992_, 1, v___x_991_);
v___x_993_ = lean_find_expr(v___f_992_, v_value_628_);
lean_dec_ref(v___f_992_);
if (!lean_is_scalar(v___x_993_))
{
lean_dec_ref_known(v___x_993_, 1);
v___y_979_ = v___y_985_;
v___y_980_ = v___x_986_;
v___y_981_ = v___x_987_;
goto v___jp_978_;
}
else
{
v___y_979_ = v___y_985_;
v___y_980_ = v___x_986_;
v___y_981_ = v___x_936_;
goto v___jp_978_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___boxed(lean_object* v_levelParams_995_, lean_object* v_type_996_, lean_object* v_value_997_, lean_object* v_kind_x3f_998_, lean_object* v_cache_999_, lean_object* v_inferRfl_1000_, lean_object* v_forceExpose_1001_, lean_object* v_defeq_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_){
_start:
{
uint8_t v_cache_boxed_1008_; uint8_t v_inferRfl_boxed_1009_; uint8_t v_forceExpose_boxed_1010_; uint8_t v_defeq_boxed_1011_; lean_object* v_res_1012_; 
v_cache_boxed_1008_ = lean_unbox(v_cache_999_);
v_inferRfl_boxed_1009_ = lean_unbox(v_inferRfl_1000_);
v_forceExpose_boxed_1010_ = lean_unbox(v_forceExpose_1001_);
v_defeq_boxed_1011_ = lean_unbox(v_defeq_1002_);
v_res_1012_ = l_Lean_Meta_mkAuxLemma(v_levelParams_995_, v_type_996_, v_value_997_, v_kind_x3f_998_, v_cache_boxed_1008_, v_inferRfl_boxed_1009_, v_forceExpose_boxed_1010_, v_defeq_boxed_1011_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
lean_dec(v_a_1006_);
lean_dec_ref(v_a_1005_);
lean_dec(v_a_1004_);
lean_dec_ref(v_a_1003_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1(lean_object* v_00_u03b2_1013_, lean_object* v_x_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(v_x_1014_, v_x_1015_, v_x_1016_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3(lean_object* v_00_u03b2_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg(){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg___boxed(lean_object* v___dummy_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg();
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2(lean_object* v_00_u03b2_1024_){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(lean_object* v_00_u03b2_1026_, lean_object* v_x_1027_, lean_object* v_x_1028_){
_start:
{
lean_object* v___x_1029_; 
v___x_1029_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v_x_1027_, v_x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___boxed(lean_object* v_00_u03b2_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(v_00_u03b2_1030_, v_x_1031_, v_x_1032_);
lean_dec_ref(v_x_1032_);
lean_dec_ref(v_x_1031_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(lean_object* v_00_u03b2_1034_, lean_object* v_x_1035_, size_t v_x_1036_, size_t v_x_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_1035_, v_x_1036_, v_x_1037_, v_x_1038_, v_x_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1041_, lean_object* v_x_1042_, lean_object* v_x_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
size_t v_x_6986__boxed_1047_; size_t v_x_6987__boxed_1048_; lean_object* v_res_1049_; 
v_x_6986__boxed_1047_ = lean_unbox_usize(v_x_1043_);
lean_dec(v_x_1043_);
v_x_6987__boxed_1048_ = lean_unbox_usize(v_x_1044_);
lean_dec(v_x_1044_);
v_res_1049_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(v_00_u03b2_1041_, v_x_1042_, v_x_6986__boxed_1047_, v_x_6987__boxed_1048_, v_x_1045_, v_x_1046_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(lean_object* v_00_u03b1_1050_, lean_object* v_attrName_1051_, lean_object* v_declName_1052_, lean_object* v_asyncPrefix_x3f_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v___x_1059_; 
v___x_1059_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_attrName_1051_, v_declName_1052_, v_asyncPrefix_x3f_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1060_, lean_object* v_attrName_1061_, lean_object* v_declName_1062_, lean_object* v_asyncPrefix_x3f_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(v_00_u03b1_1060_, v_attrName_1061_, v_declName_1062_, v_asyncPrefix_x3f_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(lean_object* v_00_u03b1_1070_, lean_object* v_attrName_1071_, lean_object* v_declName_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_attrName_1071_, v_declName_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1079_, lean_object* v_attrName_1080_, lean_object* v_declName_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v_res_1087_; 
v_res_1087_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(v_00_u03b1_1079_, v_attrName_1080_, v_declName_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(lean_object* v_00_u03b2_1088_, lean_object* v_x_1089_, size_t v_x_1090_, lean_object* v_x_1091_){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_1089_, v_x_1090_, v_x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1093_, lean_object* v_x_1094_, lean_object* v_x_1095_, lean_object* v_x_1096_){
_start:
{
size_t v_x_7037__boxed_1097_; lean_object* v_res_1098_; 
v_x_7037__boxed_1097_ = lean_unbox_usize(v_x_1095_);
lean_dec(v_x_1095_);
v_res_1098_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(v_00_u03b2_1093_, v_x_1094_, v_x_7037__boxed_1097_, v_x_1096_);
lean_dec_ref(v_x_1096_);
lean_dec_ref(v_x_1094_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_1099_, lean_object* v_n_1100_, lean_object* v_k_1101_, lean_object* v_v_1102_){
_start:
{
lean_object* v___x_1103_; 
v___x_1103_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(v_n_1100_, v_k_1101_, v_v_1102_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_1104_, size_t v_depth_1105_, lean_object* v_keys_1106_, lean_object* v_vals_1107_, lean_object* v_heq_1108_, lean_object* v_i_1109_, lean_object* v_entries_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_depth_1105_, v_keys_1106_, v_vals_1107_, v_i_1109_, v_entries_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1112_, lean_object* v_depth_1113_, lean_object* v_keys_1114_, lean_object* v_vals_1115_, lean_object* v_heq_1116_, lean_object* v_i_1117_, lean_object* v_entries_1118_){
_start:
{
size_t v_depth_boxed_1119_; lean_object* v_res_1120_; 
v_depth_boxed_1119_ = lean_unbox_usize(v_depth_1113_);
lean_dec(v_depth_1113_);
v_res_1120_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(v_00_u03b2_1112_, v_depth_boxed_1119_, v_keys_1114_, v_vals_1115_, v_heq_1116_, v_i_1117_, v_entries_1118_);
lean_dec_ref(v_vals_1115_);
lean_dec_ref(v_keys_1114_);
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(lean_object* v_00_u03b1_1121_, lean_object* v_msg_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v_msg_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___boxed(lean_object* v_00_u03b1_1129_, lean_object* v_msg_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
v_res_1136_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(v_00_u03b1_1129_, v_msg_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(lean_object* v_00_u03b2_1137_, lean_object* v_keys_1138_, lean_object* v_vals_1139_, lean_object* v_heq_1140_, lean_object* v_k_1141_, lean_object* v_miss_1142_, size_t v_i_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_keys_1138_, v_vals_1139_, v_k_1141_, v_miss_1142_, v_i_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1145_, lean_object* v_keys_1146_, lean_object* v_vals_1147_, lean_object* v_heq_1148_, lean_object* v_k_1149_, lean_object* v_miss_1150_, lean_object* v_i_1151_){
_start:
{
size_t v_i_boxed_1152_; lean_object* v_res_1153_; 
v_i_boxed_1152_ = lean_unbox_usize(v_i_1151_);
lean_dec(v_i_1151_);
v_res_1153_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(v_00_u03b2_1145_, v_keys_1146_, v_vals_1147_, v_heq_1148_, v_k_1149_, v_miss_1150_, v_i_boxed_1152_);
lean_dec(v_miss_1150_);
lean_dec_ref(v_k_1149_);
lean_dec_ref(v_vals_1147_);
lean_dec_ref(v_keys_1146_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9(lean_object* v_00_u03b2_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_, lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(v_x_1155_, v_x_1156_, v_x_1157_, v_x_1158_);
return v___x_1159_;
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
res = l___private_Lean_Meta_Tactic_AuxLemma_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_AuxLemma_830486828____hygCtx___hyg_2_();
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
