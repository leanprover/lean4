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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
default: 
{
lean_object* v___x_208_; 
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v_x_162_);
lean_ctor_set(v___x_208_, 1, v_x_163_);
v___y_178_ = v___x_208_;
goto v___jp_177_;
}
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
size_t v_x_5556__boxed_263_; size_t v_x_5557__boxed_264_; lean_object* v_res_265_; 
v_x_5556__boxed_263_ = lean_unbox_usize(v_x_259_);
lean_dec(v_x_259_);
v_x_5557__boxed_264_ = lean_unbox_usize(v_x_260_);
lean_dec(v_x_260_);
v_res_265_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_258_, v_x_5556__boxed_263_, v_x_5557__boxed_264_, v_x_261_, v_x_262_);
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
uint8_t v___x_5734__boxed_287_; uint8_t v_res_288_; lean_object* v_r_289_; 
v___x_5734__boxed_287_ = lean_unbox(v___x_285_);
v_res_288_ = l_Lean_Meta_mkAuxLemma___lam__2(v___x_284_, v___x_5734__boxed_287_, v_x_286_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(lean_object* v_keys_305_, lean_object* v_vals_306_, lean_object* v_i_307_, lean_object* v_k_308_){
_start:
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = lean_array_get_size(v_keys_305_);
v___x_310_ = lean_nat_dec_lt(v_i_307_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; 
lean_dec(v_i_307_);
v___x_311_ = lean_box(0);
return v___x_311_;
}
else
{
lean_object* v_k_x27_312_; uint8_t v___x_313_; 
v_k_x27_312_ = lean_array_fget_borrowed(v_keys_305_, v_i_307_);
v___x_313_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_k_308_, v_k_x27_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = lean_unsigned_to_nat(1u);
v___x_315_ = lean_nat_add(v_i_307_, v___x_314_);
lean_dec(v_i_307_);
v_i_307_ = v___x_315_;
goto _start;
}
else
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_array_fget_borrowed(v_vals_306_, v_i_307_);
lean_dec(v_i_307_);
lean_inc(v___x_317_);
v___x_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg___boxed(lean_object* v_keys_319_, lean_object* v_vals_320_, lean_object* v_i_321_, lean_object* v_k_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_keys_319_, v_vals_320_, v_i_321_, v_k_322_);
lean_dec_ref(v_k_322_);
lean_dec_ref(v_vals_320_);
lean_dec_ref(v_keys_319_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(lean_object* v_x_324_, size_t v_x_325_, lean_object* v_x_326_){
_start:
{
if (lean_ptr_tag(v_x_324_) == 0)
{
lean_object* v_es_327_; lean_object* v___x_328_; size_t v___x_329_; size_t v___x_330_; lean_object* v_j_331_; lean_object* v___x_332_; 
v_es_327_ = lean_ctor_get(v_x_324_, 0);
v___x_328_ = lean_box(2);
v___x_329_ = ((size_t)31ULL);
v___x_330_ = lean_usize_land(v_x_325_, v___x_329_);
v_j_331_ = lean_usize_to_nat(v___x_330_);
v___x_332_ = lean_array_get_borrowed(v___x_328_, v_es_327_, v_j_331_);
lean_dec(v_j_331_);
switch(lean_obj_tag(v___x_332_))
{
case 0:
{
lean_object* v_key_333_; lean_object* v_val_334_; uint8_t v___x_335_; 
v_key_333_ = lean_ctor_get(v___x_332_, 0);
v_val_334_ = lean_ctor_get(v___x_332_, 1);
v___x_335_ = l_Lean_Meta_instBEqAuxLemmaKey_beq(v_x_326_, v_key_333_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; 
v___x_336_ = lean_box(0);
return v___x_336_;
}
else
{
lean_object* v___x_337_; 
lean_inc(v_val_334_);
v___x_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_337_, 0, v_val_334_);
return v___x_337_;
}
}
case 1:
{
lean_object* v_node_338_; size_t v___x_339_; size_t v___x_340_; 
v_node_338_ = lean_ctor_get(v___x_332_, 0);
v___x_339_ = ((size_t)5ULL);
v___x_340_ = lean_usize_shift_right(v_x_325_, v___x_339_);
v_x_324_ = v_node_338_;
v_x_325_ = v___x_340_;
goto _start;
}
default: 
{
lean_object* v___x_342_; 
v___x_342_ = lean_box(0);
return v___x_342_;
}
}
}
else
{
lean_object* v_ks_343_; lean_object* v_vs_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v_ks_343_ = lean_ctor_get(v_x_324_, 0);
v_vs_344_ = lean_ctor_get(v_x_324_, 1);
v___x_345_ = lean_unsigned_to_nat(0u);
v___x_346_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_ks_343_, v_vs_344_, v___x_345_, v_x_326_);
return v___x_346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg___boxed(lean_object* v_x_347_, lean_object* v_x_348_, lean_object* v_x_349_){
_start:
{
size_t v_x_5792__boxed_350_; lean_object* v_res_351_; 
v_x_5792__boxed_350_ = lean_unbox_usize(v_x_348_);
lean_dec(v_x_348_);
v_res_351_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_347_, v_x_5792__boxed_350_, v_x_349_);
lean_dec_ref(v_x_349_);
lean_dec_ref(v_x_347_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
uint64_t v___x_354_; size_t v___x_355_; lean_object* v___x_356_; 
v___x_354_ = l_Lean_Meta_instHashableAuxLemmaKey_hash(v_x_353_);
v___x_355_ = lean_uint64_to_usize(v___x_354_);
v___x_356_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_352_, v___x_355_, v_x_353_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg___boxed(lean_object* v_x_357_, lean_object* v_x_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v_x_357_, v_x_358_);
lean_dec_ref(v_x_358_);
lean_dec_ref(v_x_357_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(lean_object* v_msgData_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
lean_object* v___x_366_; lean_object* v_env_367_; uint8_t v___x_368_; lean_object* v_env_369_; lean_object* v___x_370_; lean_object* v_toCold_371_; lean_object* v_mctx_372_; lean_object* v_lctx_373_; lean_object* v_options_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_366_ = lean_st_ref_get(v___y_364_);
v_env_367_ = lean_ctor_get(v___x_366_, 0);
lean_inc_ref(v_env_367_);
lean_dec(v___x_366_);
v___x_368_ = 0;
v_env_369_ = l_Lean_Environment_setRecordingDeps(v_env_367_, v___x_368_);
v___x_370_ = lean_st_ref_get(v___y_362_);
v_toCold_371_ = lean_ctor_get(v___y_363_, 0);
v_mctx_372_ = lean_ctor_get(v___x_370_, 0);
lean_inc_ref(v_mctx_372_);
lean_dec(v___x_370_);
v_lctx_373_ = lean_ctor_get(v___y_361_, 2);
v_options_374_ = lean_ctor_get(v_toCold_371_, 2);
lean_inc_ref(v_options_374_);
lean_inc_ref(v_lctx_373_);
v___x_375_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_375_, 0, v_env_369_);
lean_ctor_set(v___x_375_, 1, v_mctx_372_);
lean_ctor_set(v___x_375_, 2, v_lctx_373_);
lean_ctor_set(v___x_375_, 3, v_options_374_);
v___x_376_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
lean_ctor_set(v___x_376_, 1, v_msgData_360_);
v___x_377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13___boxed(lean_object* v_msgData_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(v_msgData_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(lean_object* v_msg_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_ref_391_; lean_object* v___x_392_; lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_401_; 
v_ref_391_ = lean_ctor_get(v___y_388_, 2);
v___x_392_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9_spec__13(v_msg_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
v_a_393_ = lean_ctor_get(v___x_392_, 0);
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_392_);
if (v_isSharedCheck_401_ == 0)
{
v___x_395_ = v___x_392_;
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_dec(v___x_392_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_397_; lean_object* v___x_399_; 
lean_inc(v_ref_391_);
v___x_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_397_, 0, v_ref_391_);
lean_ctor_set(v___x_397_, 1, v_a_393_);
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 1);
lean_ctor_set(v___x_395_, 0, v___x_397_);
v___x_399_ = v___x_395_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_397_);
v___x_399_ = v_reuseFailAlloc_400_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
return v___x_399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg___boxed(lean_object* v_msg_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v_msg_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_408_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__0));
v___x_411_ = l_Lean_stringToMessageData(v___x_410_);
return v___x_411_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__2));
v___x_414_ = l_Lean_stringToMessageData(v___x_413_);
return v___x_414_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__4));
v___x_417_ = l_Lean_stringToMessageData(v___x_416_);
return v___x_417_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__6));
v___x_420_ = l_Lean_stringToMessageData(v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__8));
v___x_423_ = l_Lean_stringToMessageData(v___x_422_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(lean_object* v_attrName_424_, lean_object* v_declName_425_, lean_object* v_asyncPrefix_x3f_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v___y_433_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_426_))
{
lean_object* v_val_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v_val_447_ = lean_ctor_get(v_asyncPrefix_x3f_426_, 0);
lean_inc(v_val_447_);
lean_dec_ref_known(v_asyncPrefix_x3f_426_, 1);
v___x_448_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__7);
v___x_449_ = l_Lean_MessageData_ofName(v_val_447_);
v___x_450_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_448_);
lean_ctor_set(v___x_450_, 1, v___x_449_);
v___x_451_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__9);
v___x_452_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_452_, 0, v___x_450_);
lean_ctor_set(v___x_452_, 1, v___x_451_);
v___y_433_ = v___x_452_;
goto v___jp_432_;
}
else
{
lean_object* v___x_446_; 
v___x_446_ = l_Lean_MessageData_nil;
v___y_433_ = v___x_446_;
goto v___jp_432_;
}
v___jp_432_:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_434_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1);
v___x_435_ = l_Lean_MessageData_ofName(v_attrName_424_);
v___x_436_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_434_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
v___x_437_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3);
v___x_438_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_436_);
lean_ctor_set(v___x_438_, 1, v___x_437_);
v___x_439_ = 0;
v___x_440_ = l_Lean_MessageData_ofConstName(v_declName_425_, v___x_439_);
v___x_441_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_438_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__5);
v___x_443_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_441_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
v___x_444_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_443_);
lean_ctor_set(v___x_444_, 1, v___y_433_);
v___x_445_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v___x_444_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___boxed(lean_object* v_attrName_453_, lean_object* v_declName_454_, lean_object* v_asyncPrefix_x3f_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_attrName_453_, v_declName_454_, v_asyncPrefix_x3f_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(lean_object* v_attrName_465_, lean_object* v_declName_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_472_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__1);
v___x_473_ = l_Lean_MessageData_ofName(v_attrName_465_);
v___x_474_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_472_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
v___x_475_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg___closed__3);
v___x_476_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_474_);
lean_ctor_set(v___x_476_, 1, v___x_475_);
v___x_477_ = 0;
v___x_478_ = l_Lean_MessageData_ofConstName(v_declName_466_, v___x_477_);
v___x_479_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_476_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
v___x_480_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___closed__1);
v___x_481_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_481_, 0, v___x_479_);
lean_ctor_set(v___x_481_, 1, v___x_480_);
v___x_482_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v___x_481_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg___boxed(lean_object* v_attrName_483_, lean_object* v_declName_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_attrName_483_, v_declName_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0(lean_object* v_addEntryFn_491_, lean_object* v_decl_492_, lean_object* v_s_493_){
_start:
{
lean_object* v_importedEntries_494_; lean_object* v_state_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_503_; 
v_importedEntries_494_ = lean_ctor_get(v_s_493_, 0);
v_state_495_ = lean_ctor_get(v_s_493_, 1);
v_isSharedCheck_503_ = !lean_is_exclusive(v_s_493_);
if (v_isSharedCheck_503_ == 0)
{
v___x_497_ = v_s_493_;
v_isShared_498_ = v_isSharedCheck_503_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_state_495_);
lean_inc(v_importedEntries_494_);
lean_dec(v_s_493_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_503_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v_state_499_; lean_object* v___x_501_; 
v_state_499_ = lean_apply_2(v_addEntryFn_491_, v_state_495_, v_decl_492_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 1, v_state_499_);
v___x_501_ = v___x_497_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_importedEntries_494_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_state_499_);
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
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg(){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___closed__0);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg___boxed(lean_object* v___dummy_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
return v_res_509_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0(void){
_start:
{
lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_510_ = lean_obj_once(&l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0, &l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0_once, _init_l_Lean_Meta_instInhabitedAuxLemmas_default___closed__0);
v___x_511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
return v___x_511_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1(void){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
return v___x_513_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2(void){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3___redArg();
return v___x_514_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3(void){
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
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4(void){
_start:
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_517_ = lean_unsigned_to_nat(0u);
v___x_518_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
lean_ctor_set(v___x_519_, 2, v___x_517_);
return v___x_519_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5(void){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
v___x_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
lean_ctor_set(v___x_521_, 1, v___x_520_);
return v___x_521_;
}
}
static lean_object* _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6(void){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_522_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkAuxLemma_spec__3___closed__0);
v___x_523_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__5);
v___x_524_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__4);
v___x_525_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__3);
v___x_526_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__0);
v___x_527_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
v___x_528_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v___x_526_);
lean_ctor_set(v___x_528_, 2, v___x_525_);
lean_ctor_set(v___x_528_, 3, v___x_526_);
lean_ctor_set(v___x_528_, 4, v___x_526_);
lean_ctor_set(v___x_528_, 5, v___x_526_);
lean_ctor_set(v___x_528_, 6, v___x_524_);
lean_ctor_set(v___x_528_, 7, v___x_523_);
lean_ctor_set(v___x_528_, 8, v___x_522_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(lean_object* v_attr_529_, lean_object* v_decl_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___x_591_; lean_object* v_env_592_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___x_607_; 
v___x_591_ = lean_st_ref_get(v___y_534_);
v_env_592_ = lean_ctor_get(v___x_591_, 0);
lean_inc_ref(v_env_592_);
lean_dec(v___x_591_);
v___x_607_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_592_, v_decl_530_);
if (!lean_is_scalar(v___x_607_))
{
lean_object* v_attr_608_; lean_object* v_toAttributeImplCore_609_; lean_object* v_name_610_; lean_object* v___x_611_; 
lean_dec_ref_known(v___x_607_, 1);
lean_dec_ref(v_env_592_);
v_attr_608_ = lean_ctor_get(v_attr_529_, 0);
lean_inc_ref(v_attr_608_);
lean_dec_ref(v_attr_529_);
v_toAttributeImplCore_609_ = lean_ctor_get(v_attr_608_, 0);
lean_inc_ref(v_toAttributeImplCore_609_);
lean_dec_ref(v_attr_608_);
v_name_610_ = lean_ctor_get(v_toAttributeImplCore_609_, 1);
lean_inc(v_name_610_);
lean_dec_ref(v_toAttributeImplCore_609_);
v___x_611_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_name_610_, v_decl_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
return v___x_611_;
}
else
{
v___y_594_ = v___y_531_;
v___y_595_ = v___y_532_;
v___y_596_ = v___y_533_;
v___y_597_ = v___y_534_;
goto v___jp_593_;
}
v___jp_536_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v_mctx_552_; lean_object* v_zetaDeltaFVarIds_553_; lean_object* v_postponed_554_; lean_object* v_diag_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_566_; 
v___x_548_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_549_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_549_, 0, v___y_547_);
lean_ctor_set(v___x_549_, 1, v___y_546_);
lean_ctor_set(v___x_549_, 2, v___y_545_);
lean_ctor_set(v___x_549_, 3, v___y_541_);
lean_ctor_set(v___x_549_, 4, v___y_540_);
lean_ctor_set(v___x_549_, 5, v___x_548_);
lean_ctor_set(v___x_549_, 6, v___y_539_);
lean_ctor_set(v___x_549_, 7, v___y_538_);
lean_ctor_set(v___x_549_, 8, v___y_544_);
lean_ctor_set(v___x_549_, 9, v___y_537_);
v___x_550_ = lean_st_ref_put(v___y_543_, v___x_549_);
v___x_551_ = lean_st_ref_take(v___y_542_);
v_mctx_552_ = lean_ctor_get(v___x_551_, 0);
v_zetaDeltaFVarIds_553_ = lean_ctor_get(v___x_551_, 2);
v_postponed_554_ = lean_ctor_get(v___x_551_, 3);
v_diag_555_ = lean_ctor_get(v___x_551_, 4);
v_isSharedCheck_566_ = !lean_is_exclusive(v___x_551_);
if (v_isSharedCheck_566_ == 0)
{
lean_object* v_unused_567_; 
v_unused_567_ = lean_ctor_get(v___x_551_, 1);
lean_dec(v_unused_567_);
v___x_557_ = v___x_551_;
v_isShared_558_ = v_isSharedCheck_566_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_diag_555_);
lean_inc(v_postponed_554_);
lean_inc(v_zetaDeltaFVarIds_553_);
lean_inc(v_mctx_552_);
lean_dec(v___x_551_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_566_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_559_ = lean_box(0);
v___x_560_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 1, v___x_560_);
v___x_562_ = v___x_557_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v_mctx_552_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_565_, 2, v_zetaDeltaFVarIds_553_);
lean_ctor_set(v_reuseFailAlloc_565_, 3, v_postponed_554_);
lean_ctor_set(v_reuseFailAlloc_565_, 4, v_diag_555_);
v___x_562_ = v_reuseFailAlloc_565_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = lean_st_ref_put(v___y_542_, v___x_562_);
v___x_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_559_);
return v___x_564_;
}
}
}
v___jp_568_:
{
lean_object* v___x_571_; lean_object* v_ext_572_; lean_object* v_toEnvExtension_573_; lean_object* v_env_574_; lean_object* v_nextMacroScope_575_; lean_object* v_ngen_576_; lean_object* v_auxDeclNGen_577_; lean_object* v_traceState_578_; lean_object* v_recordedDeps_579_; lean_object* v_messages_580_; lean_object* v_infoState_581_; lean_object* v_snapshotTasks_582_; lean_object* v_addEntryFn_583_; lean_object* v_asyncMode_584_; uint8_t v_logWrites_585_; lean_object* v___f_586_; uint8_t v___x_587_; 
v___x_571_ = lean_st_ref_take(v___y_570_);
v_ext_572_ = lean_ctor_get(v_attr_529_, 1);
lean_inc_ref(v_ext_572_);
lean_dec_ref(v_attr_529_);
v_toEnvExtension_573_ = lean_ctor_get(v_ext_572_, 0);
lean_inc_ref(v_toEnvExtension_573_);
v_env_574_ = lean_ctor_get(v___x_571_, 0);
lean_inc_ref(v_env_574_);
v_nextMacroScope_575_ = lean_ctor_get(v___x_571_, 1);
lean_inc(v_nextMacroScope_575_);
v_ngen_576_ = lean_ctor_get(v___x_571_, 2);
lean_inc_ref(v_ngen_576_);
v_auxDeclNGen_577_ = lean_ctor_get(v___x_571_, 3);
lean_inc_ref(v_auxDeclNGen_577_);
v_traceState_578_ = lean_ctor_get(v___x_571_, 4);
lean_inc_ref(v_traceState_578_);
v_recordedDeps_579_ = lean_ctor_get(v___x_571_, 6);
lean_inc_ref(v_recordedDeps_579_);
v_messages_580_ = lean_ctor_get(v___x_571_, 7);
lean_inc_ref(v_messages_580_);
v_infoState_581_ = lean_ctor_get(v___x_571_, 8);
lean_inc_ref(v_infoState_581_);
v_snapshotTasks_582_ = lean_ctor_get(v___x_571_, 9);
lean_inc_ref(v_snapshotTasks_582_);
lean_dec(v___x_571_);
v_addEntryFn_583_ = lean_ctor_get(v_ext_572_, 3);
lean_inc(v_addEntryFn_583_);
lean_dec_ref(v_ext_572_);
v_asyncMode_584_ = lean_ctor_get(v_toEnvExtension_573_, 2);
lean_inc(v_asyncMode_584_);
v_logWrites_585_ = lean_ctor_get_uint8(v_toEnvExtension_573_, sizeof(void*)*6);
lean_inc(v_decl_530_);
v___f_586_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_586_, 0, v_addEntryFn_583_);
lean_closure_set(v___f_586_, 1, v_decl_530_);
v___x_587_ = 1;
if (v_logWrites_585_ == 0)
{
lean_object* v___x_588_; 
v___x_588_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_573_, v_env_574_, v___f_586_, v_asyncMode_584_, v_decl_530_, v___x_587_);
lean_dec(v_asyncMode_584_);
v___y_537_ = v_snapshotTasks_582_;
v___y_538_ = v_messages_580_;
v___y_539_ = v_recordedDeps_579_;
v___y_540_ = v_traceState_578_;
v___y_541_ = v_auxDeclNGen_577_;
v___y_542_ = v___y_569_;
v___y_543_ = v___y_570_;
v___y_544_ = v_infoState_581_;
v___y_545_ = v_ngen_576_;
v___y_546_ = v_nextMacroScope_575_;
v___y_547_ = v___x_588_;
goto v___jp_536_;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; 
lean_inc_ref(v_toEnvExtension_573_);
v___x_589_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_573_, v_env_574_);
lean_dec_ref(v_env_574_);
v___x_590_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_573_, v___x_589_, v___f_586_, v_asyncMode_584_, v_decl_530_, v___x_587_);
lean_dec(v_asyncMode_584_);
v___y_537_ = v_snapshotTasks_582_;
v___y_538_ = v_messages_580_;
v___y_539_ = v_recordedDeps_579_;
v___y_540_ = v_traceState_578_;
v___y_541_ = v_auxDeclNGen_577_;
v___y_542_ = v___y_569_;
v___y_543_ = v___y_570_;
v___y_544_ = v_infoState_581_;
v___y_545_ = v_ngen_576_;
v___y_546_ = v_nextMacroScope_575_;
v___y_547_ = v___x_590_;
goto v___jp_536_;
}
}
v___jp_593_:
{
lean_object* v_ext_598_; lean_object* v_toEnvExtension_599_; lean_object* v_attr_600_; lean_object* v_asyncMode_601_; uint8_t v___x_602_; 
v_ext_598_ = lean_ctor_get(v_attr_529_, 1);
v_toEnvExtension_599_ = lean_ctor_get(v_ext_598_, 0);
v_attr_600_ = lean_ctor_get(v_attr_529_, 0);
v_asyncMode_601_ = lean_ctor_get(v_toEnvExtension_599_, 2);
lean_inc(v_decl_530_);
lean_inc_ref(v_env_592_);
v___x_602_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_592_, v_decl_530_, v_asyncMode_601_);
if (v___x_602_ == 0)
{
lean_object* v_toAttributeImplCore_603_; lean_object* v_name_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
lean_inc_ref(v_attr_600_);
lean_dec_ref(v_attr_529_);
v_toAttributeImplCore_603_ = lean_ctor_get(v_attr_600_, 0);
lean_inc_ref(v_toAttributeImplCore_603_);
lean_dec_ref(v_attr_600_);
v_name_604_ = lean_ctor_get(v_toAttributeImplCore_603_, 1);
lean_inc(v_name_604_);
lean_dec_ref(v_toAttributeImplCore_603_);
v___x_605_ = l_Lean_Environment_asyncPrefix_x3f(v_env_592_);
v___x_606_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_name_604_, v_decl_530_, v___x_605_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
return v___x_606_;
}
else
{
lean_dec_ref(v_env_592_);
v___y_569_ = v___y_595_;
v___y_570_ = v___y_597_;
goto v___jp_568_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___boxed(lean_object* v_attr_612_, lean_object* v_decl_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v_attr_612_, v_decl_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma(lean_object* v_levelParams_623_, lean_object* v_type_624_, lean_object* v_value_625_, lean_object* v_kind_x3f_626_, uint8_t v_cache_627_, uint8_t v_inferRfl_628_, uint8_t v_forceExpose_629_, uint8_t v_defeq_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_){
_start:
{
lean_object* v___y_637_; lean_object* v_nextMacroScope_638_; lean_object* v_ngen_639_; lean_object* v_auxDeclNGen_640_; lean_object* v_traceState_641_; lean_object* v_recordedDeps_642_; lean_object* v_messages_643_; lean_object* v_infoState_644_; lean_object* v_snapshotTasks_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v___y_648_; lean_object* v___y_669_; lean_object* v_nextMacroScope_670_; lean_object* v_ngen_671_; lean_object* v_auxDeclNGen_672_; lean_object* v_traceState_673_; lean_object* v_recordedDeps_674_; lean_object* v_messages_675_; lean_object* v_infoState_676_; lean_object* v_snapshotTasks_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v_env_703_; lean_object* v___x_704_; lean_object* v_asyncMode_705_; uint8_t v_logWrites_706_; uint8_t v_isExporting_707_; lean_object* v___x_708_; uint8_t v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; uint8_t v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; uint8_t v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; uint8_t v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; uint8_t v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; uint8_t v___y_761_; lean_object* v___y_762_; uint8_t v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_795_; uint8_t v___y_796_; lean_object* v___y_797_; uint8_t v___y_816_; uint8_t v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; uint8_t v___y_846_; lean_object* v___y_847_; uint8_t v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; uint8_t v___y_864_; uint8_t v___y_865_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___y_868_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; uint8_t v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_909_; uint8_t v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; uint8_t v___x_933_; lean_object* v___x_934_; lean_object* v___y_936_; uint8_t v___y_937_; lean_object* v___y_938_; uint8_t v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_958_; uint8_t v___y_959_; lean_object* v___y_960_; uint8_t v___y_961_; lean_object* v___y_962_; lean_object* v___y_976_; uint8_t v___y_977_; uint8_t v___y_978_; uint8_t v___y_982_; 
v___x_700_ = l_Lean_Meta_instInhabitedAuxLemmas_default;
v___x_701_ = lean_box(1);
v___x_702_ = lean_st_ref_get(v_a_634_);
v_env_703_ = lean_ctor_get(v___x_702_, 0);
lean_inc_ref(v_env_703_);
lean_dec(v___x_702_);
v___x_704_ = l_Lean_Meta_auxLemmasExt;
v_asyncMode_705_ = lean_ctor_get(v___x_704_, 2);
v_logWrites_706_ = lean_ctor_get_uint8(v___x_704_, sizeof(void*)*6);
v_isExporting_707_ = lean_ctor_get_uint8(v_env_703_, sizeof(void*)*13);
v___x_708_ = lean_box(0);
v___x_933_ = 0;
v___x_934_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_700_, v___x_704_, v_env_703_, v_asyncMode_705_, v___x_708_, v___x_933_);
if (v_isExporting_707_ == 0)
{
uint8_t v___x_991_; 
v___x_991_ = 1;
v___y_982_ = v___x_991_;
goto v___jp_981_;
}
else
{
v___y_982_ = v___x_933_;
goto v___jp_981_;
}
v___jp_636_:
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v_mctx_653_; lean_object* v_zetaDeltaFVarIds_654_; lean_object* v_postponed_655_; lean_object* v_diag_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_666_; 
v___x_649_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_650_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_650_, 0, v___y_648_);
lean_ctor_set(v___x_650_, 1, v_nextMacroScope_638_);
lean_ctor_set(v___x_650_, 2, v_ngen_639_);
lean_ctor_set(v___x_650_, 3, v_auxDeclNGen_640_);
lean_ctor_set(v___x_650_, 4, v_traceState_641_);
lean_ctor_set(v___x_650_, 5, v___x_649_);
lean_ctor_set(v___x_650_, 6, v_recordedDeps_642_);
lean_ctor_set(v___x_650_, 7, v_messages_643_);
lean_ctor_set(v___x_650_, 8, v_infoState_644_);
lean_ctor_set(v___x_650_, 9, v_snapshotTasks_645_);
v___x_651_ = lean_st_ref_put(v___y_647_, v___x_650_);
v___x_652_ = lean_st_ref_take(v___y_646_);
v_mctx_653_ = lean_ctor_get(v___x_652_, 0);
v_zetaDeltaFVarIds_654_ = lean_ctor_get(v___x_652_, 2);
v_postponed_655_ = lean_ctor_get(v___x_652_, 3);
v_diag_656_ = lean_ctor_get(v___x_652_, 4);
v_isSharedCheck_666_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_666_ == 0)
{
lean_object* v_unused_667_; 
v_unused_667_ = lean_ctor_get(v___x_652_, 1);
lean_dec(v_unused_667_);
v___x_658_ = v___x_652_;
v_isShared_659_ = v_isSharedCheck_666_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_diag_656_);
lean_inc(v_postponed_655_);
lean_inc(v_zetaDeltaFVarIds_654_);
lean_inc(v_mctx_653_);
lean_dec(v___x_652_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_666_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_660_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 1, v___x_660_);
v___x_662_ = v___x_658_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_mctx_653_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_665_, 2, v_zetaDeltaFVarIds_654_);
lean_ctor_set(v_reuseFailAlloc_665_, 3, v_postponed_655_);
lean_ctor_set(v_reuseFailAlloc_665_, 4, v_diag_656_);
v___x_662_ = v_reuseFailAlloc_665_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = lean_st_ref_put(v___y_646_, v___x_662_);
v___x_664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_664_, 0, v___y_637_);
return v___x_664_;
}
}
}
v___jp_668_:
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v_mctx_685_; lean_object* v_zetaDeltaFVarIds_686_; lean_object* v_postponed_687_; lean_object* v_diag_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_698_; 
v___x_681_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__1);
v___x_682_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_682_, 0, v___y_680_);
lean_ctor_set(v___x_682_, 1, v_nextMacroScope_670_);
lean_ctor_set(v___x_682_, 2, v_ngen_671_);
lean_ctor_set(v___x_682_, 3, v_auxDeclNGen_672_);
lean_ctor_set(v___x_682_, 4, v_traceState_673_);
lean_ctor_set(v___x_682_, 5, v___x_681_);
lean_ctor_set(v___x_682_, 6, v_recordedDeps_674_);
lean_ctor_set(v___x_682_, 7, v_messages_675_);
lean_ctor_set(v___x_682_, 8, v_infoState_676_);
lean_ctor_set(v___x_682_, 9, v_snapshotTasks_677_);
v___x_683_ = lean_st_ref_put(v___y_679_, v___x_682_);
v___x_684_ = lean_st_ref_take(v___y_678_);
v_mctx_685_ = lean_ctor_get(v___x_684_, 0);
v_zetaDeltaFVarIds_686_ = lean_ctor_get(v___x_684_, 2);
v_postponed_687_ = lean_ctor_get(v___x_684_, 3);
v_diag_688_ = lean_ctor_get(v___x_684_, 4);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_698_ == 0)
{
lean_object* v_unused_699_; 
v_unused_699_ = lean_ctor_get(v___x_684_, 1);
lean_dec(v_unused_699_);
v___x_690_ = v___x_684_;
v_isShared_691_ = v_isSharedCheck_698_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_diag_688_);
lean_inc(v_postponed_687_);
lean_inc(v_zetaDeltaFVarIds_686_);
lean_inc(v_mctx_685_);
lean_dec(v___x_684_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_698_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_692_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__6);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 1, v___x_692_);
v___x_694_ = v___x_690_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_mctx_685_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_697_, 2, v_zetaDeltaFVarIds_686_);
lean_ctor_set(v_reuseFailAlloc_697_, 3, v_postponed_687_);
lean_ctor_set(v_reuseFailAlloc_697_, 4, v_diag_688_);
v___x_694_ = v_reuseFailAlloc_697_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = lean_st_ref_put(v___y_678_, v___x_694_);
v___x_696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_696_, 0, v___y_669_);
return v___x_696_;
}
}
}
v___jp_709_:
{
if (v___y_710_ == 0)
{
lean_object* v___x_716_; 
v___x_716_ = lean_st_ref_take(v___y_715_);
if (v_logWrites_706_ == 0)
{
lean_object* v_env_717_; lean_object* v_nextMacroScope_718_; lean_object* v_ngen_719_; lean_object* v_auxDeclNGen_720_; lean_object* v_traceState_721_; lean_object* v_recordedDeps_722_; lean_object* v_messages_723_; lean_object* v_infoState_724_; lean_object* v_snapshotTasks_725_; lean_object* v___x_726_; 
v_env_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc_ref(v_env_717_);
v_nextMacroScope_718_ = lean_ctor_get(v___x_716_, 1);
lean_inc(v_nextMacroScope_718_);
v_ngen_719_ = lean_ctor_get(v___x_716_, 2);
lean_inc_ref(v_ngen_719_);
v_auxDeclNGen_720_ = lean_ctor_get(v___x_716_, 3);
lean_inc_ref(v_auxDeclNGen_720_);
v_traceState_721_ = lean_ctor_get(v___x_716_, 4);
lean_inc_ref(v_traceState_721_);
v_recordedDeps_722_ = lean_ctor_get(v___x_716_, 6);
lean_inc_ref(v_recordedDeps_722_);
v_messages_723_ = lean_ctor_get(v___x_716_, 7);
lean_inc_ref(v_messages_723_);
v_infoState_724_ = lean_ctor_get(v___x_716_, 8);
lean_inc_ref(v_infoState_724_);
v_snapshotTasks_725_ = lean_ctor_get(v___x_716_, 9);
lean_inc_ref(v_snapshotTasks_725_);
lean_dec(v___x_716_);
v___x_726_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_704_, v_env_717_, v___y_712_, v_asyncMode_705_, v___x_708_, v___y_713_);
v___y_637_ = v___y_711_;
v_nextMacroScope_638_ = v_nextMacroScope_718_;
v_ngen_639_ = v_ngen_719_;
v_auxDeclNGen_640_ = v_auxDeclNGen_720_;
v_traceState_641_ = v_traceState_721_;
v_recordedDeps_642_ = v_recordedDeps_722_;
v_messages_643_ = v_messages_723_;
v_infoState_644_ = v_infoState_724_;
v_snapshotTasks_645_ = v_snapshotTasks_725_;
v___y_646_ = v___y_714_;
v___y_647_ = v___y_715_;
v___y_648_ = v___x_726_;
goto v___jp_636_;
}
else
{
lean_object* v_env_727_; lean_object* v_nextMacroScope_728_; lean_object* v_ngen_729_; lean_object* v_auxDeclNGen_730_; lean_object* v_traceState_731_; lean_object* v_recordedDeps_732_; lean_object* v_messages_733_; lean_object* v_infoState_734_; lean_object* v_snapshotTasks_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v_env_727_ = lean_ctor_get(v___x_716_, 0);
lean_inc_ref(v_env_727_);
v_nextMacroScope_728_ = lean_ctor_get(v___x_716_, 1);
lean_inc(v_nextMacroScope_728_);
v_ngen_729_ = lean_ctor_get(v___x_716_, 2);
lean_inc_ref(v_ngen_729_);
v_auxDeclNGen_730_ = lean_ctor_get(v___x_716_, 3);
lean_inc_ref(v_auxDeclNGen_730_);
v_traceState_731_ = lean_ctor_get(v___x_716_, 4);
lean_inc_ref(v_traceState_731_);
v_recordedDeps_732_ = lean_ctor_get(v___x_716_, 6);
lean_inc_ref(v_recordedDeps_732_);
v_messages_733_ = lean_ctor_get(v___x_716_, 7);
lean_inc_ref(v_messages_733_);
v_infoState_734_ = lean_ctor_get(v___x_716_, 8);
lean_inc_ref(v_infoState_734_);
v_snapshotTasks_735_ = lean_ctor_get(v___x_716_, 9);
lean_inc_ref(v_snapshotTasks_735_);
lean_dec(v___x_716_);
v___x_736_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_704_, v_env_727_);
lean_dec_ref(v_env_727_);
v___x_737_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_704_, v___x_736_, v___y_712_, v_asyncMode_705_, v___x_708_, v___y_713_);
v___y_637_ = v___y_711_;
v_nextMacroScope_638_ = v_nextMacroScope_728_;
v_ngen_639_ = v_ngen_729_;
v_auxDeclNGen_640_ = v_auxDeclNGen_730_;
v_traceState_641_ = v_traceState_731_;
v_recordedDeps_642_ = v_recordedDeps_732_;
v_messages_643_ = v_messages_733_;
v_infoState_644_ = v_infoState_734_;
v_snapshotTasks_645_ = v_snapshotTasks_735_;
v___y_646_ = v___y_714_;
v___y_647_ = v___y_715_;
v___y_648_ = v___x_737_;
goto v___jp_636_;
}
}
else
{
lean_object* v___x_738_; 
lean_dec_ref(v___y_712_);
v___x_738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_738_, 0, v___y_711_);
return v___x_738_;
}
}
v___jp_739_:
{
if (v_inferRfl_628_ == 0)
{
v___y_710_ = v___y_740_;
v___y_711_ = v___y_741_;
v___y_712_ = v___y_742_;
v___y_713_ = v___y_743_;
v___y_714_ = v___y_745_;
v___y_715_ = v___y_747_;
goto v___jp_709_;
}
else
{
lean_object* v___x_748_; 
lean_inc(v___y_741_);
v___x_748_ = l_Lean_inferDefEqAttr(v___y_741_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
if (lean_ptr_tag(v___x_748_) == 0)
{
lean_dec_ref_known(v___x_748_, 1);
v___y_710_ = v___y_740_;
v___y_711_ = v___y_741_;
v___y_712_ = v___y_742_;
v___y_713_ = v___y_743_;
v___y_714_ = v___y_745_;
v___y_715_ = v___y_747_;
goto v___jp_709_;
}
else
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_756_; 
lean_dec_ref(v___y_742_);
lean_dec(v___y_741_);
v_a_749_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_756_ == 0)
{
v___x_751_ = v___x_748_;
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v___x_748_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_754_; 
if (v_isShared_752_ == 0)
{
v___x_754_ = v___x_751_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_a_749_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
}
}
}
v___jp_757_:
{
lean_object* v___x_763_; 
v___x_763_ = l_Lean_addDecl(v___y_762_, v_forceExpose_629_, v_a_633_, v_a_634_);
if (lean_ptr_tag(v___x_763_) == 0)
{
lean_dec_ref_known(v___x_763_, 1);
if (v_defeq_630_ == 0)
{
v___y_740_ = v___y_758_;
v___y_741_ = v___y_759_;
v___y_742_ = v___y_760_;
v___y_743_ = v___y_761_;
v___y_744_ = v_a_631_;
v___y_745_ = v_a_632_;
v___y_746_ = v_a_633_;
v___y_747_ = v_a_634_;
goto v___jp_739_;
}
else
{
lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_764_ = l_Lean_defeqAttr;
lean_inc(v___y_759_);
v___x_765_ = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v___x_764_, v___y_759_, v_a_631_, v_a_632_, v_a_633_, v_a_634_);
if (lean_ptr_tag(v___x_765_) == 0)
{
lean_dec_ref_known(v___x_765_, 1);
v___y_740_ = v___y_758_;
v___y_741_ = v___y_759_;
v___y_742_ = v___y_760_;
v___y_743_ = v___y_761_;
v___y_744_ = v_a_631_;
v___y_745_ = v_a_632_;
v___y_746_ = v_a_633_;
v___y_747_ = v_a_634_;
goto v___jp_739_;
}
else
{
lean_object* v_a_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_773_; 
lean_dec_ref(v___y_760_);
lean_dec(v___y_759_);
v_a_766_ = lean_ctor_get(v___x_765_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_773_ == 0)
{
v___x_768_ = v___x_765_;
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_a_766_);
lean_dec(v___x_765_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_771_; 
if (v_isShared_769_ == 0)
{
v___x_771_ = v___x_768_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_a_766_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
}
}
}
else
{
lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_781_; 
lean_dec_ref(v___y_760_);
lean_dec(v___y_759_);
v_a_774_ = lean_ctor_get(v___x_763_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_763_);
if (v_isSharedCheck_781_ == 0)
{
v___x_776_ = v___x_763_;
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_dec(v___x_763_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_779_; 
if (v_isShared_777_ == 0)
{
v___x_779_ = v___x_776_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_a_774_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
}
v___jp_782_:
{
uint8_t v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_786_ = 1;
lean_inc_n(v___y_784_, 2);
v___x_787_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_787_, 0, v___y_784_);
lean_ctor_set(v___x_787_, 1, v_levelParams_623_);
lean_ctor_set(v___x_787_, 2, v_type_624_);
v___x_788_ = lean_box(0);
v___x_789_ = 0;
v___x_790_ = lean_box(0);
v___x_791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_791_, 0, v___y_784_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_792_, 0, v___x_787_);
lean_ctor_set(v___x_792_, 1, v_value_625_);
lean_ctor_set(v___x_792_, 2, v___x_788_);
lean_ctor_set(v___x_792_, 3, v___x_791_);
lean_ctor_set_uint8(v___x_792_, sizeof(void*)*4, v___x_789_);
v___x_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
v___y_758_ = v___y_783_;
v___y_759_ = v___y_784_;
v___y_760_ = v___y_785_;
v___y_761_ = v___x_786_;
v___y_762_ = v___x_793_;
goto v___jp_757_;
}
v___jp_794_:
{
lean_object* v___x_798_; lean_object* v_a_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_814_; 
v___x_798_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v___y_797_, v_a_634_);
v_a_799_ = lean_ctor_get(v___x_798_, 0);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_798_);
if (v_isSharedCheck_814_ == 0)
{
v___x_801_ = v___x_798_;
v_isShared_802_ = v_isSharedCheck_814_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_a_799_);
lean_dec(v___x_798_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_814_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___f_803_; uint8_t v___x_804_; 
lean_inc(v_levelParams_623_);
lean_inc(v_a_799_);
v___f_803_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__0), 4, 3);
lean_closure_set(v___f_803_, 0, v_a_799_);
lean_closure_set(v___f_803_, 1, v_levelParams_623_);
lean_closure_set(v___f_803_, 2, v___y_795_);
lean_inc_ref(v_env_703_);
v___x_804_ = l_Lean_Environment_hasUnsafe(v_env_703_, v_type_624_);
if (v___x_804_ == 0)
{
uint8_t v___x_805_; 
v___x_805_ = l_Lean_Environment_hasUnsafe(v_env_703_, v_value_625_);
if (v___x_805_ == 0)
{
uint8_t v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_812_; 
v___x_806_ = 1;
lean_inc_n(v_a_799_, 2);
v___x_807_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_807_, 0, v_a_799_);
lean_ctor_set(v___x_807_, 1, v_levelParams_623_);
lean_ctor_set(v___x_807_, 2, v_type_624_);
v___x_808_ = lean_box(0);
v___x_809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_809_, 0, v_a_799_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v___x_810_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_810_, 0, v___x_807_);
lean_ctor_set(v___x_810_, 1, v_value_625_);
lean_ctor_set(v___x_810_, 2, v___x_809_);
if (v_isShared_802_ == 0)
{
lean_ctor_set_tag(v___x_801_, 2);
lean_ctor_set(v___x_801_, 0, v___x_810_);
v___x_812_ = v___x_801_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v___x_810_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
v___y_758_ = v___y_796_;
v___y_759_ = v_a_799_;
v___y_760_ = v___f_803_;
v___y_761_ = v___x_806_;
v___y_762_ = v___x_812_;
goto v___jp_757_;
}
}
else
{
lean_del_object(v___x_801_);
v___y_783_ = v___y_796_;
v___y_784_ = v_a_799_;
v___y_785_ = v___f_803_;
goto v___jp_782_;
}
}
else
{
lean_del_object(v___x_801_);
lean_dec_ref(v_env_703_);
v___y_783_ = v___y_796_;
v___y_784_ = v_a_799_;
v___y_785_ = v___f_803_;
goto v___jp_782_;
}
}
}
v___jp_815_:
{
if (v___y_816_ == 0)
{
lean_object* v___x_822_; 
v___x_822_ = lean_st_ref_take(v___y_821_);
if (v_logWrites_706_ == 0)
{
lean_object* v_env_823_; lean_object* v_nextMacroScope_824_; lean_object* v_ngen_825_; lean_object* v_auxDeclNGen_826_; lean_object* v_traceState_827_; lean_object* v_recordedDeps_828_; lean_object* v_messages_829_; lean_object* v_infoState_830_; lean_object* v_snapshotTasks_831_; lean_object* v___x_832_; 
v_env_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc_ref(v_env_823_);
v_nextMacroScope_824_ = lean_ctor_get(v___x_822_, 1);
lean_inc(v_nextMacroScope_824_);
v_ngen_825_ = lean_ctor_get(v___x_822_, 2);
lean_inc_ref(v_ngen_825_);
v_auxDeclNGen_826_ = lean_ctor_get(v___x_822_, 3);
lean_inc_ref(v_auxDeclNGen_826_);
v_traceState_827_ = lean_ctor_get(v___x_822_, 4);
lean_inc_ref(v_traceState_827_);
v_recordedDeps_828_ = lean_ctor_get(v___x_822_, 6);
lean_inc_ref(v_recordedDeps_828_);
v_messages_829_ = lean_ctor_get(v___x_822_, 7);
lean_inc_ref(v_messages_829_);
v_infoState_830_ = lean_ctor_get(v___x_822_, 8);
lean_inc_ref(v_infoState_830_);
v_snapshotTasks_831_ = lean_ctor_get(v___x_822_, 9);
lean_inc_ref(v_snapshotTasks_831_);
lean_dec(v___x_822_);
v___x_832_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_704_, v_env_823_, v___y_819_, v_asyncMode_705_, v___x_708_, v___y_817_);
v___y_669_ = v___y_818_;
v_nextMacroScope_670_ = v_nextMacroScope_824_;
v_ngen_671_ = v_ngen_825_;
v_auxDeclNGen_672_ = v_auxDeclNGen_826_;
v_traceState_673_ = v_traceState_827_;
v_recordedDeps_674_ = v_recordedDeps_828_;
v_messages_675_ = v_messages_829_;
v_infoState_676_ = v_infoState_830_;
v_snapshotTasks_677_ = v_snapshotTasks_831_;
v___y_678_ = v___y_820_;
v___y_679_ = v___y_821_;
v___y_680_ = v___x_832_;
goto v___jp_668_;
}
else
{
lean_object* v_env_833_; lean_object* v_nextMacroScope_834_; lean_object* v_ngen_835_; lean_object* v_auxDeclNGen_836_; lean_object* v_traceState_837_; lean_object* v_recordedDeps_838_; lean_object* v_messages_839_; lean_object* v_infoState_840_; lean_object* v_snapshotTasks_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v_env_833_ = lean_ctor_get(v___x_822_, 0);
lean_inc_ref(v_env_833_);
v_nextMacroScope_834_ = lean_ctor_get(v___x_822_, 1);
lean_inc(v_nextMacroScope_834_);
v_ngen_835_ = lean_ctor_get(v___x_822_, 2);
lean_inc_ref(v_ngen_835_);
v_auxDeclNGen_836_ = lean_ctor_get(v___x_822_, 3);
lean_inc_ref(v_auxDeclNGen_836_);
v_traceState_837_ = lean_ctor_get(v___x_822_, 4);
lean_inc_ref(v_traceState_837_);
v_recordedDeps_838_ = lean_ctor_get(v___x_822_, 6);
lean_inc_ref(v_recordedDeps_838_);
v_messages_839_ = lean_ctor_get(v___x_822_, 7);
lean_inc_ref(v_messages_839_);
v_infoState_840_ = lean_ctor_get(v___x_822_, 8);
lean_inc_ref(v_infoState_840_);
v_snapshotTasks_841_ = lean_ctor_get(v___x_822_, 9);
lean_inc_ref(v_snapshotTasks_841_);
lean_dec(v___x_822_);
v___x_842_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_704_, v_env_833_);
lean_dec_ref(v_env_833_);
v___x_843_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_704_, v___x_842_, v___y_819_, v_asyncMode_705_, v___x_708_, v___y_817_);
v___y_669_ = v___y_818_;
v_nextMacroScope_670_ = v_nextMacroScope_834_;
v_ngen_671_ = v_ngen_835_;
v_auxDeclNGen_672_ = v_auxDeclNGen_836_;
v_traceState_673_ = v_traceState_837_;
v_recordedDeps_674_ = v_recordedDeps_838_;
v_messages_675_ = v_messages_839_;
v_infoState_676_ = v_infoState_840_;
v_snapshotTasks_677_ = v_snapshotTasks_841_;
v___y_678_ = v___y_820_;
v___y_679_ = v___y_821_;
v___y_680_ = v___x_843_;
goto v___jp_668_;
}
}
else
{
lean_object* v___x_844_; 
lean_dec_ref(v___y_819_);
v___x_844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_844_, 0, v___y_818_);
return v___x_844_;
}
}
v___jp_845_:
{
if (v_inferRfl_628_ == 0)
{
v___y_816_ = v___y_846_;
v___y_817_ = v___y_848_;
v___y_818_ = v___y_847_;
v___y_819_ = v___y_849_;
v___y_820_ = v___y_851_;
v___y_821_ = v___y_853_;
goto v___jp_815_;
}
else
{
lean_object* v___x_854_; 
lean_inc(v___y_847_);
v___x_854_ = l_Lean_inferDefEqAttr(v___y_847_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
if (lean_ptr_tag(v___x_854_) == 0)
{
lean_dec_ref_known(v___x_854_, 1);
v___y_816_ = v___y_846_;
v___y_817_ = v___y_848_;
v___y_818_ = v___y_847_;
v___y_819_ = v___y_849_;
v___y_820_ = v___y_851_;
v___y_821_ = v___y_853_;
goto v___jp_815_;
}
else
{
lean_object* v_a_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_862_; 
lean_dec_ref(v___y_849_);
lean_dec(v___y_847_);
v_a_855_ = lean_ctor_get(v___x_854_, 0);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_862_ == 0)
{
v___x_857_ = v___x_854_;
v_isShared_858_ = v_isSharedCheck_862_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_a_855_);
lean_dec(v___x_854_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_862_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_860_; 
if (v_isShared_858_ == 0)
{
v___x_860_ = v___x_857_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_a_855_);
v___x_860_ = v_reuseFailAlloc_861_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
return v___x_860_;
}
}
}
}
}
v___jp_863_:
{
lean_object* v___x_873_; 
v___x_873_ = l_Lean_addDecl(v___y_872_, v_forceExpose_629_, v___y_870_, v___y_869_);
if (lean_ptr_tag(v___x_873_) == 0)
{
lean_dec_ref_known(v___x_873_, 1);
if (v_defeq_630_ == 0)
{
v___y_846_ = v___y_864_;
v___y_847_ = v___y_866_;
v___y_848_ = v___y_865_;
v___y_849_ = v___y_871_;
v___y_850_ = v___y_867_;
v___y_851_ = v___y_868_;
v___y_852_ = v___y_870_;
v___y_853_ = v___y_869_;
goto v___jp_845_;
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = l_Lean_defeqAttr;
lean_inc(v___y_866_);
v___x_875_ = l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4(v___x_874_, v___y_866_, v___y_867_, v___y_868_, v___y_870_, v___y_869_);
if (lean_ptr_tag(v___x_875_) == 0)
{
lean_dec_ref_known(v___x_875_, 1);
v___y_846_ = v___y_864_;
v___y_847_ = v___y_866_;
v___y_848_ = v___y_865_;
v___y_849_ = v___y_871_;
v___y_850_ = v___y_867_;
v___y_851_ = v___y_868_;
v___y_852_ = v___y_870_;
v___y_853_ = v___y_869_;
goto v___jp_845_;
}
else
{
lean_object* v_a_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_883_; 
lean_dec_ref(v___y_871_);
lean_dec(v___y_866_);
v_a_876_ = lean_ctor_get(v___x_875_, 0);
v_isSharedCheck_883_ = !lean_is_exclusive(v___x_875_);
if (v_isSharedCheck_883_ == 0)
{
v___x_878_ = v___x_875_;
v_isShared_879_ = v_isSharedCheck_883_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_a_876_);
lean_dec(v___x_875_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_883_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_881_; 
if (v_isShared_879_ == 0)
{
v___x_881_ = v___x_878_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_a_876_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
}
}
}
else
{
lean_object* v_a_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_891_; 
lean_dec_ref(v___y_871_);
lean_dec(v___y_866_);
v_a_884_ = lean_ctor_get(v___x_873_, 0);
v_isSharedCheck_891_ = !lean_is_exclusive(v___x_873_);
if (v_isSharedCheck_891_ == 0)
{
v___x_886_ = v___x_873_;
v_isShared_887_ = v_isSharedCheck_891_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_a_884_);
lean_dec(v___x_873_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_891_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_889_; 
if (v_isShared_887_ == 0)
{
v___x_889_ = v___x_886_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v_a_884_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
}
}
v___jp_892_:
{
uint8_t v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; uint8_t v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_900_ = 1;
lean_inc_n(v___y_894_, 2);
v___x_901_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_901_, 0, v___y_894_);
lean_ctor_set(v___x_901_, 1, v_levelParams_623_);
lean_ctor_set(v___x_901_, 2, v_type_624_);
v___x_902_ = lean_box(0);
v___x_903_ = 0;
v___x_904_ = lean_box(0);
v___x_905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_905_, 0, v___y_894_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_906_, 0, v___x_901_);
lean_ctor_set(v___x_906_, 1, v_value_625_);
lean_ctor_set(v___x_906_, 2, v___x_902_);
lean_ctor_set(v___x_906_, 3, v___x_905_);
lean_ctor_set_uint8(v___x_906_, sizeof(void*)*4, v___x_903_);
v___x_907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
v___y_864_ = v___y_893_;
v___y_865_ = v___x_900_;
v___y_866_ = v___y_894_;
v___y_867_ = v___y_895_;
v___y_868_ = v___y_896_;
v___y_869_ = v___y_898_;
v___y_870_ = v___y_897_;
v___y_871_ = v___y_899_;
v___y_872_ = v___x_907_;
goto v___jp_863_;
}
v___jp_908_:
{
lean_object* v___x_916_; lean_object* v_a_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_932_; 
v___x_916_ = l_Lean_mkAuxDeclName___at___00Lean_Meta_mkAuxLemma_spec__0___redArg(v___y_911_, v___y_915_);
v_a_917_ = lean_ctor_get(v___x_916_, 0);
v_isSharedCheck_932_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_932_ == 0)
{
v___x_919_ = v___x_916_;
v_isShared_920_ = v_isSharedCheck_932_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_a_917_);
lean_dec(v___x_916_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_932_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v___f_921_; uint8_t v___x_922_; 
lean_inc(v_levelParams_623_);
lean_inc(v_a_917_);
v___f_921_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__0), 4, 3);
lean_closure_set(v___f_921_, 0, v_a_917_);
lean_closure_set(v___f_921_, 1, v_levelParams_623_);
lean_closure_set(v___f_921_, 2, v___y_909_);
lean_inc_ref(v_env_703_);
v___x_922_ = l_Lean_Environment_hasUnsafe(v_env_703_, v_type_624_);
if (v___x_922_ == 0)
{
uint8_t v___x_923_; 
v___x_923_ = l_Lean_Environment_hasUnsafe(v_env_703_, v_value_625_);
if (v___x_923_ == 0)
{
uint8_t v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
v___x_924_ = 1;
lean_inc_n(v_a_917_, 2);
v___x_925_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_925_, 0, v_a_917_);
lean_ctor_set(v___x_925_, 1, v_levelParams_623_);
lean_ctor_set(v___x_925_, 2, v_type_624_);
v___x_926_ = lean_box(0);
v___x_927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_927_, 0, v_a_917_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_928_, 0, v___x_925_);
lean_ctor_set(v___x_928_, 1, v_value_625_);
lean_ctor_set(v___x_928_, 2, v___x_927_);
if (v_isShared_920_ == 0)
{
lean_ctor_set_tag(v___x_919_, 2);
lean_ctor_set(v___x_919_, 0, v___x_928_);
v___x_930_ = v___x_919_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
v___y_864_ = v___y_910_;
v___y_865_ = v___x_924_;
v___y_866_ = v_a_917_;
v___y_867_ = v___y_912_;
v___y_868_ = v___y_913_;
v___y_869_ = v___y_915_;
v___y_870_ = v___y_914_;
v___y_871_ = v___f_921_;
v___y_872_ = v___x_930_;
goto v___jp_863_;
}
}
else
{
lean_del_object(v___x_919_);
v___y_893_ = v___y_910_;
v___y_894_ = v_a_917_;
v___y_895_ = v___y_912_;
v___y_896_ = v___y_913_;
v___y_897_ = v___y_914_;
v___y_898_ = v___y_915_;
v___y_899_ = v___f_921_;
goto v___jp_892_;
}
}
else
{
lean_del_object(v___x_919_);
lean_dec_ref(v_env_703_);
v___y_893_ = v___y_910_;
v___y_894_ = v_a_917_;
v___y_895_ = v___y_912_;
v___y_896_ = v___y_913_;
v___y_897_ = v___y_914_;
v___y_898_ = v___y_915_;
v___y_899_ = v___f_921_;
goto v___jp_892_;
}
}
}
v___jp_935_:
{
if (v___y_939_ == 0)
{
lean_dec(v___x_934_);
v___y_909_ = v___y_936_;
v___y_910_ = v___y_937_;
v___y_911_ = v___y_938_;
v___y_912_ = v___y_940_;
v___y_913_ = v___y_941_;
v___y_914_ = v___y_942_;
v___y_915_ = v___y_943_;
goto v___jp_908_;
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; 
lean_inc_ref(v_type_624_);
v___x_944_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_944_, 0, v_type_624_);
lean_ctor_set_uint8(v___x_944_, sizeof(void*)*1, v___x_933_);
lean_ctor_set_uint8(v___x_944_, sizeof(void*)*1 + 1, v_defeq_630_);
v___x_945_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v___x_934_, v___x_944_);
lean_dec_ref_known(v___x_944_, 1);
lean_dec(v___x_934_);
if (lean_obj_tag(v___x_945_) == 1)
{
lean_object* v_val_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_956_; 
v_val_946_ = lean_ctor_get(v___x_945_, 0);
v_isSharedCheck_956_ = !lean_is_exclusive(v___x_945_);
if (v_isSharedCheck_956_ == 0)
{
v___x_948_ = v___x_945_;
v_isShared_949_ = v_isSharedCheck_956_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_val_946_);
lean_dec(v___x_945_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_956_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v_fst_950_; lean_object* v_snd_951_; uint8_t v___x_952_; 
v_fst_950_ = lean_ctor_get(v_val_946_, 0);
lean_inc(v_fst_950_);
v_snd_951_ = lean_ctor_get(v_val_946_, 1);
lean_inc(v_snd_951_);
lean_dec(v_val_946_);
v___x_952_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_levelParams_623_, v_snd_951_);
lean_dec(v_snd_951_);
if (v___x_952_ == 0)
{
lean_dec(v_fst_950_);
lean_del_object(v___x_948_);
v___y_909_ = v___y_936_;
v___y_910_ = v___y_937_;
v___y_911_ = v___y_938_;
v___y_912_ = v___y_940_;
v___y_913_ = v___y_941_;
v___y_914_ = v___y_942_;
v___y_915_ = v___y_943_;
goto v___jp_908_;
}
else
{
lean_object* v___x_954_; 
lean_dec(v___y_938_);
lean_dec_ref(v___y_936_);
lean_dec_ref(v_env_703_);
lean_dec_ref(v_value_625_);
lean_dec_ref(v_type_624_);
lean_dec(v_levelParams_623_);
if (v_isShared_949_ == 0)
{
lean_ctor_set_tag(v___x_948_, 0);
lean_ctor_set(v___x_948_, 0, v_fst_950_);
v___x_954_ = v___x_948_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_fst_950_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
else
{
lean_dec(v___x_945_);
v___y_909_ = v___y_936_;
v___y_910_ = v___y_937_;
v___y_911_ = v___y_938_;
v___y_912_ = v___y_940_;
v___y_913_ = v___y_941_;
v___y_914_ = v___y_942_;
v___y_915_ = v___y_943_;
goto v___jp_908_;
}
}
}
v___jp_957_:
{
if (v_cache_627_ == 0)
{
lean_dec_ref(v___y_960_);
lean_dec(v___x_934_);
v___y_795_ = v___y_958_;
v___y_796_ = v___y_959_;
v___y_797_ = v___y_962_;
goto v___jp_794_;
}
else
{
if (v___y_959_ == 0)
{
lean_object* v___x_963_; 
v___x_963_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v___x_934_, v___y_960_);
lean_dec_ref(v___y_960_);
if (lean_obj_tag(v___x_963_) == 1)
{
lean_object* v_val_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_974_; 
v_val_964_ = lean_ctor_get(v___x_963_, 0);
v_isSharedCheck_974_ = !lean_is_exclusive(v___x_963_);
if (v_isSharedCheck_974_ == 0)
{
v___x_966_ = v___x_963_;
v_isShared_967_ = v_isSharedCheck_974_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_val_964_);
lean_dec(v___x_963_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_974_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v_fst_968_; lean_object* v_snd_969_; uint8_t v___x_970_; 
v_fst_968_ = lean_ctor_get(v_val_964_, 0);
lean_inc(v_fst_968_);
v_snd_969_ = lean_ctor_get(v_val_964_, 1);
lean_inc(v_snd_969_);
lean_dec(v_val_964_);
v___x_970_ = l_List_beq___at___00Lean_Meta_mkAuxLemma_spec__6(v_levelParams_623_, v_snd_969_);
lean_dec(v_snd_969_);
if (v___x_970_ == 0)
{
lean_dec(v_fst_968_);
lean_del_object(v___x_966_);
v___y_936_ = v___y_958_;
v___y_937_ = v___y_959_;
v___y_938_ = v___y_962_;
v___y_939_ = v___y_961_;
v___y_940_ = v_a_631_;
v___y_941_ = v_a_632_;
v___y_942_ = v_a_633_;
v___y_943_ = v_a_634_;
goto v___jp_935_;
}
else
{
lean_object* v___x_972_; 
lean_dec(v___y_962_);
lean_dec_ref(v___y_958_);
lean_dec(v___x_934_);
lean_dec_ref(v_env_703_);
lean_dec_ref(v_value_625_);
lean_dec_ref(v_type_624_);
lean_dec(v_levelParams_623_);
if (v_isShared_967_ == 0)
{
lean_ctor_set_tag(v___x_966_, 0);
lean_ctor_set(v___x_966_, 0, v_fst_968_);
v___x_972_ = v___x_966_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_fst_968_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
}
else
{
lean_dec(v___x_963_);
v___y_936_ = v___y_958_;
v___y_937_ = v___y_959_;
v___y_938_ = v___y_962_;
v___y_939_ = v___y_961_;
v___y_940_ = v_a_631_;
v___y_941_ = v_a_632_;
v___y_942_ = v_a_633_;
v___y_943_ = v_a_634_;
goto v___jp_935_;
}
}
else
{
lean_dec_ref(v___y_960_);
lean_dec(v___x_934_);
v___y_795_ = v___y_958_;
v___y_796_ = v___y_959_;
v___y_797_ = v___y_962_;
goto v___jp_794_;
}
}
}
v___jp_975_:
{
if (!lean_is_scalar(v_kind_x3f_626_))
{
lean_object* v_val_980_; 
v_val_980_ = lean_ctor_get(v_kind_x3f_626_, 0);
lean_inc(v_val_980_);
lean_dec_ref_known(v_kind_x3f_626_, 1);
lean_inc_ref(v___y_976_);
v___y_958_ = v___y_976_;
v___y_959_ = v___y_978_;
v___y_960_ = v___y_976_;
v___y_961_ = v___y_977_;
v___y_962_ = v_val_980_;
goto v___jp_957_;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = ((lean_object*)(l_Lean_Meta_mkAuxLemma___closed__1));
lean_inc_ref(v___y_976_);
v___y_958_ = v___y_976_;
v___y_959_ = v___y_978_;
v___y_960_ = v___y_976_;
v___y_961_ = v___y_977_;
v___y_962_ = v___x_979_;
goto v___jp_957_;
}
}
v___jp_981_:
{
lean_object* v___x_983_; uint8_t v___x_984_; 
lean_inc_ref(v_type_624_);
v___x_983_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_983_, 0, v_type_624_);
lean_ctor_set_uint8(v___x_983_, sizeof(void*)*1, v___y_982_);
lean_ctor_set_uint8(v___x_983_, sizeof(void*)*1 + 1, v_defeq_630_);
v___x_984_ = l_Lean_Expr_hasNativeComputationAxiom(v_value_625_);
if (v___x_984_ == 0)
{
v___y_976_ = v___x_983_;
v___y_977_ = v___y_982_;
v___y_978_ = v___x_933_;
goto v___jp_975_;
}
else
{
lean_object* v___x_985_; lean_object* v_asyncMode_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___f_989_; lean_object* v___x_990_; 
v___x_985_ = l_Lean_nativeComputationRefExt;
v_asyncMode_986_ = lean_ctor_get(v___x_985_, 2);
v___x_987_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_701_, v___x_985_, v_env_703_, v_asyncMode_986_, v___x_708_, v___x_933_);
v___x_988_ = lean_box(v___x_933_);
v___f_989_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxLemma___lam__2___boxed), 3, 2);
lean_closure_set(v___f_989_, 0, v___x_987_);
lean_closure_set(v___f_989_, 1, v___x_988_);
v___x_990_ = lean_find_expr(v___f_989_, v_value_625_);
lean_dec_ref(v___f_989_);
if (!lean_is_scalar(v___x_990_))
{
lean_dec_ref_known(v___x_990_, 1);
v___y_976_ = v___x_983_;
v___y_977_ = v___y_982_;
v___y_978_ = v___x_984_;
goto v___jp_975_;
}
else
{
v___y_976_ = v___x_983_;
v___y_977_ = v___y_982_;
v___y_978_ = v___x_933_;
goto v___jp_975_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxLemma___boxed(lean_object* v_levelParams_992_, lean_object* v_type_993_, lean_object* v_value_994_, lean_object* v_kind_x3f_995_, lean_object* v_cache_996_, lean_object* v_inferRfl_997_, lean_object* v_forceExpose_998_, lean_object* v_defeq_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_){
_start:
{
uint8_t v_cache_boxed_1005_; uint8_t v_inferRfl_boxed_1006_; uint8_t v_forceExpose_boxed_1007_; uint8_t v_defeq_boxed_1008_; lean_object* v_res_1009_; 
v_cache_boxed_1005_ = lean_unbox(v_cache_996_);
v_inferRfl_boxed_1006_ = lean_unbox(v_inferRfl_997_);
v_forceExpose_boxed_1007_ = lean_unbox(v_forceExpose_998_);
v_defeq_boxed_1008_ = lean_unbox(v_defeq_999_);
v_res_1009_ = l_Lean_Meta_mkAuxLemma(v_levelParams_992_, v_type_993_, v_value_994_, v_kind_x3f_995_, v_cache_boxed_1005_, v_inferRfl_boxed_1006_, v_forceExpose_boxed_1007_, v_defeq_boxed_1008_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_);
lean_dec(v_a_1003_);
lean_dec_ref(v_a_1002_);
lean_dec(v_a_1001_);
lean_dec_ref(v_a_1000_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1(lean_object* v_00_u03b2_1010_, lean_object* v_x_1011_, lean_object* v_x_1012_, lean_object* v_x_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1___redArg(v_x_1011_, v_x_1012_, v_x_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2_spec__3(lean_object* v_00_u03b2_1015_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg(){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg___boxed(lean_object* v___dummy_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2___redArg();
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkAuxLemma_spec__2(lean_object* v_00_u03b2_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_obj_once(&l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2, &l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2_once, _init_l_Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4___closed__2);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(lean_object* v_00_u03b2_1023_, lean_object* v_x_1024_, lean_object* v_x_1025_){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___redArg(v_x_1024_, v_x_1025_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5___boxed(lean_object* v_00_u03b2_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_){
_start:
{
lean_object* v_res_1030_; 
v_res_1030_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5(v_00_u03b2_1027_, v_x_1028_, v_x_1029_);
lean_dec_ref(v_x_1029_);
lean_dec_ref(v_x_1028_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(lean_object* v_00_u03b2_1031_, lean_object* v_x_1032_, size_t v_x_1033_, size_t v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___redArg(v_x_1032_, v_x_1033_, v_x_1034_, v_x_1035_, v_x_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_, lean_object* v_x_1041_, lean_object* v_x_1042_, lean_object* v_x_1043_){
_start:
{
size_t v_x_6967__boxed_1044_; size_t v_x_6968__boxed_1045_; lean_object* v_res_1046_; 
v_x_6967__boxed_1044_ = lean_unbox_usize(v_x_1040_);
lean_dec(v_x_1040_);
v_x_6968__boxed_1045_ = lean_unbox_usize(v_x_1041_);
lean_dec(v_x_1041_);
v_res_1046_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1(v_00_u03b2_1038_, v_x_1039_, v_x_6967__boxed_1044_, v_x_6968__boxed_1045_, v_x_1042_, v_x_1043_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(lean_object* v_00_u03b1_1047_, lean_object* v_attrName_1048_, lean_object* v_declName_1049_, lean_object* v_asyncPrefix_x3f_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___redArg(v_attrName_1048_, v_declName_1049_, v_asyncPrefix_x3f_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1057_, lean_object* v_attrName_1058_, lean_object* v_declName_1059_, lean_object* v_asyncPrefix_x3f_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6(v_00_u03b1_1057_, v_attrName_1058_, v_declName_1059_, v_asyncPrefix_x3f_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(lean_object* v_00_u03b1_1067_, lean_object* v_attrName_1068_, lean_object* v_declName_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v___x_1075_; 
v___x_1075_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___redArg(v_attrName_1068_, v_declName_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1076_, lean_object* v_attrName_1077_, lean_object* v_declName_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__7(v_00_u03b1_1076_, v_attrName_1077_, v_declName_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(lean_object* v_00_u03b2_1085_, lean_object* v_x_1086_, size_t v_x_1087_, lean_object* v_x_1088_){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___redArg(v_x_1086_, v_x_1087_, v_x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1090_, lean_object* v_x_1091_, lean_object* v_x_1092_, lean_object* v_x_1093_){
_start:
{
size_t v_x_7018__boxed_1094_; lean_object* v_res_1095_; 
v_x_7018__boxed_1094_ = lean_unbox_usize(v_x_1092_);
lean_dec(v_x_1092_);
v_res_1095_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9(v_00_u03b2_1090_, v_x_1091_, v_x_7018__boxed_1094_, v_x_1093_);
lean_dec_ref(v_x_1093_);
lean_dec_ref(v_x_1091_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_1096_, lean_object* v_n_1097_, lean_object* v_k_1098_, lean_object* v_v_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3___redArg(v_n_1097_, v_k_1098_, v_v_1099_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_1101_, size_t v_depth_1102_, lean_object* v_keys_1103_, lean_object* v_vals_1104_, lean_object* v_heq_1105_, lean_object* v_i_1106_, lean_object* v_entries_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___redArg(v_depth_1102_, v_keys_1103_, v_vals_1104_, v_i_1106_, v_entries_1107_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1109_, lean_object* v_depth_1110_, lean_object* v_keys_1111_, lean_object* v_vals_1112_, lean_object* v_heq_1113_, lean_object* v_i_1114_, lean_object* v_entries_1115_){
_start:
{
size_t v_depth_boxed_1116_; lean_object* v_res_1117_; 
v_depth_boxed_1116_ = lean_unbox_usize(v_depth_1110_);
lean_dec(v_depth_1110_);
v_res_1117_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__4(v_00_u03b2_1109_, v_depth_boxed_1116_, v_keys_1111_, v_vals_1112_, v_heq_1113_, v_i_1114_, v_entries_1115_);
lean_dec_ref(v_vals_1112_);
lean_dec_ref(v_keys_1111_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(lean_object* v_00_u03b1_1118_, lean_object* v_msg_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___redArg(v_msg_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9___boxed(lean_object* v_00_u03b1_1126_, lean_object* v_msg_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Meta_mkAuxLemma_spec__4_spec__6_spec__9(v_00_u03b1_1126_, v_msg_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(lean_object* v_00_u03b2_1134_, lean_object* v_keys_1135_, lean_object* v_vals_1136_, lean_object* v_heq_1137_, lean_object* v_i_1138_, lean_object* v_k_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___redArg(v_keys_1135_, v_vals_1136_, v_i_1138_, v_k_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1141_, lean_object* v_keys_1142_, lean_object* v_vals_1143_, lean_object* v_heq_1144_, lean_object* v_i_1145_, lean_object* v_k_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_mkAuxLemma_spec__5_spec__9_spec__13(v_00_u03b2_1141_, v_keys_1142_, v_vals_1143_, v_heq_1144_, v_i_1145_, v_k_1146_);
lean_dec_ref(v_k_1146_);
lean_dec_ref(v_vals_1143_);
lean_dec_ref(v_keys_1142_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9(lean_object* v_00_u03b2_1148_, lean_object* v_x_1149_, lean_object* v_x_1150_, lean_object* v_x_1151_, lean_object* v_x_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_mkAuxLemma_spec__1_spec__1_spec__3_spec__9___redArg(v_x_1149_, v_x_1150_, v_x_1151_, v_x_1152_);
return v___x_1153_;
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
