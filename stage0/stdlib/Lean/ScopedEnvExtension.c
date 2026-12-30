// Lean compiler output
// Module: Lean.ScopedEnvExtension
// Imports: public import Lean.Attributes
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* lean_thunk_pure(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
extern lean_object* l_Lean_persistentEnvExtensionsRef;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_instInhabitedEnvExtensionState;
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_global_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_global_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_scoped_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_scoped_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_State_modify___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_State_modify(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__0;
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__1;
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__2;
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__3;
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg();
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg();
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg();
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedGlobals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__2 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__2_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__3 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__3_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value_aux_0),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value_aux_1),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value_aux_2),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4_value;
static const lean_array_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__6 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value_aux_0),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value_aux_1),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value_aux_2),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__8 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__9 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__9_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__10 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__10_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value_aux_0),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value_aux_1),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value_aux_2),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11_value;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__14 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__14_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__15 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__15_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value_aux_0),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value_aux_1),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value_aux_2),((lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__15_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16_value;
static const lean_string_object l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__17 = (const lean_object*)&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__17_value;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27;
static lean_once_cell_t l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_name___autoParam;
LEAN_EXPORT uint8_t l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ScopedEnvExtension_Descr_tracksScopes(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_tracksScopes___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_noteScopeChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0_value;
static const lean_closure_object l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1 = (const lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1_value;
static const lean_closure_object l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2 = (const lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2_value;
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3;
static const lean_closure_object l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4 = (const lean_object*)&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4_value;
static lean_once_cell_t l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_mkInitial___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_mkInitial(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0;
static lean_once_cell_t l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value),((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value)}};
static const lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__1 = (const lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__1_value;
static const lean_ctor_object l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value),((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__1_value)}};
static const lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2 = (const lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value),((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value),((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed(lean_object*);
static const lean_closure_object l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1_value;
static const lean_closure_object l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2 = (const lean_object*)&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2_value;
static const lean_closure_object l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3 = (const lean_object*)&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4;
static lean_once_cell_t l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_scopedEnvExtensionsRef;
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "number of local entries: "};
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__0_value)}};
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1_value;
static const lean_string_object l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "scoped environment extension `"};
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2_value;
static const lean_string_object l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "` with `logWrites` must set `entryDecl\?`"};
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerScopedEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerScopedEnvExtension(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg___lam__0(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_popScope___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0 = (const lean_object*)&l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_stateStackModify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ScopedEnvExtension_getState___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.ScopedEnvExtension"};
static const lean_object* l_Lean_ScopedEnvExtension_getState___redArg___closed__0 = (const lean_object*)&l_Lean_ScopedEnvExtension_getState___redArg___closed__0_value;
static const lean_string_object l_Lean_ScopedEnvExtension_getState___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.ScopedEnvExtension.getState"};
static const lean_object* l_Lean_ScopedEnvExtension_getState___redArg___closed__1 = (const lean_object*)&l_Lean_ScopedEnvExtension_getState___redArg___closed__1_value;
static const lean_string_object l_Lean_ScopedEnvExtension_getState___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_ScopedEnvExtension_getState___redArg___closed__2 = (const lean_object*)&l_Lean_ScopedEnvExtension_getState___redArg___closed__2_value;
static lean_once_cell_t l_Lean_ScopedEnvExtension_getState___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_getState___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_pushScope___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_pushScope___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_pushScope(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_popScope___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_popScope(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_activateScoped(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam;
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1(lean_object*);
static const lean_array_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2(lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "summary extension '"};
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0_value;
static const lean_string_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "' is not registered"};
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1_value;
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2_value;
static lean_once_cell_t l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3;
static const lean_string_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "moduleSummary"};
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__4 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__4_value;
static const lean_ctor_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(42, 176, 44, 157, 196, 215, 125, 231)}};
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5_value;
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6_value;
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_ScopedEnvExtension_Entry_ctorIdx___impl(v_00_u03b1_8_, v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
if (lean_ptr_tag(v_t_11_) == 0)
{
lean_object* v_a_13_; lean_object* v___x_14_; 
v_a_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_13_);
lean_dec_ref_known(v_t_11_, 1);
v___x_14_ = lean_apply_1(v_k_12_, v_a_13_);
return v___x_14_;
}
else
{
lean_object* v_a_15_; lean_object* v_a_16_; lean_object* v___x_17_; 
v_a_15_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_15_);
v_a_16_ = lean_ctor_get(v_t_11_, 1);
lean_inc(v_a_16_);
lean_dec_ref_known(v_t_11_, 2);
v___x_17_ = lean_apply_2(v_k_12_, v_a_15_, v_a_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorElim(lean_object* v_00_u03b1_18_, lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(v_t_21_, v_k_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_ctorElim___boxed(lean_object* v_00_u03b1_25_, lean_object* v_motive_26_, lean_object* v_ctorIdx_27_, lean_object* v_t_28_, lean_object* v_h_29_, lean_object* v_k_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_ScopedEnvExtension_Entry_ctorElim(v_00_u03b1_25_, v_motive_26_, v_ctorIdx_27_, v_t_28_, v_h_29_, v_k_30_);
lean_dec(v_ctorIdx_27_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_global_elim___redArg(lean_object* v_t_32_, lean_object* v_global_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(v_t_32_, v_global_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_global_elim(lean_object* v_00_u03b1_35_, lean_object* v_motive_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_global_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(v_t_37_, v_global_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_scoped_elim___redArg(lean_object* v_t_41_, lean_object* v_scoped_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(v_t_41_, v_scoped_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Entry_scoped_elim(lean_object* v_00_u03b1_44_, lean_object* v_motive_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_scoped_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_ScopedEnvExtension_Entry_ctorElim___redArg(v_t_46_, v_scoped_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_State_modify___redArg(lean_object* v_s_50_, lean_object* v_f_51_){
_start:
{
lean_object* v_state_52_; lean_object* v_activeScopes_53_; uint8_t v_delimitsLocal_54_; uint8_t v_scopeChanged_55_; lean_object* v_scopeChangedDecls_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_66_; 
v_state_52_ = lean_ctor_get(v_s_50_, 0);
v_activeScopes_53_ = lean_ctor_get(v_s_50_, 1);
v_delimitsLocal_54_ = lean_ctor_get_uint8(v_s_50_, sizeof(void*)*3);
v_scopeChanged_55_ = lean_ctor_get_uint8(v_s_50_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_56_ = lean_ctor_get(v_s_50_, 2);
v_isSharedCheck_66_ = !lean_is_exclusive(v_s_50_);
if (v_isSharedCheck_66_ == 0)
{
v___x_58_ = v_s_50_;
v_isShared_59_ = v_isSharedCheck_66_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_scopeChangedDecls_56_);
lean_inc(v_activeScopes_53_);
lean_inc(v_state_52_);
lean_dec(v_s_50_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_66_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_64_; 
v___x_60_ = lean_thunk_get_own(v_state_52_);
lean_dec_ref(v_state_52_);
v___x_61_ = lean_apply_1(v_f_51_, v___x_60_);
v___x_62_ = lean_thunk_pure(v___x_61_);
if (v_isShared_59_ == 0)
{
lean_ctor_set(v___x_58_, 0, v___x_62_);
v___x_64_ = v___x_58_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v___x_62_);
lean_ctor_set(v_reuseFailAlloc_65_, 1, v_activeScopes_53_);
lean_ctor_set(v_reuseFailAlloc_65_, 2, v_scopeChangedDecls_56_);
lean_ctor_set_uint8(v_reuseFailAlloc_65_, sizeof(void*)*3, v_delimitsLocal_54_);
lean_ctor_set_uint8(v_reuseFailAlloc_65_, sizeof(void*)*3 + 1, v_scopeChanged_55_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_State_modify(lean_object* v_00_u03c3_67_, lean_object* v_s_68_, lean_object* v_f_69_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_s_68_, v_f_69_);
return v___x_70_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_71_ = lean_box(0);
v___x_72_ = lean_unsigned_to_nat(16u);
v___x_73_ = lean_mk_array(v___x_72_, v___x_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__0);
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_74_);
return v___x_76_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__2(void){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_77_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__3(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__2, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__2);
v___x_79_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
return v___x_79_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; 
v___x_80_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__3);
v___x_81_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__1, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__1);
v___x_82_ = 1;
v___x_83_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_83_, 0, v___x_81_);
lean_ctor_set(v___x_83_, 1, v___x_80_);
lean_ctor_set_uint8(v___x_83_, sizeof(void*)*2, v___x_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg(){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___boxed(lean_object* v___dummy_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg();
return v_res_87_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0(void){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg();
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default(lean_object* v_00_u03b2_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg(){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg___boxed(lean_object* v___dummy_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_ScopedEnvExtension_instInhabitedScopedEntries___redArg();
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedScopedEntries(lean_object* v_a_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___closed__0);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v___x_98_ = lean_box(0);
v___x_99_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_97_);
lean_ctor_set(v___x_99_, 2, v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg(){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___closed__0);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg___boxed(lean_object* v___dummy_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
return v_res_103_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0(void){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default(lean_object* v_00_u03b1_105_, lean_object* v_00_u03b2_106_, lean_object* v_00_u03c3_107_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg(){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg___boxed(lean_object* v___dummy_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack___redArg();
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack(lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
lean_object* v___x_116_; 
v___x_116_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
return v___x_116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(lean_object* v_ofOLeanEntry_117_, lean_object* v_addImportedEntry_118_, lean_object* v_as_119_, size_t v_sz_120_, size_t v_i_121_, lean_object* v_b_122_, lean_object* v___y_123_){
_start:
{
lean_object* v_a_126_; uint8_t v___x_131_; 
v___x_131_ = lean_usize_dec_lt(v_i_121_, v_sz_120_);
if (v___x_131_ == 0)
{
uint8_t v_tag_132_; 
lean_dec(v_addImportedEntry_118_);
lean_dec_ref(v_ofOLeanEntry_117_);
v_tag_132_ = 0;
struct lean_results_1 _res = {v_b_122_, v_tag_132_};
return _res;
}
else
{
lean_object* v_a_133_; 
v_a_133_ = lean_array_uget_borrowed(v_as_119_, v_i_121_);
if (lean_obj_tag(v_a_133_) == 0)
{
lean_object* v_a_134_; lean_object* v___x_135_; 
v_a_134_ = lean_ctor_get(v_a_133_, 0);
lean_inc_ref(v_ofOLeanEntry_117_);
lean_inc_ref(v___y_123_);
lean_inc(v_a_134_);
lean_inc(v_b_122_);
v___x_135_ = lean_apply_4(v_ofOLeanEntry_117_, v_b_122_, v_a_134_, v___y_123_, lean_box(0));
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; lean_object* v___x_137_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
lean_dec_ref_known(v___x_135_, 1);
lean_inc(v_addImportedEntry_118_);
v___x_137_ = lean_apply_2(v_addImportedEntry_118_, v_b_122_, v_a_136_);
v_a_126_ = v___x_137_;
goto v___jp_125_;
}
else
{
lean_object* v_a_138_; uint8_t v_tag_139_; 
lean_dec(v_b_122_);
lean_dec(v_addImportedEntry_118_);
lean_dec_ref(v_ofOLeanEntry_117_);
v_a_138_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_135_, 1);
v_tag_139_ = 1;
struct lean_results_1 _res = {v_a_138_, v_tag_139_};
return _res;
}
}
else
{
v_a_126_ = v_b_122_;
goto v___jp_125_;
}
}
v___jp_125_:
{
size_t v___x_127_; size_t v___x_128_; 
v___x_127_ = ((size_t)1ULL);
v___x_128_ = lean_usize_add(v_i_121_, v___x_127_);
v_i_121_ = v___x_128_;
v_b_122_ = v_a_126_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg___boxed(lean_object* v_ofOLeanEntry_140_, lean_object* v_addImportedEntry_141_, lean_object* v_as_142_, lean_object* v_sz_143_, lean_object* v_i_144_, lean_object* v_b_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
size_t v_sz_boxed_148_; size_t v_i_boxed_149_; lean_object* v_res_150_; 
v_sz_boxed_148_ = lean_unbox_usize(v_sz_143_);
lean_dec(v_sz_143_);
v_i_boxed_149_ = lean_unbox_usize(v_i_144_);
lean_dec(v_i_144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_140_, v_addImportedEntry_141_, v_as_142_, v_sz_boxed_148_, v_i_boxed_149_, v_b_145_, v___y_146_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec_ref(v___y_146_);
lean_dec_ref(v_as_142_);
return v_res_150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(lean_object* v_ofOLeanEntry_151_, lean_object* v_addImportedEntry_152_, lean_object* v_as_153_, size_t v_sz_154_, size_t v_i_155_, lean_object* v_b_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_a_160_; uint8_t v___x_165_; 
v___x_165_ = lean_usize_dec_lt(v_i_155_, v_sz_154_);
if (v___x_165_ == 0)
{
uint8_t v_tag_166_; 
lean_dec(v_addImportedEntry_152_);
lean_dec_ref(v_ofOLeanEntry_151_);
v_tag_166_ = 0;
struct lean_results_1 _res = {v_b_156_, v_tag_166_};
return _res;
}
else
{
lean_object* v_a_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v_a_167_ = lean_array_uget_borrowed(v_as_153_, v_i_155_);
v___x_168_ = lean_array_get_size(v_a_167_);
v___x_169_ = lean_unsigned_to_nat(0u);
v___x_170_ = lean_nat_dec_eq(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
size_t v_sz_171_; size_t v___x_172_; lean_object* v___y_173_; uint8_t v___y_174_; 
v_sz_171_ = lean_array_size(v_a_167_);
v___x_172_ = ((size_t)0ULL);
lean_inc(v_addImportedEntry_152_);
lean_inc_ref(v_ofOLeanEntry_151_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_151_, v_addImportedEntry_152_, v_a_167_, v_sz_171_, v___x_172_, v_b_156_, v___y_157_);
v___y_173_ = _res.v0;
v___y_174_ = _res.v1;
}
if (v___y_174_ == 0)
{
v_a_160_ = v___y_173_;
goto v___jp_159_;
}
else
{
lean_dec(v_addImportedEntry_152_);
lean_dec_ref(v_ofOLeanEntry_151_);
struct lean_results_1 _res = {v___y_173_, v___y_174_};
return _res;
}
}
else
{
v_a_160_ = v_b_156_;
goto v___jp_159_;
}
}
v___jp_159_:
{
size_t v___x_161_; size_t v___x_162_; 
v___x_161_ = ((size_t)1ULL);
v___x_162_ = lean_usize_add(v_i_155_, v___x_161_);
v_i_155_ = v___x_162_;
v_b_156_ = v_a_160_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg___boxed(lean_object* v_ofOLeanEntry_175_, lean_object* v_addImportedEntry_176_, lean_object* v_as_177_, lean_object* v_sz_178_, lean_object* v_i_179_, lean_object* v_b_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
size_t v_sz_boxed_183_; size_t v_i_boxed_184_; lean_object* v_res_185_; 
v_sz_boxed_183_ = lean_unbox_usize(v_sz_178_);
lean_dec(v_sz_178_);
v_i_boxed_184_ = lean_unbox_usize(v_i_179_);
lean_dec(v_i_179_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_175_, v_addImportedEntry_176_, v_as_177_, v_sz_boxed_183_, v_i_boxed_184_, v_b_180_, v___y_181_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec_ref(v___y_181_);
lean_dec_ref(v_as_177_);
return v_res_185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(lean_object* v_mkInitial_186_, lean_object* v_ofOLeanEntry_187_, lean_object* v_addImportedEntry_188_, lean_object* v_as_189_, lean_object* v_a_190_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = lean_apply_1(v_mkInitial_186_, lean_box(0));
if (lean_ptr_tag(v___x_192_) == 0)
{
lean_object* v_a_193_; size_t v_sz_194_; size_t v___x_195_; 
v_a_193_ = lean_ctor_get(v___x_192_, 0);
lean_inc(v_a_193_);
lean_dec_ref_known(v___x_192_, 1);
v_sz_194_ = lean_array_size(v_as_189_);
v___x_195_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_187_, v_addImportedEntry_188_, v_as_189_, v_sz_194_, v___x_195_, v_a_193_, v_a_190_);
}
else
{
lean_dec(v_addImportedEntry_188_);
lean_dec_ref(v_ofOLeanEntry_187_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_192_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_192_);
lean_dec_ref(v___x_192_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg___boxed(lean_object* v_mkInitial_198_, lean_object* v_ofOLeanEntry_199_, lean_object* v_addImportedEntry_200_, lean_object* v_as_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(v_mkInitial_198_, v_ofOLeanEntry_199_, v_addImportedEntry_200_, v_as_201_, v_a_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec_ref(v_a_202_);
lean_dec_ref(v_as_201_);
return v_res_204_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedGlobals(lean_object* v_00_u03c3_205_, lean_object* v_00_u03b1_206_, lean_object* v_00_u03b2_207_, lean_object* v_mkInitial_208_, lean_object* v_ofOLeanEntry_209_, lean_object* v_addImportedEntry_210_, lean_object* v_as_211_, lean_object* v_a_212_){
_start:
{
return l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(v_mkInitial_208_, v_ofOLeanEntry_209_, v_addImportedEntry_210_, v_as_211_, v_a_212_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object* v_00_u03c3_216_, lean_object* v_00_u03b1_217_, lean_object* v_00_u03b2_218_, lean_object* v_mkInitial_219_, lean_object* v_ofOLeanEntry_220_, lean_object* v_addImportedEntry_221_, lean_object* v_as_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_addImportedGlobals(v_00_u03c3_216_, v_00_u03b1_217_, v_00_u03b2_218_, v_mkInitial_219_, v_ofOLeanEntry_220_, v_addImportedEntry_221_, v_as_222_, v_a_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec_ref(v_a_223_);
lean_dec_ref(v_as_222_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(lean_object* v_00_u03b1_226_, lean_object* v_00_u03c3_227_, lean_object* v_00_u03b2_228_, lean_object* v_ofOLeanEntry_229_, lean_object* v_addImportedEntry_230_, lean_object* v_as_231_, size_t v_sz_232_, size_t v_i_233_, lean_object* v_b_234_, lean_object* v___y_235_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_229_, v_addImportedEntry_230_, v_as_231_, v_sz_232_, v_i_233_, v_b_234_, v___y_235_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___boxed(lean_object* v_00_u03b1_239_, lean_object* v_00_u03c3_240_, lean_object* v_00_u03b2_241_, lean_object* v_ofOLeanEntry_242_, lean_object* v_addImportedEntry_243_, lean_object* v_as_244_, lean_object* v_sz_245_, lean_object* v_i_246_, lean_object* v_b_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
size_t v_sz_boxed_250_; size_t v_i_boxed_251_; lean_object* v_res_252_; 
v_sz_boxed_250_ = lean_unbox_usize(v_sz_245_);
lean_dec(v_sz_245_);
v_i_boxed_251_ = lean_unbox_usize(v_i_246_);
lean_dec(v_i_246_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(v_00_u03b1_239_, v_00_u03c3_240_, v_00_u03b2_241_, v_ofOLeanEntry_242_, v_addImportedEntry_243_, v_as_244_, v_sz_boxed_250_, v_i_boxed_251_, v_b_247_, v___y_248_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec_ref(v___y_248_);
lean_dec_ref(v_as_244_);
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(lean_object* v_00_u03b1_253_, lean_object* v_00_u03c3_254_, lean_object* v_00_u03b2_255_, lean_object* v_ofOLeanEntry_256_, lean_object* v_addImportedEntry_257_, lean_object* v_as_258_, size_t v_sz_259_, size_t v_i_260_, lean_object* v_b_261_, lean_object* v___y_262_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_256_, v_addImportedEntry_257_, v_as_258_, v_sz_259_, v_i_260_, v_b_261_, v___y_262_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___boxed(lean_object* v_00_u03b1_266_, lean_object* v_00_u03c3_267_, lean_object* v_00_u03b2_268_, lean_object* v_ofOLeanEntry_269_, lean_object* v_addImportedEntry_270_, lean_object* v_as_271_, lean_object* v_sz_272_, lean_object* v_i_273_, lean_object* v_b_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
size_t v_sz_boxed_277_; size_t v_i_boxed_278_; lean_object* v_res_279_; 
v_sz_boxed_277_ = lean_unbox_usize(v_sz_272_);
lean_dec(v_sz_272_);
v_i_boxed_278_ = lean_unbox_usize(v_i_273_);
lean_dec(v_i_273_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(v_00_u03b1_266_, v_00_u03c3_267_, v_00_u03b2_268_, v_ofOLeanEntry_269_, v_addImportedEntry_270_, v_as_271_, v_sz_boxed_277_, v_i_boxed_278_, v_b_274_, v___y_275_);
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
lean_dec_ref(v___y_275_);
lean_dec_ref(v_as_271_);
return v_res_279_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12(void){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_306_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__10));
v___x_307_ = l_Lean_mkAtom(v___x_306_);
return v___x_307_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_308_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12);
v___x_309_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_310_ = lean_array_push(v___x_309_, v___x_308_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__17));
v___x_320_ = l_Lean_mkAtom(v___x_319_);
return v___x_320_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_321_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18);
v___x_322_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_323_ = lean_array_push(v___x_322_, v___x_321_);
return v___x_323_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_324_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19);
v___x_325_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16));
v___x_326_ = lean_box(2);
v___x_327_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___x_325_);
lean_ctor_set(v___x_327_, 2, v___x_324_);
return v___x_327_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_328_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20);
v___x_329_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13);
v___x_330_ = lean_array_push(v___x_329_, v___x_328_);
return v___x_330_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_331_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21);
v___x_332_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11));
v___x_333_ = lean_box(2);
v___x_334_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v___x_332_);
lean_ctor_set(v___x_334_, 2, v___x_331_);
return v___x_334_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_335_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22);
v___x_336_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_337_ = lean_array_push(v___x_336_, v___x_335_);
return v___x_337_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24(void){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_338_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23);
v___x_339_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__9));
v___x_340_ = lean_box(2);
v___x_341_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v___x_339_);
lean_ctor_set(v___x_341_, 2, v___x_338_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_342_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24);
v___x_343_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_344_ = lean_array_push(v___x_343_, v___x_342_);
return v___x_344_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26(void){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_345_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25);
v___x_346_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7));
v___x_347_ = lean_box(2);
v___x_348_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_348_, 0, v___x_347_);
lean_ctor_set(v___x_348_, 1, v___x_346_);
lean_ctor_set(v___x_348_, 2, v___x_345_);
return v___x_348_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27(void){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_349_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26);
v___x_350_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_351_ = lean_array_push(v___x_350_, v___x_349_);
return v___x_351_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28(void){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_352_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27);
v___x_353_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4));
v___x_354_ = lean_box(2);
v___x_355_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___x_353_);
lean_ctor_set(v___x_355_, 2, v___x_352_);
return v___x_355_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam(void){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28);
return v___x_356_;
}
}
LEAN_EXPORT uint8_t l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(lean_object* v_descr_357_){
_start:
{
uint8_t v_trackGen_358_; 
v_trackGen_358_ = lean_ctor_get_uint8(v_descr_357_, sizeof(void*)*10);
if (v_trackGen_358_ == 0)
{
uint8_t v_logWrites_359_; 
v_logWrites_359_ = lean_ctor_get_uint8(v_descr_357_, sizeof(void*)*10 + 1);
return v_logWrites_359_;
}
else
{
return v_trackGen_358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg___boxed(lean_object* v_descr_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_360_);
lean_dec_ref(v_descr_360_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT uint8_t l_Lean_ScopedEnvExtension_Descr_tracksScopes(lean_object* v_00_u03b1_363_, lean_object* v_00_u03b2_364_, lean_object* v_00_u03c3_365_, lean_object* v_descr_366_){
_start:
{
uint8_t v___x_367_; 
v___x_367_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_tracksScopes___boxed(lean_object* v_00_u03b1_368_, lean_object* v_00_u03b2_369_, lean_object* v_00_u03c3_370_, lean_object* v_descr_371_){
_start:
{
uint8_t v_res_372_; lean_object* v_r_373_; 
v_res_372_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes(v_00_u03b1_368_, v_00_u03b2_369_, v_00_u03c3_370_, v_descr_371_);
lean_dec_ref(v_descr_371_);
v_r_373_ = lean_box(v_res_372_);
return v_r_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(lean_object* v_descr_374_, lean_object* v_s_375_, lean_object* v_b_376_){
_start:
{
uint8_t v___x_377_; 
v___x_377_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_374_);
if (v___x_377_ == 0)
{
lean_dec(v_b_376_);
lean_dec_ref(v_descr_374_);
return v_s_375_;
}
else
{
lean_object* v_entryDecl_x3f_378_; 
v_entryDecl_x3f_378_ = lean_ctor_get(v_descr_374_, 8);
lean_inc(v_entryDecl_x3f_378_);
lean_dec_ref(v_descr_374_);
if (!lean_is_scalar(v_entryDecl_x3f_378_))
{
lean_object* v_state_390_; lean_object* v_activeScopes_391_; uint8_t v_delimitsLocal_392_; lean_object* v_scopeChangedDecls_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_403_; 
v_state_390_ = lean_ctor_get(v_s_375_, 0);
v_activeScopes_391_ = lean_ctor_get(v_s_375_, 1);
v_delimitsLocal_392_ = lean_ctor_get_uint8(v_s_375_, sizeof(void*)*3);
v_scopeChangedDecls_393_ = lean_ctor_get(v_s_375_, 2);
v_isSharedCheck_403_ = !lean_is_exclusive(v_s_375_);
if (v_isSharedCheck_403_ == 0)
{
v___x_395_ = v_s_375_;
v_isShared_396_ = v_isSharedCheck_403_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_scopeChangedDecls_393_);
lean_inc(v_activeScopes_391_);
lean_inc(v_state_390_);
lean_dec(v_s_375_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_403_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v_val_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_401_; 
v_val_397_ = lean_ctor_get(v_entryDecl_x3f_378_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v_entryDecl_x3f_378_, 1);
v___x_398_ = lean_apply_1(v_val_397_, v_b_376_);
v___x_399_ = lean_array_push(v_scopeChangedDecls_393_, v___x_398_);
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 2, v___x_399_);
v___x_401_ = v___x_395_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_state_390_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v_activeScopes_391_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v___x_399_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3, v_delimitsLocal_392_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
lean_ctor_set_uint8(v___x_401_, sizeof(void*)*3 + 1, v___x_377_);
return v___x_401_;
}
}
}
else
{
lean_object* v_state_379_; lean_object* v_activeScopes_380_; uint8_t v_delimitsLocal_381_; lean_object* v_scopeChangedDecls_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_389_; 
lean_dec(v_b_376_);
v_state_379_ = lean_ctor_get(v_s_375_, 0);
v_activeScopes_380_ = lean_ctor_get(v_s_375_, 1);
v_delimitsLocal_381_ = lean_ctor_get_uint8(v_s_375_, sizeof(void*)*3);
v_scopeChangedDecls_382_ = lean_ctor_get(v_s_375_, 2);
v_isSharedCheck_389_ = !lean_is_exclusive(v_s_375_);
if (v_isSharedCheck_389_ == 0)
{
v___x_384_ = v_s_375_;
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_scopeChangedDecls_382_);
lean_inc(v_activeScopes_380_);
lean_inc(v_state_379_);
lean_dec(v_s_375_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_387_; 
if (v_isShared_385_ == 0)
{
v___x_387_ = v___x_384_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_state_379_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_activeScopes_380_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_scopeChangedDecls_382_);
lean_ctor_set_uint8(v_reuseFailAlloc_388_, sizeof(void*)*3, v_delimitsLocal_381_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_ctor_set_uint8(v___x_387_, sizeof(void*)*3 + 1, v___x_377_);
return v___x_387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_noteScopeChange(lean_object* v_00_u03b1_404_, lean_object* v_00_u03b2_405_, lean_object* v_00_u03c3_406_, lean_object* v_descr_407_, lean_object* v_s_408_, lean_object* v_b_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_407_, v_s_408_, v_b_409_);
return v___x_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(lean_object* v_x_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
lean_object* v___x_418_; uint8_t v_tag_419_; 
v___x_418_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v_tag_419_ = 1;
struct lean_results_1 _res = {v___x_418_, v_tag_419_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed(lean_object* v_x_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(v_x_420_, v___y_421_, v___y_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec(v_x_420_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1(lean_object* v_inst_425_, lean_object* v_x_426_){
_start:
{
lean_inc(v_inst_425_);
return v_inst_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed(lean_object* v_inst_427_, lean_object* v_x_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1(v_inst_427_, v_x_428_);
lean_dec(v_x_428_);
lean_dec(v_inst_427_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2(lean_object* v_s_430_, lean_object* v_x_431_){
_start:
{
lean_inc(v_s_430_);
return v_s_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2___boxed(lean_object* v_s_432_, lean_object* v_x_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2(v_s_432_, v_x_433_);
lean_dec(v_x_433_);
lean_dec(v_s_432_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3(lean_object* v_x_435_, lean_object* v_a_436_){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_437_, 0, v_a_436_);
lean_inc_ref_n(v___x_437_, 2);
v___x_438_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
lean_ctor_set(v___x_438_, 1, v___x_437_);
lean_ctor_set(v___x_438_, 2, v___x_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3___boxed(lean_object* v_x_439_, lean_object* v_a_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3(v_x_439_, v_a_440_);
lean_dec_ref(v_x_439_);
return v_res_441_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = l_instInhabitedError;
v___x_446_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_446_, 0, lean_box(0));
lean_closure_set(v___x_446_, 1, lean_box(0));
lean_closure_set(v___x_446_, 2, v___x_445_);
return v___x_446_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5(void){
_start:
{
lean_object* v___f_448_; lean_object* v___f_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___f_448_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_449_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___x_450_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_451_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_451_, 0, lean_box(0));
lean_closure_set(v___x_451_, 1, lean_box(0));
lean_closure_set(v___x_451_, 2, lean_box(0));
lean_closure_set(v___x_451_, 3, v___x_450_);
lean_closure_set(v___x_451_, 4, v___f_449_);
lean_closure_set(v___x_451_, 5, v___f_448_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(lean_object* v_inst_452_){
_start:
{
lean_object* v___f_453_; lean_object* v___f_454_; lean_object* v___f_455_; lean_object* v___f_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___f_453_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___f_454_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_454_, 0, v_inst_452_);
v___f_455_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_456_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2));
v___x_457_ = lean_box(0);
v___x_458_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_459_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4));
v___x_460_ = 0;
v___x_461_ = lean_box(0);
v___x_462_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5);
v___x_463_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_463_, 0, v___x_457_);
lean_ctor_set(v___x_463_, 1, v___x_458_);
lean_ctor_set(v___x_463_, 2, v___f_453_);
lean_ctor_set(v___x_463_, 3, v___f_454_);
lean_ctor_set(v___x_463_, 4, v___f_455_);
lean_ctor_set(v___x_463_, 5, v___f_455_);
lean_ctor_set(v___x_463_, 6, v___x_459_);
lean_ctor_set(v___x_463_, 7, v___f_456_);
lean_ctor_set(v___x_463_, 8, v___x_461_);
lean_ctor_set(v___x_463_, 9, v___x_462_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*10, v___x_460_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*10 + 1, v___x_460_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr(lean_object* v_00_u03b1_464_, lean_object* v_00_u03b2_465_, lean_object* v_00_u03c3_466_, lean_object* v_inst_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(v_inst_467_);
return v___x_468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_mkInitial___redArg(lean_object* v_descr_471_){
_start:
{
lean_object* v_mkInitial_473_; lean_object* v___x_474_; 
v_mkInitial_473_ = lean_ctor_get(v_descr_471_, 1);
lean_inc_ref(v_mkInitial_473_);
lean_dec_ref(v_descr_471_);
v___x_474_ = lean_apply_1(v_mkInitial_473_, lean_box(0));
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; uint8_t v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v_tag_486_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_474_, 1);
v___x_476_ = lean_thunk_pure(v_a_475_);
v___x_477_ = l_Lean_NameSet_empty;
v___x_478_ = 1;
v___x_479_ = 0;
v___x_480_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_481_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_481_, 0, v___x_476_);
lean_ctor_set(v___x_481_, 1, v___x_477_);
lean_ctor_set(v___x_481_, 2, v___x_480_);
lean_ctor_set_uint8(v___x_481_, sizeof(void*)*3, v___x_478_);
lean_ctor_set_uint8(v___x_481_, sizeof(void*)*3 + 1, v___x_479_);
v___x_482_ = lean_box(0);
v___x_483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_481_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
v___x_484_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v___x_485_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_485_, 0, v___x_483_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
lean_ctor_set(v___x_485_, 2, v___x_482_);
v_tag_486_ = 0;
struct lean_results_1 _res = {v___x_485_, v_tag_486_};
return _res;
}
else
{
lean_object* v_a_487_; uint8_t v_tag_488_; 
v_a_487_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_487_);
lean_dec_ref_known(v___x_474_, 1);
v_tag_488_ = 1;
struct lean_results_1 _res = {v_a_487_, v_tag_488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed(lean_object* v_descr_489_, lean_object* v_a_490_){
_start:
{
lean_object* v_res_491_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_mkInitial___redArg(v_descr_489_);
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
return v_res_491_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_mkInitial(lean_object* v_00_u03b1_492_, lean_object* v_00_u03b2_493_, lean_object* v_00_u03c3_494_, lean_object* v_descr_495_){
_start:
{
return l_Lean_ScopedEnvExtension_mkInitial___redArg(v_descr_495_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___boxed(lean_object* v_00_u03b1_499_, lean_object* v_00_u03b2_500_, lean_object* v_00_u03c3_501_, lean_object* v_descr_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_mkInitial(v_00_u03b1_499_, v_00_u03b2_500_, v_00_u03c3_501_, v_descr_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(lean_object* v_a_505_, lean_object* v_x_506_){
_start:
{
if (!lean_is_scalar(v_x_506_))
{
lean_object* v_key_508_; lean_object* v_value_509_; lean_object* v_tail_510_; uint8_t v___x_511_; 
v_key_508_ = lean_ctor_get(v_x_506_, 0);
v_value_509_ = lean_ctor_get(v_x_506_, 1);
v_tail_510_ = lean_ctor_get(v_x_506_, 2);
v___x_511_ = lean_name_eq(v_key_508_, v_a_505_);
if (v___x_511_ == 0)
{
v_x_506_ = v_tail_510_;
goto _start;
}
else
{
lean_object* v___x_513_; 
lean_inc(v_value_509_);
v___x_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_513_, 0, v_value_509_);
return v___x_513_;
}
}
else
{
lean_object* v___x_507_; 
v___x_507_ = lean_box(0);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_514_, lean_object* v_x_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_514_, v_x_515_);
lean_dec(v_x_515_);
lean_dec(v_a_514_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(lean_object* v_m_517_, lean_object* v_a_518_){
_start:
{
lean_object* v_buckets_519_; lean_object* v___x_520_; uint64_t v___y_522_; 
v_buckets_519_ = lean_ctor_get(v_m_517_, 1);
v___x_520_ = lean_array_get_size(v_buckets_519_);
if (lean_obj_tag(v_a_518_) == 0)
{
uint64_t v___x_536_; 
v___x_536_ = 1723ULL;
v___y_522_ = v___x_536_;
goto v___jp_521_;
}
else
{
uint64_t v_hash_537_; 
v_hash_537_ = lean_ctor_get_uint64(v_a_518_, sizeof(void*)*2);
v___y_522_ = v_hash_537_;
goto v___jp_521_;
}
v___jp_521_:
{
uint64_t v___x_523_; uint64_t v___x_524_; uint64_t v_fold_525_; uint64_t v___x_526_; uint64_t v___x_527_; uint64_t v___x_528_; size_t v___x_529_; size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; size_t v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_523_ = 32ULL;
v___x_524_ = lean_uint64_shift_right(v___y_522_, v___x_523_);
v_fold_525_ = lean_uint64_xor(v___y_522_, v___x_524_);
v___x_526_ = 16ULL;
v___x_527_ = lean_uint64_shift_right(v_fold_525_, v___x_526_);
v___x_528_ = lean_uint64_xor(v_fold_525_, v___x_527_);
v___x_529_ = lean_uint64_to_usize(v___x_528_);
v___x_530_ = lean_usize_of_nat(v___x_520_);
v___x_531_ = ((size_t)1ULL);
v___x_532_ = lean_usize_sub(v___x_530_, v___x_531_);
v___x_533_ = lean_usize_land(v___x_529_, v___x_532_);
v___x_534_ = lean_array_uget_borrowed(v_buckets_519_, v___x_533_);
v___x_535_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_518_, v___x_534_);
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg___boxed(lean_object* v_m_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_538_, v_a_539_);
lean_dec(v_a_539_);
lean_dec_ref(v_m_538_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_keys_541_, lean_object* v_vals_542_, lean_object* v_k_543_, lean_object* v_miss_544_, size_t v_i_545_){
_start:
{
size_t v___x_546_; uint8_t v___x_547_; 
v___x_546_ = lean_array_size(v_keys_541_);
v___x_547_ = lean_usize_dec_lt(v_i_545_, v___x_546_);
if (v___x_547_ == 0)
{
lean_inc(v_miss_544_);
return v_miss_544_;
}
else
{
lean_object* v_key_548_; uint8_t v___x_549_; 
v_key_548_ = lean_array_uget_borrowed(v_keys_541_, v_i_545_);
v___x_549_ = lean_name_eq(v_k_543_, v_key_548_);
if (v___x_549_ == 0)
{
size_t v___x_550_; size_t v___x_551_; 
v___x_550_ = ((size_t)1ULL);
v___x_551_ = lean_usize_add(v_i_545_, v___x_550_);
v_i_545_ = v___x_551_;
goto _start;
}
else
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = lean_array_uget_borrowed(v_vals_542_, v_i_545_);
lean_inc(v___x_553_);
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
return v___x_554_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_keys_555_, lean_object* v_vals_556_, lean_object* v_k_557_, lean_object* v_miss_558_, lean_object* v_i_559_){
_start:
{
size_t v_i_boxed_560_; lean_object* v_res_561_; 
v_i_boxed_560_ = lean_unbox_usize(v_i_559_);
lean_dec(v_i_559_);
v_res_561_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_555_, v_vals_556_, v_k_557_, v_miss_558_, v_i_boxed_560_);
lean_dec(v_miss_558_);
lean_dec(v_k_557_);
lean_dec_ref(v_vals_556_);
lean_dec_ref(v_keys_555_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_x_562_, size_t v_x_563_, lean_object* v_x_564_){
_start:
{
if (lean_ptr_tag(v_x_562_) == 0)
{
lean_object* v_es_565_; lean_object* v___x_566_; size_t v___x_567_; size_t v___x_568_; lean_object* v_j_569_; lean_object* v___x_570_; 
v_es_565_ = lean_ctor_get(v_x_562_, 0);
v___x_566_ = lean_box(2);
v___x_567_ = ((size_t)31ULL);
v___x_568_ = lean_usize_land(v_x_563_, v___x_567_);
v_j_569_ = lean_usize_to_nat(v___x_568_);
v___x_570_ = lean_array_get_borrowed(v___x_566_, v_es_565_, v_j_569_);
lean_dec(v_j_569_);
switch(lean_obj_tag(v___x_570_))
{
case 0:
{
lean_object* v_key_571_; lean_object* v_val_572_; uint8_t v___x_573_; 
v_key_571_ = lean_ctor_get(v___x_570_, 0);
v_val_572_ = lean_ctor_get(v___x_570_, 1);
v___x_573_ = lean_name_eq(v_x_564_, v_key_571_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; 
v___x_574_ = lean_box(0);
return v___x_574_;
}
else
{
lean_object* v___x_575_; 
lean_inc(v_val_572_);
v___x_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_575_, 0, v_val_572_);
return v___x_575_;
}
}
case 1:
{
lean_object* v_node_576_; size_t v___x_577_; size_t v___x_578_; 
v_node_576_ = lean_ctor_get(v___x_570_, 0);
v___x_577_ = ((size_t)5ULL);
v___x_578_ = lean_usize_shift_right(v_x_563_, v___x_577_);
v_x_562_ = v_node_576_;
v_x_563_ = v___x_578_;
goto _start;
}
case 2:
{
lean_object* v___x_580_; 
v___x_580_ = lean_box(0);
return v___x_580_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_581_; lean_object* v_vs_582_; lean_object* v___x_583_; size_t v_i_584_; lean_object* v___x_585_; 
v_ks_581_ = lean_ctor_get(v_x_562_, 0);
v_vs_582_ = lean_ctor_get(v_x_562_, 1);
v___x_583_ = lean_box(0);
v_i_584_ = ((size_t)0ULL);
v___x_585_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_ks_581_, v_vs_582_, v_x_564_, v___x_583_, v_i_584_);
return v___x_585_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_586_, lean_object* v_x_587_, lean_object* v_x_588_){
_start:
{
size_t v_x_1015__boxed_589_; lean_object* v_res_590_; 
v_x_1015__boxed_589_ = lean_unbox_usize(v_x_587_);
lean_dec(v_x_587_);
v_res_590_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_586_, v_x_1015__boxed_589_, v_x_588_);
lean_dec(v_x_588_);
lean_dec_ref(v_x_586_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(lean_object* v_x_591_, lean_object* v_x_592_){
_start:
{
uint64_t v___y_594_; 
if (lean_obj_tag(v_x_592_) == 0)
{
uint64_t v___x_597_; 
v___x_597_ = 1723ULL;
v___y_594_ = v___x_597_;
goto v___jp_593_;
}
else
{
uint64_t v_hash_598_; 
v_hash_598_ = lean_ctor_get_uint64(v_x_592_, sizeof(void*)*2);
v___y_594_ = v_hash_598_;
goto v___jp_593_;
}
v___jp_593_:
{
size_t v___x_595_; lean_object* v___x_596_; 
v___x_595_ = lean_uint64_to_usize(v___y_594_);
v___x_596_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_591_, v___x_595_, v_x_592_);
return v___x_596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_599_, lean_object* v_x_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_599_, v_x_600_);
lean_dec(v_x_600_);
lean_dec_ref(v_x_599_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(lean_object* v_x_602_, lean_object* v_x_603_){
_start:
{
uint8_t v_stage_u2081_604_; 
v_stage_u2081_604_ = lean_ctor_get_uint8(v_x_602_, sizeof(void*)*2);
if (v_stage_u2081_604_ == 0)
{
lean_object* v_map_u2081_605_; lean_object* v_map_u2082_606_; lean_object* v___x_607_; 
v_map_u2081_605_ = lean_ctor_get(v_x_602_, 0);
v_map_u2082_606_ = lean_ctor_get(v_x_602_, 1);
v___x_607_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_map_u2082_606_, v_x_603_);
if (!lean_is_scalar(v___x_607_))
{
return v___x_607_;
}
else
{
lean_object* v___x_608_; 
v___x_608_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_605_, v_x_603_);
return v___x_608_;
}
}
else
{
lean_object* v_map_u2081_609_; lean_object* v___x_610_; 
v_map_u2081_609_ = lean_ctor_get(v_x_602_, 0);
v___x_610_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_609_, v_x_603_);
return v___x_610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg___boxed(lean_object* v_x_611_, lean_object* v_x_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_611_, v_x_612_);
lean_dec(v_x_612_);
lean_dec_ref(v_x_611_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(lean_object* v_a_614_, lean_object* v_b_615_, lean_object* v_x_616_){
_start:
{
if (!lean_is_scalar(v_x_616_))
{
lean_object* v_key_617_; lean_object* v_value_618_; lean_object* v_tail_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_631_; 
v_key_617_ = lean_ctor_get(v_x_616_, 0);
v_value_618_ = lean_ctor_get(v_x_616_, 1);
v_tail_619_ = lean_ctor_get(v_x_616_, 2);
v_isSharedCheck_631_ = !lean_is_exclusive(v_x_616_);
if (v_isSharedCheck_631_ == 0)
{
v___x_621_ = v_x_616_;
v_isShared_622_ = v_isSharedCheck_631_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_tail_619_);
lean_inc(v_value_618_);
lean_inc(v_key_617_);
lean_dec(v_x_616_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_631_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
uint8_t v___x_623_; 
v___x_623_ = lean_name_eq(v_key_617_, v_a_614_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; lean_object* v___x_626_; 
v___x_624_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_614_, v_b_615_, v_tail_619_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 2, v___x_624_);
v___x_626_ = v___x_621_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_key_617_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_value_618_);
lean_ctor_set(v_reuseFailAlloc_627_, 2, v___x_624_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
else
{
lean_object* v___x_629_; 
lean_dec(v_value_618_);
lean_dec(v_key_617_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 1, v_b_615_);
lean_ctor_set(v___x_621_, 0, v_a_614_);
v___x_629_ = v___x_621_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_a_614_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_b_615_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v_tail_619_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
}
}
else
{
lean_dec(v_b_615_);
lean_dec(v_a_614_);
return v_x_616_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(lean_object* v_x_632_, lean_object* v_x_633_){
_start:
{
if (!lean_is_scalar(v_x_633_))
{
lean_object* v_key_634_; lean_object* v_value_635_; lean_object* v_tail_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_662_; 
v_key_634_ = lean_ctor_get(v_x_633_, 0);
v_value_635_ = lean_ctor_get(v_x_633_, 1);
v_tail_636_ = lean_ctor_get(v_x_633_, 2);
v_isSharedCheck_662_ = !lean_is_exclusive(v_x_633_);
if (v_isSharedCheck_662_ == 0)
{
v___x_638_ = v_x_633_;
v_isShared_639_ = v_isSharedCheck_662_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_tail_636_);
lean_inc(v_value_635_);
lean_inc(v_key_634_);
lean_dec(v_x_633_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_662_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; uint64_t v___y_642_; 
v___x_640_ = lean_array_get_size(v_x_632_);
if (lean_obj_tag(v_key_634_) == 0)
{
uint64_t v___x_660_; 
v___x_660_ = 1723ULL;
v___y_642_ = v___x_660_;
goto v___jp_641_;
}
else
{
uint64_t v_hash_661_; 
v_hash_661_ = lean_ctor_get_uint64(v_key_634_, sizeof(void*)*2);
v___y_642_ = v_hash_661_;
goto v___jp_641_;
}
v___jp_641_:
{
uint64_t v___x_643_; uint64_t v___x_644_; uint64_t v_fold_645_; uint64_t v___x_646_; uint64_t v___x_647_; uint64_t v___x_648_; size_t v___x_649_; size_t v___x_650_; size_t v___x_651_; size_t v___x_652_; size_t v___x_653_; lean_object* v___x_654_; lean_object* v___x_656_; 
v___x_643_ = 32ULL;
v___x_644_ = lean_uint64_shift_right(v___y_642_, v___x_643_);
v_fold_645_ = lean_uint64_xor(v___y_642_, v___x_644_);
v___x_646_ = 16ULL;
v___x_647_ = lean_uint64_shift_right(v_fold_645_, v___x_646_);
v___x_648_ = lean_uint64_xor(v_fold_645_, v___x_647_);
v___x_649_ = lean_uint64_to_usize(v___x_648_);
v___x_650_ = lean_usize_of_nat(v___x_640_);
v___x_651_ = ((size_t)1ULL);
v___x_652_ = lean_usize_sub(v___x_650_, v___x_651_);
v___x_653_ = lean_usize_land(v___x_649_, v___x_652_);
v___x_654_ = lean_array_uget_borrowed(v_x_632_, v___x_653_);
lean_inc(v___x_654_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 2, v___x_654_);
v___x_656_ = v___x_638_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_key_634_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_value_635_);
lean_ctor_set(v_reuseFailAlloc_659_, 2, v___x_654_);
v___x_656_ = v_reuseFailAlloc_659_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
lean_object* v___x_657_; 
v___x_657_ = lean_array_uset(v_x_632_, v___x_653_, v___x_656_);
v_x_632_ = v___x_657_;
v_x_633_ = v_tail_636_;
goto _start;
}
}
}
}
else
{
return v_x_632_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(lean_object* v_i_663_, lean_object* v_source_664_, lean_object* v_target_665_){
_start:
{
lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = lean_array_get_size(v_source_664_);
v___x_667_ = lean_nat_dec_lt(v_i_663_, v___x_666_);
if (v___x_667_ == 0)
{
lean_dec_ref(v_source_664_);
lean_dec(v_i_663_);
return v_target_665_;
}
else
{
lean_object* v_xs_668_; lean_object* v_es_669_; lean_object* v___x_670_; lean_object* v_source_671_; lean_object* v_target_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v_xs_668_ = lean_ensure_exclusive_array(v_source_664_);
v_es_669_ = lean_array_fget_borrowed(v_xs_668_, v_i_663_);
v___x_670_ = lean_box(0);
v_source_671_ = lean_array_fset_exclusive_no_dec(v_xs_668_, v_i_663_, v___x_670_);
v_target_672_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_target_665_, v_es_669_);
v___x_673_ = lean_unsigned_to_nat(1u);
v___x_674_ = lean_nat_add(v_i_663_, v___x_673_);
lean_dec(v_i_663_);
v_i_663_ = v___x_674_;
v_source_664_ = v_source_671_;
v_target_665_ = v_target_672_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(lean_object* v_data_676_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v_nbuckets_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_677_ = lean_array_get_size(v_data_676_);
v___x_678_ = lean_unsigned_to_nat(2u);
v_nbuckets_679_ = lean_nat_mul(v___x_677_, v___x_678_);
v___x_680_ = lean_unsigned_to_nat(0u);
v___x_681_ = lean_box(0);
v___x_682_ = lean_mk_array(v_nbuckets_679_, v___x_681_);
v___x_683_ = lean_array_propagate_mark(v_data_676_, v___x_682_);
v___x_684_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v___x_680_, v_data_676_, v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(lean_object* v_a_685_, lean_object* v_x_686_){
_start:
{
if (!lean_is_scalar(v_x_686_))
{
lean_object* v_key_688_; lean_object* v_tail_689_; uint8_t v___x_690_; 
v_key_688_ = lean_ctor_get(v_x_686_, 0);
v_tail_689_ = lean_ctor_get(v_x_686_, 2);
v___x_690_ = lean_name_eq(v_key_688_, v_a_685_);
if (v___x_690_ == 0)
{
v_x_686_ = v_tail_689_;
goto _start;
}
else
{
return v___x_690_;
}
}
else
{
uint8_t v___x_687_; 
v___x_687_ = 0;
return v___x_687_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_692_, lean_object* v_x_693_){
_start:
{
uint8_t v_res_694_; lean_object* v_r_695_; 
v_res_694_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_692_, v_x_693_);
lean_dec(v_x_693_);
lean_dec(v_a_692_);
v_r_695_ = lean_box(v_res_694_);
return v_r_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(lean_object* v_m_696_, lean_object* v_a_697_, lean_object* v_b_698_){
_start:
{
lean_object* v_size_699_; lean_object* v_buckets_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_746_; 
v_size_699_ = lean_ctor_get(v_m_696_, 0);
v_buckets_700_ = lean_ctor_get(v_m_696_, 1);
v_isSharedCheck_746_ = !lean_is_exclusive(v_m_696_);
if (v_isSharedCheck_746_ == 0)
{
v___x_702_ = v_m_696_;
v_isShared_703_ = v_isSharedCheck_746_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_buckets_700_);
lean_inc(v_size_699_);
lean_dec(v_m_696_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_746_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_704_; uint64_t v___y_706_; 
v___x_704_ = lean_array_get_size(v_buckets_700_);
if (lean_obj_tag(v_a_697_) == 0)
{
uint64_t v___x_744_; 
v___x_744_ = 1723ULL;
v___y_706_ = v___x_744_;
goto v___jp_705_;
}
else
{
uint64_t v_hash_745_; 
v_hash_745_ = lean_ctor_get_uint64(v_a_697_, sizeof(void*)*2);
v___y_706_ = v_hash_745_;
goto v___jp_705_;
}
v___jp_705_:
{
uint64_t v___x_707_; uint64_t v___x_708_; uint64_t v_fold_709_; uint64_t v___x_710_; uint64_t v___x_711_; uint64_t v___x_712_; size_t v___x_713_; size_t v___x_714_; size_t v___x_715_; size_t v___x_716_; size_t v___x_717_; lean_object* v_bkt_718_; uint8_t v___x_719_; 
v___x_707_ = 32ULL;
v___x_708_ = lean_uint64_shift_right(v___y_706_, v___x_707_);
v_fold_709_ = lean_uint64_xor(v___y_706_, v___x_708_);
v___x_710_ = 16ULL;
v___x_711_ = lean_uint64_shift_right(v_fold_709_, v___x_710_);
v___x_712_ = lean_uint64_xor(v_fold_709_, v___x_711_);
v___x_713_ = lean_uint64_to_usize(v___x_712_);
v___x_714_ = lean_usize_of_nat(v___x_704_);
v___x_715_ = ((size_t)1ULL);
v___x_716_ = lean_usize_sub(v___x_714_, v___x_715_);
v___x_717_ = lean_usize_land(v___x_713_, v___x_716_);
v_bkt_718_ = lean_array_uget_borrowed(v_buckets_700_, v___x_717_);
v___x_719_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_697_, v_bkt_718_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; lean_object* v_size_x27_721_; lean_object* v___x_722_; lean_object* v_buckets_x27_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v___x_720_ = lean_unsigned_to_nat(1u);
v_size_x27_721_ = lean_nat_add(v_size_699_, v___x_720_);
lean_dec(v_size_699_);
lean_inc(v_bkt_718_);
v___x_722_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_722_, 0, v_a_697_);
lean_ctor_set(v___x_722_, 1, v_b_698_);
lean_ctor_set(v___x_722_, 2, v_bkt_718_);
v_buckets_x27_723_ = lean_array_uset(v_buckets_700_, v___x_717_, v___x_722_);
v___x_724_ = lean_unsigned_to_nat(4u);
v___x_725_ = lean_nat_mul(v_size_x27_721_, v___x_724_);
v___x_726_ = lean_unsigned_to_nat(3u);
v___x_727_ = lean_nat_div(v___x_725_, v___x_726_);
lean_dec(v___x_725_);
v___x_728_ = lean_array_get_size(v_buckets_x27_723_);
v___x_729_ = lean_nat_dec_le(v___x_727_, v___x_728_);
lean_dec(v___x_727_);
if (v___x_729_ == 0)
{
lean_object* v_val_730_; lean_object* v___x_732_; 
v_val_730_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_buckets_x27_723_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 1, v_val_730_);
lean_ctor_set(v___x_702_, 0, v_size_x27_721_);
v___x_732_ = v___x_702_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_size_x27_721_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_val_730_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
else
{
lean_object* v___x_735_; 
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 1, v_buckets_x27_723_);
lean_ctor_set(v___x_702_, 0, v_size_x27_721_);
v___x_735_ = v___x_702_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_size_x27_721_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_buckets_x27_723_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
else
{
lean_object* v___x_737_; lean_object* v_buckets_x27_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_742_; 
lean_inc(v_bkt_718_);
v___x_737_ = lean_box(0);
v_buckets_x27_738_ = lean_array_uset(v_buckets_700_, v___x_717_, v___x_737_);
v___x_739_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_697_, v_b_698_, v_bkt_718_);
v___x_740_ = lean_array_uset(v_buckets_x27_738_, v___x_717_, v___x_739_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 1, v___x_740_);
v___x_742_ = v___x_702_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_size_699_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___x_740_);
v___x_742_ = v_reuseFailAlloc_743_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
return v___x_742_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(lean_object* v_x_747_, lean_object* v_x_748_, lean_object* v_x_749_, lean_object* v_x_750_){
_start:
{
lean_object* v_ks_751_; lean_object* v_vs_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_776_; 
v_ks_751_ = lean_ctor_get(v_x_747_, 0);
v_vs_752_ = lean_ctor_get(v_x_747_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v_x_747_);
if (v_isSharedCheck_776_ == 0)
{
v___x_754_ = v_x_747_;
v_isShared_755_ = v_isSharedCheck_776_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_vs_752_);
lean_inc(v_ks_751_);
lean_dec(v_x_747_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_776_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_756_; uint8_t v___x_757_; 
v___x_756_ = lean_array_get_size(v_ks_751_);
v___x_757_ = lean_nat_dec_lt(v_x_748_, v___x_756_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_761_; 
lean_dec(v_x_748_);
v___x_758_ = lean_array_push(v_ks_751_, v_x_749_);
v___x_759_ = lean_array_push(v_vs_752_, v_x_750_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 1, v___x_759_);
lean_ctor_set(v___x_754_, 0, v___x_758_);
v___x_761_ = v___x_754_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v___x_759_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
else
{
lean_object* v_k_x27_763_; uint8_t v___x_764_; 
v_k_x27_763_ = lean_array_fget_borrowed(v_ks_751_, v_x_748_);
v___x_764_ = lean_name_eq(v_x_749_, v_k_x27_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_766_; 
if (v_isShared_755_ == 0)
{
v___x_766_ = v___x_754_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_ks_751_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_vs_752_);
v___x_766_ = v_reuseFailAlloc_770_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_767_ = lean_unsigned_to_nat(1u);
v___x_768_ = lean_nat_add(v_x_748_, v___x_767_);
lean_dec(v_x_748_);
v_x_747_ = v___x_766_;
v_x_748_ = v___x_768_;
goto _start;
}
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_771_ = lean_array_fset(v_ks_751_, v_x_748_, v_x_749_);
v___x_772_ = lean_array_fset(v_vs_752_, v_x_748_, v_x_750_);
lean_dec(v_x_748_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 1, v___x_772_);
lean_ctor_set(v___x_754_, 0, v___x_771_);
v___x_774_ = v___x_754_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v___x_772_);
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
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(lean_object* v_n_777_, lean_object* v_k_778_, lean_object* v_v_779_){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_780_ = lean_unsigned_to_nat(0u);
v___x_781_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_n_777_, v___x_780_, v_k_778_, v_v_779_);
return v___x_781_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_782_; 
v___x_782_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(lean_object* v_x_783_, size_t v_x_784_, size_t v_x_785_, lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
if (lean_ptr_tag(v_x_783_) == 0)
{
lean_object* v_es_788_; size_t v___x_789_; size_t v___x_790_; lean_object* v_j_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v_es_788_ = lean_ctor_get(v_x_783_, 0);
v___x_789_ = ((size_t)31ULL);
v___x_790_ = lean_usize_land(v_x_784_, v___x_789_);
v_j_791_ = lean_usize_to_nat(v___x_790_);
v___x_792_ = lean_array_get_size(v_es_788_);
v___x_793_ = lean_nat_dec_lt(v_j_791_, v___x_792_);
if (v___x_793_ == 0)
{
lean_dec(v_j_791_);
lean_dec(v_x_787_);
lean_dec(v_x_786_);
return v_x_783_;
}
else
{
lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_833_; 
lean_inc_ref(v_es_788_);
v_isSharedCheck_833_ = !lean_is_exclusive(v_x_783_);
if (v_isSharedCheck_833_ == 0)
{
lean_object* v_unused_834_; 
v_unused_834_ = lean_ctor_get(v_x_783_, 0);
lean_dec(v_unused_834_);
v___x_795_ = v_x_783_;
v_isShared_796_ = v_isSharedCheck_833_;
goto v_resetjp_794_;
}
else
{
lean_dec(v_x_783_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_833_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v_xs_797_; lean_object* v_v_798_; lean_object* v___x_799_; lean_object* v_xs_x27_800_; lean_object* v___y_802_; 
v_xs_797_ = lean_ensure_exclusive_array(v_es_788_);
v_v_798_ = lean_array_fget_borrowed(v_xs_797_, v_j_791_);
v___x_799_ = lean_box(0);
v_xs_x27_800_ = lean_array_fset_exclusive_no_dec(v_xs_797_, v_j_791_, v___x_799_);
switch(lean_obj_tag(v_v_798_))
{
case 0:
{
lean_object* v_key_807_; lean_object* v_val_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_818_; 
v_key_807_ = lean_ctor_get(v_v_798_, 0);
v_val_808_ = lean_ctor_get(v_v_798_, 1);
v_isSharedCheck_818_ = !lean_is_exclusive(v_v_798_);
if (v_isSharedCheck_818_ == 0)
{
v___x_810_ = v_v_798_;
v_isShared_811_ = v_isSharedCheck_818_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_val_808_);
lean_inc(v_key_807_);
lean_dec(v_v_798_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_818_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
uint8_t v___x_812_; 
v___x_812_ = lean_name_eq(v_x_786_, v_key_807_);
if (v___x_812_ == 0)
{
lean_object* v___x_813_; lean_object* v___x_814_; 
lean_del_object(v___x_810_);
v___x_813_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_807_, v_val_808_, v_x_786_, v_x_787_);
v___x_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
v___y_802_ = v___x_814_;
goto v___jp_801_;
}
else
{
lean_object* v___x_816_; 
lean_dec(v_val_808_);
lean_dec(v_key_807_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v_x_787_);
lean_ctor_set(v___x_810_, 0, v_x_786_);
v___x_816_ = v___x_810_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_x_786_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_x_787_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
v___y_802_ = v___x_816_;
goto v___jp_801_;
}
}
}
}
case 1:
{
lean_object* v_node_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_831_; 
v_node_819_ = lean_ctor_get(v_v_798_, 0);
v_isSharedCheck_831_ = !lean_is_exclusive(v_v_798_);
if (v_isSharedCheck_831_ == 0)
{
v___x_821_ = v_v_798_;
v_isShared_822_ = v_isSharedCheck_831_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_node_819_);
lean_dec(v_v_798_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_831_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
size_t v___x_823_; size_t v___x_824_; size_t v___x_825_; size_t v___x_826_; lean_object* v___x_827_; lean_object* v___x_829_; 
v___x_823_ = ((size_t)5ULL);
v___x_824_ = lean_usize_shift_right(v_x_784_, v___x_823_);
v___x_825_ = ((size_t)1ULL);
v___x_826_ = lean_usize_add(v_x_785_, v___x_825_);
v___x_827_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_node_819_, v___x_824_, v___x_826_, v_x_786_, v_x_787_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 0, v___x_827_);
v___x_829_ = v___x_821_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_827_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
v___y_802_ = v___x_829_;
goto v___jp_801_;
}
}
}
case 2:
{
lean_object* v___x_832_; 
v___x_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_832_, 0, v_x_786_);
lean_ctor_set(v___x_832_, 1, v_x_787_);
v___y_802_ = v___x_832_;
goto v___jp_801_;
}
default: LEAN_UNREACHABLE();
}
v___jp_801_:
{
lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_803_ = lean_array_fset(v_xs_x27_800_, v_j_791_, v___y_802_);
lean_dec(v_j_791_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v___x_803_);
v___x_805_ = v___x_795_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_803_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
}
else
{
lean_object* v_ks_835_; lean_object* v_vs_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_854_; 
v_ks_835_ = lean_ctor_get(v_x_783_, 0);
v_vs_836_ = lean_ctor_get(v_x_783_, 1);
v_isSharedCheck_854_ = !lean_is_exclusive(v_x_783_);
if (v_isSharedCheck_854_ == 0)
{
v___x_838_ = v_x_783_;
v_isShared_839_ = v_isSharedCheck_854_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_vs_836_);
lean_inc(v_ks_835_);
lean_dec(v_x_783_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_854_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_841_; 
if (v_isShared_839_ == 0)
{
v___x_841_ = v___x_838_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_ks_835_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_vs_836_);
v___x_841_ = v_reuseFailAlloc_853_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
lean_object* v_newNode_842_; size_t v___x_843_; uint8_t v___x_844_; 
v_newNode_842_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v___x_841_, v_x_786_, v_x_787_);
v___x_843_ = ((size_t)7ULL);
v___x_844_ = lean_usize_dec_le(v___x_843_, v_x_785_);
if (v___x_844_ == 0)
{
lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_845_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_842_);
v___x_846_ = lean_unsigned_to_nat(4u);
v___x_847_ = lean_nat_dec_lt(v___x_845_, v___x_846_);
lean_dec(v___x_845_);
if (v___x_847_ == 0)
{
lean_object* v_ks_848_; lean_object* v_vs_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v_ks_848_ = lean_ctor_get(v_newNode_842_, 0);
lean_inc_ref(v_ks_848_);
v_vs_849_ = lean_ctor_get(v_newNode_842_, 1);
lean_inc_ref(v_vs_849_);
lean_dec_ref(v_newNode_842_);
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_852_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_x_785_, v_ks_848_, v_vs_849_, v___x_850_, v___x_851_);
lean_dec_ref(v_vs_849_);
lean_dec_ref(v_ks_848_);
return v___x_852_;
}
else
{
return v_newNode_842_;
}
}
else
{
return v_newNode_842_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(size_t v_depth_855_, lean_object* v_keys_856_, lean_object* v_vals_857_, lean_object* v_i_858_, lean_object* v_entries_859_){
_start:
{
lean_object* v___x_860_; uint8_t v___x_861_; 
v___x_860_ = lean_array_get_size(v_keys_856_);
v___x_861_ = lean_nat_dec_lt(v_i_858_, v___x_860_);
if (v___x_861_ == 0)
{
lean_dec(v_i_858_);
return v_entries_859_;
}
else
{
lean_object* v_k_862_; lean_object* v_v_863_; uint64_t v___y_865_; 
v_k_862_ = lean_array_fget_borrowed(v_keys_856_, v_i_858_);
v_v_863_ = lean_array_fget_borrowed(v_vals_857_, v_i_858_);
if (lean_obj_tag(v_k_862_) == 0)
{
uint64_t v___x_876_; 
v___x_876_ = 1723ULL;
v___y_865_ = v___x_876_;
goto v___jp_864_;
}
else
{
uint64_t v_hash_877_; 
v_hash_877_ = lean_ctor_get_uint64(v_k_862_, sizeof(void*)*2);
v___y_865_ = v_hash_877_;
goto v___jp_864_;
}
v___jp_864_:
{
size_t v_h_866_; size_t v___x_867_; lean_object* v___x_868_; size_t v___x_869_; size_t v___x_870_; size_t v___x_871_; size_t v_h_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v_h_866_ = lean_uint64_to_usize(v___y_865_);
v___x_867_ = ((size_t)5ULL);
v___x_868_ = lean_unsigned_to_nat(1u);
v___x_869_ = ((size_t)1ULL);
v___x_870_ = lean_usize_sub(v_depth_855_, v___x_869_);
v___x_871_ = lean_usize_mul(v___x_867_, v___x_870_);
v_h_872_ = lean_usize_shift_right(v_h_866_, v___x_871_);
v___x_873_ = lean_nat_add(v_i_858_, v___x_868_);
lean_dec(v_i_858_);
lean_inc(v_v_863_);
lean_inc(v_k_862_);
v___x_874_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_entries_859_, v_h_872_, v_depth_855_, v_k_862_, v_v_863_);
v_i_858_ = v___x_873_;
v_entries_859_ = v___x_874_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_depth_878_, lean_object* v_keys_879_, lean_object* v_vals_880_, lean_object* v_i_881_, lean_object* v_entries_882_){
_start:
{
size_t v_depth_boxed_883_; lean_object* v_res_884_; 
v_depth_boxed_883_ = lean_unbox_usize(v_depth_878_);
lean_dec(v_depth_878_);
v_res_884_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_boxed_883_, v_keys_879_, v_vals_880_, v_i_881_, v_entries_882_);
lean_dec_ref(v_vals_880_);
lean_dec_ref(v_keys_879_);
return v_res_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_885_, lean_object* v_x_886_, lean_object* v_x_887_, lean_object* v_x_888_, lean_object* v_x_889_){
_start:
{
size_t v_x_1393__boxed_890_; size_t v_x_1394__boxed_891_; lean_object* v_res_892_; 
v_x_1393__boxed_890_ = lean_unbox_usize(v_x_886_);
lean_dec(v_x_886_);
v_x_1394__boxed_891_ = lean_unbox_usize(v_x_887_);
lean_dec(v_x_887_);
v_res_892_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_885_, v_x_1393__boxed_890_, v_x_1394__boxed_891_, v_x_888_, v_x_889_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(lean_object* v_x_893_, lean_object* v_x_894_, lean_object* v_x_895_){
_start:
{
uint64_t v___y_897_; 
if (lean_obj_tag(v_x_894_) == 0)
{
uint64_t v___x_901_; 
v___x_901_ = 1723ULL;
v___y_897_ = v___x_901_;
goto v___jp_896_;
}
else
{
uint64_t v_hash_902_; 
v_hash_902_ = lean_ctor_get_uint64(v_x_894_, sizeof(void*)*2);
v___y_897_ = v_hash_902_;
goto v___jp_896_;
}
v___jp_896_:
{
size_t v___x_898_; size_t v___x_899_; lean_object* v___x_900_; 
v___x_898_ = lean_uint64_to_usize(v___y_897_);
v___x_899_ = ((size_t)1ULL);
v___x_900_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_893_, v___x_898_, v___x_899_, v_x_894_, v_x_895_);
return v___x_900_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(lean_object* v_x_903_, lean_object* v_x_904_, lean_object* v_x_905_){
_start:
{
uint8_t v_stage_u2081_906_; 
v_stage_u2081_906_ = lean_ctor_get_uint8(v_x_903_, sizeof(void*)*2);
if (v_stage_u2081_906_ == 0)
{
lean_object* v_map_u2081_907_; lean_object* v_map_u2082_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_916_; 
v_map_u2081_907_ = lean_ctor_get(v_x_903_, 0);
v_map_u2082_908_ = lean_ctor_get(v_x_903_, 1);
v_isSharedCheck_916_ = !lean_is_exclusive(v_x_903_);
if (v_isSharedCheck_916_ == 0)
{
v___x_910_ = v_x_903_;
v_isShared_911_ = v_isSharedCheck_916_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_map_u2082_908_);
lean_inc(v_map_u2081_907_);
lean_dec(v_x_903_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_916_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_912_; lean_object* v___x_914_; 
v___x_912_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_map_u2082_908_, v_x_904_, v_x_905_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 1, v___x_912_);
v___x_914_ = v___x_910_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v_map_u2081_907_);
lean_ctor_set(v_reuseFailAlloc_915_, 1, v___x_912_);
lean_ctor_set_uint8(v_reuseFailAlloc_915_, sizeof(void*)*2, v_stage_u2081_906_);
v___x_914_ = v_reuseFailAlloc_915_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
return v___x_914_;
}
}
}
else
{
lean_object* v_map_u2081_917_; lean_object* v_map_u2082_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_926_; 
v_map_u2081_917_ = lean_ctor_get(v_x_903_, 0);
v_map_u2082_918_ = lean_ctor_get(v_x_903_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v_x_903_);
if (v_isSharedCheck_926_ == 0)
{
v___x_920_ = v_x_903_;
v_isShared_921_ = v_isSharedCheck_926_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_map_u2082_918_);
lean_inc(v_map_u2081_917_);
lean_dec(v_x_903_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_926_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v___x_924_; 
v___x_922_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_map_u2081_917_, v_x_904_, v_x_905_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v___x_922_);
v___x_924_ = v___x_920_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v___x_922_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_map_u2082_918_);
lean_ctor_set_uint8(v_reuseFailAlloc_925_, sizeof(void*)*2, v_stage_u2081_906_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_927_ = lean_unsigned_to_nat(32u);
v___x_928_ = lean_mk_empty_array_with_capacity(v___x_927_);
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
return v___x_929_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1(void){
_start:
{
size_t v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_930_ = ((size_t)5ULL);
v___x_931_ = lean_unsigned_to_nat(0u);
v___x_932_ = lean_unsigned_to_nat(32u);
v___x_933_ = lean_mk_empty_array_with_capacity(v___x_932_);
v___x_934_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0);
v___x_935_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_935_, 0, v___x_934_);
lean_ctor_set(v___x_935_, 1, v___x_933_);
lean_ctor_set(v___x_935_, 2, v___x_931_);
lean_ctor_set(v___x_935_, 3, v___x_931_);
lean_ctor_set_usize(v___x_935_, 4, v___x_930_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(lean_object* v_scopedEntries_936_, lean_object* v_ns_937_, lean_object* v_b_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_936_, v_ns_937_);
if (!lean_is_scalar(v___x_939_))
{
lean_object* v_val_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v_val_943_ = lean_ctor_get(v___x_939_, 0);
lean_inc(v_val_943_);
lean_dec_ref_known(v___x_939_, 1);
v___x_944_ = l_Lean_PersistentArray_push___redArg(v_val_943_, v_b_938_);
v___x_945_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_936_, v_ns_937_, v___x_944_);
return v___x_945_;
}
else
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_940_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1);
v___x_941_ = l_Lean_PersistentArray_push___redArg(v___x_940_, v_b_938_);
v___x_942_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_936_, v_ns_937_, v___x_941_);
return v___x_942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert(lean_object* v_00_u03b2_946_, lean_object* v_scopedEntries_947_, lean_object* v_ns_948_, lean_object* v_b_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_947_, v_ns_948_, v_b_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(lean_object* v_00_u03b2_951_, lean_object* v_x_952_, lean_object* v_x_953_){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_952_, v_x_953_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___boxed(lean_object* v_00_u03b2_955_, lean_object* v_x_956_, lean_object* v_x_957_){
_start:
{
lean_object* v_res_958_; 
v_res_958_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(v_00_u03b2_955_, v_x_956_, v_x_957_);
lean_dec(v_x_957_);
lean_dec_ref(v_x_956_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1(lean_object* v_00_u03b2_959_, lean_object* v_x_960_, lean_object* v_x_961_, lean_object* v_x_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_x_960_, v_x_961_, v_x_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(lean_object* v_00_u03b2_964_, lean_object* v_x_965_, lean_object* v_x_966_){
_start:
{
lean_object* v___x_967_; 
v___x_967_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_965_, v_x_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_968_, lean_object* v_x_969_, lean_object* v_x_970_){
_start:
{
lean_object* v_res_971_; 
v_res_971_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(v_00_u03b2_968_, v_x_969_, v_x_970_);
lean_dec(v_x_970_);
lean_dec_ref(v_x_969_);
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(lean_object* v_00_u03b2_972_, lean_object* v_m_973_, lean_object* v_a_974_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_973_, v_a_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___boxed(lean_object* v_00_u03b2_976_, lean_object* v_m_977_, lean_object* v_a_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(v_00_u03b2_976_, v_m_977_, v_a_978_);
lean_dec(v_a_978_);
lean_dec_ref(v_m_977_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3(lean_object* v_00_u03b2_980_, lean_object* v_x_981_, lean_object* v_x_982_, lean_object* v_x_983_){
_start:
{
lean_object* v___x_984_; 
v___x_984_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_x_981_, v_x_982_, v_x_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4(lean_object* v_00_u03b2_985_, lean_object* v_m_986_, lean_object* v_a_987_, lean_object* v_b_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_m_986_, v_a_987_, v_b_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_990_, lean_object* v_x_991_, size_t v_x_992_, lean_object* v_x_993_){
_start:
{
lean_object* v___x_994_; 
v___x_994_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_991_, v_x_992_, v_x_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_995_, lean_object* v_x_996_, lean_object* v_x_997_, lean_object* v_x_998_){
_start:
{
size_t v_x_1696__boxed_999_; lean_object* v_res_1000_; 
v_x_1696__boxed_999_ = lean_unbox_usize(v_x_997_);
lean_dec(v_x_997_);
v_res_1000_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(v_00_u03b2_995_, v_x_996_, v_x_1696__boxed_999_, v_x_998_);
lean_dec(v_x_998_);
lean_dec_ref(v_x_996_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1001_, lean_object* v_a_1002_, lean_object* v_x_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_1002_, v_x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1005_, lean_object* v_a_1006_, lean_object* v_x_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(v_00_u03b2_1005_, v_a_1006_, v_x_1007_);
lean_dec(v_x_1007_);
lean_dec(v_a_1006_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1009_, lean_object* v_x_1010_, size_t v_x_1011_, size_t v_x_1012_, lean_object* v_x_1013_, lean_object* v_x_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_1010_, v_x_1011_, v_x_1012_, v_x_1013_, v_x_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1016_, lean_object* v_x_1017_, lean_object* v_x_1018_, lean_object* v_x_1019_, lean_object* v_x_1020_, lean_object* v_x_1021_){
_start:
{
size_t v_x_1712__boxed_1022_; size_t v_x_1713__boxed_1023_; lean_object* v_res_1024_; 
v_x_1712__boxed_1022_ = lean_unbox_usize(v_x_1018_);
lean_dec(v_x_1018_);
v_x_1713__boxed_1023_ = lean_unbox_usize(v_x_1019_);
lean_dec(v_x_1019_);
v_res_1024_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(v_00_u03b2_1016_, v_x_1017_, v_x_1712__boxed_1022_, v_x_1713__boxed_1023_, v_x_1020_, v_x_1021_);
return v_res_1024_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_1025_, lean_object* v_a_1026_, lean_object* v_x_1027_){
_start:
{
uint8_t v___x_1028_; 
v___x_1028_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_1026_, v_x_1027_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_1029_, lean_object* v_a_1030_, lean_object* v_x_1031_){
_start:
{
uint8_t v_res_1032_; lean_object* v_r_1033_; 
v_res_1032_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(v_00_u03b2_1029_, v_a_1030_, v_x_1031_);
lean_dec(v_x_1031_);
lean_dec(v_a_1030_);
v_r_1033_ = lean_box(v_res_1032_);
return v_r_1033_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_1034_, lean_object* v_data_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_data_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_, lean_object* v_x_1040_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_1038_, v_b_1039_, v_x_1040_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1042_, lean_object* v_keys_1043_, lean_object* v_vals_1044_, lean_object* v_heq_1045_, lean_object* v_k_1046_, lean_object* v_miss_1047_, size_t v_i_1048_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_1043_, v_vals_1044_, v_k_1046_, v_miss_1047_, v_i_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1050_, lean_object* v_keys_1051_, lean_object* v_vals_1052_, lean_object* v_heq_1053_, lean_object* v_k_1054_, lean_object* v_miss_1055_, lean_object* v_i_1056_){
_start:
{
size_t v_i_boxed_1057_; lean_object* v_res_1058_; 
v_i_boxed_1057_ = lean_unbox_usize(v_i_1056_);
lean_dec(v_i_1056_);
v_res_1058_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1050_, v_keys_1051_, v_vals_1052_, v_heq_1053_, v_k_1054_, v_miss_1055_, v_i_boxed_1057_);
lean_dec(v_miss_1055_);
lean_dec(v_k_1054_);
lean_dec_ref(v_vals_1052_);
lean_dec_ref(v_keys_1051_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8(lean_object* v_00_u03b2_1059_, lean_object* v_n_1060_, lean_object* v_k_1061_, lean_object* v_v_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v_n_1060_, v_k_1061_, v_v_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_1064_, size_t v_depth_1065_, lean_object* v_keys_1066_, lean_object* v_vals_1067_, lean_object* v_heq_1068_, lean_object* v_i_1069_, lean_object* v_entries_1070_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_1065_, v_keys_1066_, v_vals_1067_, v_i_1069_, v_entries_1070_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___boxed(lean_object* v_00_u03b2_1072_, lean_object* v_depth_1073_, lean_object* v_keys_1074_, lean_object* v_vals_1075_, lean_object* v_heq_1076_, lean_object* v_i_1077_, lean_object* v_entries_1078_){
_start:
{
size_t v_depth_boxed_1079_; lean_object* v_res_1080_; 
v_depth_boxed_1079_ = lean_unbox_usize(v_depth_1073_);
lean_dec(v_depth_1073_);
v_res_1080_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(v_00_u03b2_1072_, v_depth_boxed_1079_, v_keys_1074_, v_vals_1075_, v_heq_1076_, v_i_1077_, v_entries_1078_);
lean_dec_ref(v_vals_1075_);
lean_dec_ref(v_keys_1074_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13(lean_object* v_00_u03b2_1081_, lean_object* v_i_1082_, lean_object* v_source_1083_, lean_object* v_target_1084_){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v_i_1082_, v_source_1083_, v_target_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1086_, lean_object* v_x_1087_, lean_object* v_x_1088_, lean_object* v_x_1089_, lean_object* v_x_1090_){
_start:
{
lean_object* v___x_1091_; 
v___x_1091_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_x_1087_, v_x_1088_, v_x_1089_, v_x_1090_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15(lean_object* v_00_u03b2_1092_, lean_object* v_x_1093_, lean_object* v_x_1094_){
_start:
{
lean_object* v___x_1095_; 
v___x_1095_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_x_1093_, v_x_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(lean_object* v_descr_1096_, lean_object* v_a_1097_, lean_object* v_as_1098_, size_t v_sz_1099_, size_t v_i_1100_, lean_object* v_b_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_a_1105_; uint8_t v___x_1110_; 
v___x_1110_ = lean_usize_dec_lt(v_i_1100_, v_sz_1099_);
if (v___x_1110_ == 0)
{
uint8_t v_tag_1111_; 
lean_dec(v_a_1097_);
lean_dec_ref(v_descr_1096_);
v_tag_1111_ = 0;
struct lean_results_1 _res = {v_b_1101_, v_tag_1111_};
return _res;
}
else
{
lean_object* v_a_1112_; 
v_a_1112_ = lean_array_uget_borrowed(v_as_1098_, v_i_1100_);
if (lean_obj_tag(v_a_1112_) == 1)
{
lean_object* v_a_1113_; lean_object* v_a_1114_; lean_object* v_ofOLeanEntry_1115_; lean_object* v___x_1116_; 
v_a_1113_ = lean_ctor_get(v_a_1112_, 0);
v_a_1114_ = lean_ctor_get(v_a_1112_, 1);
v_ofOLeanEntry_1115_ = lean_ctor_get(v_descr_1096_, 2);
lean_inc_ref(v_ofOLeanEntry_1115_);
lean_inc_ref(v___y_1102_);
lean_inc(v_a_1114_);
lean_inc(v_a_1097_);
v___x_1116_ = lean_apply_4(v_ofOLeanEntry_1115_, v_a_1097_, v_a_1114_, v___y_1102_, lean_box(0));
if (lean_ptr_tag(v___x_1116_) == 0)
{
lean_object* v_a_1117_; lean_object* v___x_1118_; 
v_a_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_a_1117_);
lean_dec_ref_known(v___x_1116_, 1);
lean_inc(v_a_1113_);
v___x_1118_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1101_, v_a_1113_, v_a_1117_);
v_a_1105_ = v___x_1118_;
goto v___jp_1104_;
}
else
{
lean_object* v_a_1119_; uint8_t v_tag_1120_; 
lean_dec_ref(v_b_1101_);
lean_dec(v_a_1097_);
lean_dec_ref(v_descr_1096_);
v_a_1119_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_a_1119_);
lean_dec_ref_known(v___x_1116_, 1);
v_tag_1120_ = 1;
struct lean_results_1 _res = {v_a_1119_, v_tag_1120_};
return _res;
}
}
else
{
v_a_1105_ = v_b_1101_;
goto v___jp_1104_;
}
}
v___jp_1104_:
{
size_t v___x_1106_; size_t v___x_1107_; 
v___x_1106_ = ((size_t)1ULL);
v___x_1107_ = lean_usize_add(v_i_1100_, v___x_1106_);
v_i_1100_ = v___x_1107_;
v_b_1101_ = v_a_1105_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg___boxed(lean_object* v_descr_1121_, lean_object* v_a_1122_, lean_object* v_as_1123_, lean_object* v_sz_1124_, lean_object* v_i_1125_, lean_object* v_b_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
size_t v_sz_boxed_1129_; size_t v_i_boxed_1130_; lean_object* v_res_1131_; 
v_sz_boxed_1129_ = lean_unbox_usize(v_sz_1124_);
lean_dec(v_sz_1124_);
v_i_boxed_1130_ = lean_unbox_usize(v_i_1125_);
lean_dec(v_i_1125_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1121_, v_a_1122_, v_as_1123_, v_sz_boxed_1129_, v_i_boxed_1130_, v_b_1126_, v___y_1127_);
v_res_1131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1131_, 0, _res.v0);
}
lean_dec_ref(v___y_1127_);
lean_dec_ref(v_as_1123_);
return v_res_1131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(lean_object* v_descr_1132_, lean_object* v_a_1133_, lean_object* v_as_1134_, size_t v_sz_1135_, size_t v_i_1136_, lean_object* v_b_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_a_1141_; uint8_t v___x_1146_; 
v___x_1146_ = lean_usize_dec_lt(v_i_1136_, v_sz_1135_);
if (v___x_1146_ == 0)
{
uint8_t v_tag_1147_; 
lean_dec(v_a_1133_);
lean_dec_ref(v_descr_1132_);
v_tag_1147_ = 0;
struct lean_results_1 _res = {v_b_1137_, v_tag_1147_};
return _res;
}
else
{
lean_object* v_a_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v_a_1148_ = lean_array_uget_borrowed(v_as_1134_, v_i_1136_);
v___x_1149_ = lean_array_get_size(v_a_1148_);
v___x_1150_ = lean_unsigned_to_nat(0u);
v___x_1151_ = lean_nat_dec_eq(v___x_1149_, v___x_1150_);
if (v___x_1151_ == 0)
{
size_t v_sz_1152_; size_t v___x_1153_; lean_object* v___y_1154_; uint8_t v___y_1155_; 
v_sz_1152_ = lean_array_size(v_a_1148_);
v___x_1153_ = ((size_t)0ULL);
lean_inc(v_a_1133_);
lean_inc_ref(v_descr_1132_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1132_, v_a_1133_, v_a_1148_, v_sz_1152_, v___x_1153_, v_b_1137_, v___y_1138_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
v_a_1141_ = v___y_1154_;
goto v___jp_1140_;
}
else
{
lean_dec(v_a_1133_);
lean_dec_ref(v_descr_1132_);
struct lean_results_1 _res = {v___y_1154_, v___y_1155_};
return _res;
}
}
else
{
v_a_1141_ = v_b_1137_;
goto v___jp_1140_;
}
}
v___jp_1140_:
{
size_t v___x_1142_; size_t v___x_1143_; 
v___x_1142_ = ((size_t)1ULL);
v___x_1143_ = lean_usize_add(v_i_1136_, v___x_1142_);
v_i_1136_ = v___x_1143_;
v_b_1137_ = v_a_1141_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg___boxed(lean_object* v_descr_1156_, lean_object* v_a_1157_, lean_object* v_as_1158_, lean_object* v_sz_1159_, lean_object* v_i_1160_, lean_object* v_b_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
size_t v_sz_boxed_1164_; size_t v_i_boxed_1165_; lean_object* v_res_1166_; 
v_sz_boxed_1164_ = lean_unbox_usize(v_sz_1159_);
lean_dec(v_sz_1159_);
v_i_boxed_1165_ = lean_unbox_usize(v_i_1160_);
lean_dec(v_i_1160_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1156_, v_a_1157_, v_as_1158_, v_sz_boxed_1164_, v_i_boxed_1165_, v_b_1161_, v___y_1162_);
v_res_1166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1166_, 0, _res.v0);
}
lean_dec_ref(v___y_1162_);
lean_dec_ref(v_as_1158_);
return v_res_1166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedFn___redArg(lean_object* v_descr_1167_, lean_object* v_as_1168_, lean_object* v_a_1169_){
_start:
{
lean_object* v_finalizeImport_1171_; lean_object* v_importGlobals_1172_; lean_object* v___x_1173_; 
v_finalizeImport_1171_ = lean_ctor_get(v_descr_1167_, 6);
lean_inc(v_finalizeImport_1171_);
v_importGlobals_1172_ = lean_ctor_get(v_descr_1167_, 9);
lean_inc_ref(v_importGlobals_1172_);
lean_inc_ref(v_a_1169_);
lean_inc_ref(v_as_1168_);
v___x_1173_ = lean_apply_3(v_importGlobals_1172_, v_as_1168_, v_a_1169_, lean_box(0));
if (lean_ptr_tag(v___x_1173_) == 0)
{
lean_object* v_a_1174_; uint8_t v___x_1175_; lean_object* v___x_1176_; size_t v_sz_1177_; size_t v___x_1178_; lean_object* v___y_1179_; uint8_t v___y_1180_; 
v_a_1174_ = lean_ctor_get(v___x_1173_, 0);
lean_inc_n(v_a_1174_, 2);
lean_dec_ref_known(v___x_1173_, 1);
v___x_1175_ = 1;
v___x_1176_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1177_ = lean_array_size(v_as_1168_);
v___x_1178_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1167_, v_a_1174_, v_as_1168_, v_sz_1177_, v___x_1178_, v___x_1176_, v_a_1169_);
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
lean_dec_ref(v_as_1168_);
if (v___y_1180_ == 0)
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; uint8_t v_tag_1190_; 
v___x_1181_ = lean_apply_1(v_finalizeImport_1171_, v_a_1174_);
v___x_1182_ = lean_thunk_pure(v___x_1181_);
v___x_1183_ = l_Lean_NameSet_empty;
v___x_1184_ = 0;
v___x_1185_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1186_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1186_, 0, v___x_1182_);
lean_ctor_set(v___x_1186_, 1, v___x_1183_);
lean_ctor_set(v___x_1186_, 2, v___x_1185_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3, v___x_1175_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3 + 1, v___x_1184_);
v___x_1187_ = lean_box(0);
v___x_1188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1186_);
lean_ctor_set(v___x_1188_, 1, v___x_1187_);
v___x_1189_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v___y_1179_);
lean_ctor_set(v___x_1189_, 2, v___x_1187_);
v_tag_1190_ = 0;
struct lean_results_1 _res = {v___x_1189_, v_tag_1190_};
return _res;
}
else
{
uint8_t v_tag_1191_; 
lean_dec(v_a_1174_);
lean_dec(v_finalizeImport_1171_);
v_tag_1191_ = 1;
struct lean_results_1 _res = {v___y_1179_, v_tag_1191_};
return _res;
}
}
else
{
lean_object* v_a_1192_; uint8_t v_tag_1193_; 
lean_dec(v_finalizeImport_1171_);
lean_dec_ref(v_as_1168_);
lean_dec_ref(v_descr_1167_);
v_a_1192_ = lean_ctor_get(v___x_1173_, 0);
lean_inc(v_a_1192_);
lean_dec_ref_known(v___x_1173_, 1);
v_tag_1193_ = 1;
struct lean_results_1 _res = {v_a_1192_, v_tag_1193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(lean_object* v_descr_1194_, lean_object* v_as_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_){
_start:
{
lean_object* v_res_1198_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1194_, v_as_1195_, v_a_1196_);
v_res_1198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1198_, 0, _res.v0);
}
lean_dec_ref(v_a_1196_);
return v_res_1198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_addImportedFn(lean_object* v_00_u03b1_1199_, lean_object* v_00_u03b2_1200_, lean_object* v_00_u03c3_1201_, lean_object* v_descr_1202_, lean_object* v_as_1203_, lean_object* v_a_1204_){
_start:
{
return l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1202_, v_as_1203_, v_a_1204_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___boxed(lean_object* v_00_u03b1_1208_, lean_object* v_00_u03b2_1209_, lean_object* v_00_u03c3_1210_, lean_object* v_descr_1211_, lean_object* v_as_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_){
_start:
{
lean_object* v_res_1215_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_addImportedFn(v_00_u03b1_1208_, v_00_u03b2_1209_, v_00_u03c3_1210_, v_descr_1211_, v_as_1212_, v_a_1213_);
v_res_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1215_, 0, _res.v0);
}
lean_dec_ref(v_a_1213_);
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(lean_object* v_00_u03b1_1216_, lean_object* v_00_u03b2_1217_, lean_object* v_00_u03c3_1218_, lean_object* v_descr_1219_, lean_object* v_a_1220_, lean_object* v_as_1221_, size_t v_sz_1222_, size_t v_i_1223_, lean_object* v_b_1224_, lean_object* v___y_1225_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1219_, v_a_1220_, v_as_1221_, v_sz_1222_, v_i_1223_, v_b_1224_, v___y_1225_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___boxed(lean_object* v_00_u03b1_1229_, lean_object* v_00_u03b2_1230_, lean_object* v_00_u03c3_1231_, lean_object* v_descr_1232_, lean_object* v_a_1233_, lean_object* v_as_1234_, lean_object* v_sz_1235_, lean_object* v_i_1236_, lean_object* v_b_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
size_t v_sz_boxed_1240_; size_t v_i_boxed_1241_; lean_object* v_res_1242_; 
v_sz_boxed_1240_ = lean_unbox_usize(v_sz_1235_);
lean_dec(v_sz_1235_);
v_i_boxed_1241_ = lean_unbox_usize(v_i_1236_);
lean_dec(v_i_1236_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(v_00_u03b1_1229_, v_00_u03b2_1230_, v_00_u03c3_1231_, v_descr_1232_, v_a_1233_, v_as_1234_, v_sz_boxed_1240_, v_i_boxed_1241_, v_b_1237_, v___y_1238_);
v_res_1242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1242_, 0, _res.v0);
}
lean_dec_ref(v___y_1238_);
lean_dec_ref(v_as_1234_);
return v_res_1242_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(lean_object* v_00_u03b1_1243_, lean_object* v_00_u03b2_1244_, lean_object* v_00_u03c3_1245_, lean_object* v_descr_1246_, lean_object* v_a_1247_, lean_object* v_as_1248_, size_t v_sz_1249_, size_t v_i_1250_, lean_object* v_b_1251_, lean_object* v___y_1252_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1246_, v_a_1247_, v_as_1248_, v_sz_1249_, v_i_1250_, v_b_1251_, v___y_1252_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___boxed(lean_object* v_00_u03b1_1256_, lean_object* v_00_u03b2_1257_, lean_object* v_00_u03c3_1258_, lean_object* v_descr_1259_, lean_object* v_a_1260_, lean_object* v_as_1261_, lean_object* v_sz_1262_, lean_object* v_i_1263_, lean_object* v_b_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
size_t v_sz_boxed_1267_; size_t v_i_boxed_1268_; lean_object* v_res_1269_; 
v_sz_boxed_1267_ = lean_unbox_usize(v_sz_1262_);
lean_dec(v_sz_1262_);
v_i_boxed_1268_ = lean_unbox_usize(v_i_1263_);
lean_dec(v_i_1263_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(v_00_u03b1_1256_, v_00_u03b2_1257_, v_00_u03c3_1258_, v_descr_1259_, v_a_1260_, v_as_1261_, v_sz_boxed_1267_, v_i_boxed_1268_, v_b_1264_, v___y_1265_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec_ref(v___y_1265_);
lean_dec_ref(v_as_1261_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(lean_object* v_addImportedEntry_1270_, lean_object* v_as_1271_, size_t v_i_1272_, size_t v_stop_1273_, lean_object* v_b_1274_){
_start:
{
lean_object* v___y_1276_; uint8_t v___x_1280_; 
v___x_1280_ = lean_usize_dec_eq(v_i_1272_, v_stop_1273_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_array_uget_borrowed(v_as_1271_, v_i_1272_);
if (lean_obj_tag(v___x_1281_) == 0)
{
lean_object* v_a_1282_; lean_object* v___x_1283_; 
v_a_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_addImportedEntry_1270_);
lean_inc(v_a_1282_);
v___x_1283_ = lean_apply_2(v_addImportedEntry_1270_, v_b_1274_, v_a_1282_);
v___y_1276_ = v___x_1283_;
goto v___jp_1275_;
}
else
{
v___y_1276_ = v_b_1274_;
goto v___jp_1275_;
}
}
else
{
lean_dec(v_addImportedEntry_1270_);
return v_b_1274_;
}
v___jp_1275_:
{
size_t v___x_1277_; size_t v___x_1278_; 
v___x_1277_ = ((size_t)1ULL);
v___x_1278_ = lean_usize_add(v_i_1272_, v___x_1277_);
v_i_1272_ = v___x_1278_;
v_b_1274_ = v___y_1276_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg___boxed(lean_object* v_addImportedEntry_1284_, lean_object* v_as_1285_, lean_object* v_i_1286_, lean_object* v_stop_1287_, lean_object* v_b_1288_){
_start:
{
size_t v_i_boxed_1289_; size_t v_stop_boxed_1290_; lean_object* v_res_1291_; 
v_i_boxed_1289_ = lean_unbox_usize(v_i_1286_);
lean_dec(v_i_1286_);
v_stop_boxed_1290_ = lean_unbox_usize(v_stop_1287_);
lean_dec(v_stop_1287_);
v_res_1291_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1284_, v_as_1285_, v_i_boxed_1289_, v_stop_boxed_1290_, v_b_1288_);
lean_dec_ref(v_as_1285_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(lean_object* v_addImportedEntry_1292_, lean_object* v_as_1293_, size_t v_i_1294_, size_t v_stop_1295_, lean_object* v_b_1296_){
_start:
{
lean_object* v___y_1298_; uint8_t v___x_1302_; 
v___x_1302_ = lean_usize_dec_eq(v_i_1294_, v_stop_1295_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1303_ = lean_array_uget_borrowed(v_as_1293_, v_i_1294_);
v___x_1304_ = lean_unsigned_to_nat(0u);
v___x_1305_ = lean_array_get_size(v___x_1303_);
v___x_1306_ = lean_nat_dec_lt(v___x_1304_, v___x_1305_);
if (v___x_1306_ == 0)
{
v___y_1298_ = v_b_1296_;
goto v___jp_1297_;
}
else
{
size_t v___x_1307_; size_t v___x_1308_; lean_object* v___x_1309_; 
v___x_1307_ = ((size_t)0ULL);
v___x_1308_ = lean_usize_of_nat(v___x_1305_);
lean_inc(v_addImportedEntry_1292_);
v___x_1309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1292_, v___x_1303_, v___x_1307_, v___x_1308_, v_b_1296_);
v___y_1298_ = v___x_1309_;
goto v___jp_1297_;
}
}
else
{
lean_dec(v_addImportedEntry_1292_);
return v_b_1296_;
}
v___jp_1297_:
{
size_t v___x_1299_; size_t v___x_1300_; 
v___x_1299_ = ((size_t)1ULL);
v___x_1300_ = lean_usize_add(v_i_1294_, v___x_1299_);
v_i_1294_ = v___x_1300_;
v_b_1296_ = v___y_1298_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg___boxed(lean_object* v_addImportedEntry_1310_, lean_object* v_as_1311_, lean_object* v_i_1312_, lean_object* v_stop_1313_, lean_object* v_b_1314_){
_start:
{
size_t v_i_boxed_1315_; size_t v_stop_boxed_1316_; lean_object* v_res_1317_; 
v_i_boxed_1315_ = lean_unbox_usize(v_i_1312_);
lean_dec(v_i_1312_);
v_stop_boxed_1316_ = lean_unbox_usize(v_stop_1313_);
lean_dec(v_stop_1313_);
v_res_1317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1310_, v_as_1311_, v_i_boxed_1315_, v_stop_boxed_1316_, v_b_1314_);
lean_dec_ref(v_as_1311_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(lean_object* v_as_1318_, lean_object* v_finalizeImport_1319_, lean_object* v_initial_1320_, lean_object* v_addImportedEntry_1321_, lean_object* v_x_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v___x_1325_; 
v___x_1323_ = lean_unsigned_to_nat(0u);
v___x_1324_ = lean_array_get_size(v_as_1318_);
v___x_1325_ = lean_nat_dec_lt(v___x_1323_, v___x_1324_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1326_; 
lean_dec(v_addImportedEntry_1321_);
v___x_1326_ = lean_apply_1(v_finalizeImport_1319_, v_initial_1320_);
return v___x_1326_;
}
else
{
size_t v___x_1327_; size_t v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1327_ = ((size_t)0ULL);
v___x_1328_ = lean_usize_of_nat(v___x_1324_);
v___x_1329_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1321_, v_as_1318_, v___x_1327_, v___x_1328_, v_initial_1320_);
v___x_1330_ = lean_apply_1(v_finalizeImport_1319_, v___x_1329_);
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed(lean_object* v_as_1331_, lean_object* v_finalizeImport_1332_, lean_object* v_initial_1333_, lean_object* v_addImportedEntry_1334_, lean_object* v_x_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(v_as_1331_, v_finalizeImport_1332_, v_initial_1333_, v_addImportedEntry_1334_, v_x_1335_);
lean_dec_ref(v_as_1331_);
return v_res_1336_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(lean_object* v_as_1337_, size_t v_sz_1338_, size_t v_i_1339_, lean_object* v_b_1340_){
_start:
{
lean_object* v_a_1343_; uint8_t v___x_1348_; 
v___x_1348_ = lean_usize_dec_lt(v_i_1339_, v_sz_1338_);
if (v___x_1348_ == 0)
{
uint8_t v_tag_1349_; 
v_tag_1349_ = 0;
struct lean_results_1 _res = {v_b_1340_, v_tag_1349_};
return _res;
}
else
{
lean_object* v_a_1350_; 
v_a_1350_ = lean_array_uget_borrowed(v_as_1337_, v_i_1339_);
if (lean_obj_tag(v_a_1350_) == 1)
{
lean_object* v_a_1351_; lean_object* v_a_1352_; lean_object* v___x_1353_; 
v_a_1351_ = lean_ctor_get(v_a_1350_, 0);
v_a_1352_ = lean_ctor_get(v_a_1350_, 1);
lean_inc(v_a_1352_);
lean_inc(v_a_1351_);
v___x_1353_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1340_, v_a_1351_, v_a_1352_);
v_a_1343_ = v___x_1353_;
goto v___jp_1342_;
}
else
{
v_a_1343_ = v_b_1340_;
goto v___jp_1342_;
}
}
v___jp_1342_:
{
size_t v___x_1344_; size_t v___x_1345_; 
v___x_1344_ = ((size_t)1ULL);
v___x_1345_ = lean_usize_add(v_i_1339_, v___x_1344_);
v_i_1339_ = v___x_1345_;
v_b_1340_ = v_a_1343_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg___boxed(lean_object* v_as_1354_, lean_object* v_sz_1355_, lean_object* v_i_1356_, lean_object* v_b_1357_, lean_object* v___y_1358_){
_start:
{
size_t v_sz_boxed_1359_; size_t v_i_boxed_1360_; lean_object* v_res_1361_; 
v_sz_boxed_1359_ = lean_unbox_usize(v_sz_1355_);
lean_dec(v_sz_1355_);
v_i_boxed_1360_ = lean_unbox_usize(v_i_1356_);
lean_dec(v_i_1356_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1354_, v_sz_boxed_1359_, v_i_boxed_1360_, v_b_1357_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec_ref(v_as_1354_);
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(lean_object* v_as_1362_, size_t v_sz_1363_, size_t v_i_1364_, lean_object* v_b_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_a_1369_; uint8_t v___x_1374_; 
v___x_1374_ = lean_usize_dec_lt(v_i_1364_, v_sz_1363_);
if (v___x_1374_ == 0)
{
uint8_t v_tag_1375_; 
v_tag_1375_ = 0;
struct lean_results_1 _res = {v_b_1365_, v_tag_1375_};
return _res;
}
else
{
lean_object* v_a_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; uint8_t v___x_1379_; 
v_a_1376_ = lean_array_uget_borrowed(v_as_1362_, v_i_1364_);
v___x_1377_ = lean_array_get_size(v_a_1376_);
v___x_1378_ = lean_unsigned_to_nat(0u);
v___x_1379_ = lean_nat_dec_eq(v___x_1377_, v___x_1378_);
if (v___x_1379_ == 0)
{
size_t v_sz_1380_; size_t v___x_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
v_sz_1380_ = lean_array_size(v_a_1376_);
v___x_1381_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_a_1376_, v_sz_1380_, v___x_1381_, v_b_1365_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
v_a_1369_ = v___y_1382_;
goto v___jp_1368_;
}
else
{
struct lean_results_1 _res = {v___y_1382_, v___y_1383_};
return _res;
}
}
else
{
v_a_1369_ = v_b_1365_;
goto v___jp_1368_;
}
}
v___jp_1368_:
{
size_t v___x_1370_; size_t v___x_1371_; 
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1364_, v___x_1370_);
v_i_1364_ = v___x_1371_;
v_b_1365_ = v_a_1369_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg___boxed(lean_object* v_as_1384_, lean_object* v_sz_1385_, lean_object* v_i_1386_, lean_object* v_b_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
size_t v_sz_boxed_1390_; size_t v_i_boxed_1391_; lean_object* v_res_1392_; 
v_sz_boxed_1390_ = lean_unbox_usize(v_sz_1385_);
lean_dec(v_sz_1385_);
v_i_boxed_1391_ = lean_unbox_usize(v_i_1386_);
lean_dec(v_i_1386_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1384_, v_sz_boxed_1390_, v_i_boxed_1391_, v_b_1387_, v___y_1388_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec_ref(v___y_1388_);
lean_dec_ref(v_as_1384_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(lean_object* v_initial_1393_, lean_object* v_addImportedEntry_1394_, lean_object* v_finalizeImport_1395_, lean_object* v_as_1396_, lean_object* v_a_1397_){
_start:
{
lean_object* v___f_1399_; lean_object* v_state_1400_; uint8_t v___x_1401_; lean_object* v_scopedEntries_1402_; size_t v_sz_1403_; size_t v___x_1404_; lean_object* v___y_1405_; uint8_t v___y_1406_; 
lean_inc_ref(v_as_1396_);
v___f_1399_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1399_, 0, v_as_1396_);
lean_closure_set(v___f_1399_, 1, v_finalizeImport_1395_);
lean_closure_set(v___f_1399_, 2, v_initial_1393_);
lean_closure_set(v___f_1399_, 3, v_addImportedEntry_1394_);
v_state_1400_ = lean_mk_thunk(v___f_1399_);
v___x_1401_ = 1;
v_scopedEntries_1402_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1403_ = lean_array_size(v_as_1396_);
v___x_1404_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1396_, v_sz_1403_, v___x_1404_, v_scopedEntries_1402_, v_a_1397_);
v___y_1405_ = _res.v0;
v___y_1406_ = _res.v1;
}
lean_dec_ref(v_as_1396_);
if (v___y_1406_ == 0)
{
lean_object* v___x_1407_; uint8_t v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v_tag_1414_; 
v___x_1407_ = l_Lean_NameSet_empty;
v___x_1408_ = 0;
v___x_1409_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1410_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1410_, 0, v_state_1400_);
lean_ctor_set(v___x_1410_, 1, v___x_1407_);
lean_ctor_set(v___x_1410_, 2, v___x_1409_);
lean_ctor_set_uint8(v___x_1410_, sizeof(void*)*3, v___x_1401_);
lean_ctor_set_uint8(v___x_1410_, sizeof(void*)*3 + 1, v___x_1408_);
v___x_1411_ = lean_box(0);
v___x_1412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1410_);
lean_ctor_set(v___x_1412_, 1, v___x_1411_);
v___x_1413_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1412_);
lean_ctor_set(v___x_1413_, 1, v___y_1405_);
lean_ctor_set(v___x_1413_, 2, v___x_1411_);
v_tag_1414_ = 0;
struct lean_results_1 _res = {v___x_1413_, v_tag_1414_};
return _res;
}
else
{
uint8_t v_tag_1415_; 
lean_dec_ref(v_state_1400_);
v_tag_1415_ = 1;
struct lean_results_1 _res = {v___y_1405_, v_tag_1415_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___boxed(lean_object* v_initial_1416_, lean_object* v_addImportedEntry_1417_, lean_object* v_finalizeImport_1418_, lean_object* v_as_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_){
_start:
{
lean_object* v_res_1422_; 
{
struct lean_results_1 _res = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1416_, v_addImportedEntry_1417_, v_finalizeImport_1418_, v_as_1419_, v_a_1420_);
v_res_1422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1422_, 0, _res.v0);
}
lean_dec_ref(v_a_1420_);
return v_res_1422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(lean_object* v_00_u03c3_1423_, lean_object* v_00_u03b1_1424_, lean_object* v_initial_1425_, lean_object* v_addImportedEntry_1426_, lean_object* v_finalizeImport_1427_, lean_object* v_as_1428_, lean_object* v_a_1429_){
_start:
{
return l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1425_, v_addImportedEntry_1426_, v_finalizeImport_1427_, v_as_1428_, v_a_1429_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed(lean_object* v_00_u03c3_1433_, lean_object* v_00_u03b1_1434_, lean_object* v_initial_1435_, lean_object* v_addImportedEntry_1436_, lean_object* v_finalizeImport_1437_, lean_object* v_as_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v_res_1441_; 
{
struct lean_results_1 _res = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(v_00_u03c3_1433_, v_00_u03b1_1434_, v_initial_1435_, v_addImportedEntry_1436_, v_finalizeImport_1437_, v_as_1438_, v_a_1439_);
v_res_1441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1441_, 0, _res.v0);
}
lean_dec_ref(v_a_1439_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(lean_object* v_00_u03b1_1442_, lean_object* v_00_u03c3_1443_, lean_object* v_addImportedEntry_1444_, lean_object* v_as_1445_, size_t v_i_1446_, size_t v_stop_1447_, lean_object* v_b_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1444_, v_as_1445_, v_i_1446_, v_stop_1447_, v_b_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___boxed(lean_object* v_00_u03b1_1450_, lean_object* v_00_u03c3_1451_, lean_object* v_addImportedEntry_1452_, lean_object* v_as_1453_, lean_object* v_i_1454_, lean_object* v_stop_1455_, lean_object* v_b_1456_){
_start:
{
size_t v_i_boxed_1457_; size_t v_stop_boxed_1458_; lean_object* v_res_1459_; 
v_i_boxed_1457_ = lean_unbox_usize(v_i_1454_);
lean_dec(v_i_1454_);
v_stop_boxed_1458_ = lean_unbox_usize(v_stop_1455_);
lean_dec(v_stop_1455_);
v_res_1459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(v_00_u03b1_1450_, v_00_u03c3_1451_, v_addImportedEntry_1452_, v_as_1453_, v_i_boxed_1457_, v_stop_boxed_1458_, v_b_1456_);
lean_dec_ref(v_as_1453_);
return v_res_1459_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(lean_object* v_00_u03b1_1460_, lean_object* v_00_u03c3_1461_, lean_object* v_addImportedEntry_1462_, lean_object* v_as_1463_, size_t v_i_1464_, size_t v_stop_1465_, lean_object* v_b_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1462_, v_as_1463_, v_i_1464_, v_stop_1465_, v_b_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___boxed(lean_object* v_00_u03b1_1468_, lean_object* v_00_u03c3_1469_, lean_object* v_addImportedEntry_1470_, lean_object* v_as_1471_, lean_object* v_i_1472_, lean_object* v_stop_1473_, lean_object* v_b_1474_){
_start:
{
size_t v_i_boxed_1475_; size_t v_stop_boxed_1476_; lean_object* v_res_1477_; 
v_i_boxed_1475_ = lean_unbox_usize(v_i_1472_);
lean_dec(v_i_1472_);
v_stop_boxed_1476_ = lean_unbox_usize(v_stop_1473_);
lean_dec(v_stop_1473_);
v_res_1477_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(v_00_u03b1_1468_, v_00_u03c3_1469_, v_addImportedEntry_1470_, v_as_1471_, v_i_boxed_1475_, v_stop_boxed_1476_, v_b_1474_);
lean_dec_ref(v_as_1471_);
return v_res_1477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(lean_object* v_00_u03b1_1478_, lean_object* v_as_1479_, size_t v_sz_1480_, size_t v_i_1481_, lean_object* v_b_1482_, lean_object* v___y_1483_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1479_, v_sz_1480_, v_i_1481_, v_b_1482_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___boxed(lean_object* v_00_u03b1_1487_, lean_object* v_as_1488_, lean_object* v_sz_1489_, lean_object* v_i_1490_, lean_object* v_b_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
size_t v_sz_boxed_1494_; size_t v_i_boxed_1495_; lean_object* v_res_1496_; 
v_sz_boxed_1494_ = lean_unbox_usize(v_sz_1489_);
lean_dec(v_sz_1489_);
v_i_boxed_1495_ = lean_unbox_usize(v_i_1490_);
lean_dec(v_i_1490_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(v_00_u03b1_1487_, v_as_1488_, v_sz_boxed_1494_, v_i_boxed_1495_, v_b_1491_, v___y_1492_);
v_res_1496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1496_, 0, _res.v0);
}
lean_dec_ref(v___y_1492_);
lean_dec_ref(v_as_1488_);
return v_res_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(lean_object* v_00_u03b1_1497_, lean_object* v_as_1498_, size_t v_sz_1499_, size_t v_i_1500_, lean_object* v_b_1501_, lean_object* v___y_1502_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1498_, v_sz_1499_, v_i_1500_, v_b_1501_, v___y_1502_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___boxed(lean_object* v_00_u03b1_1506_, lean_object* v_as_1507_, lean_object* v_sz_1508_, lean_object* v_i_1509_, lean_object* v_b_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
size_t v_sz_boxed_1513_; size_t v_i_boxed_1514_; lean_object* v_res_1515_; 
v_sz_boxed_1513_ = lean_unbox_usize(v_sz_1508_);
lean_dec(v_sz_1508_);
v_i_boxed_1514_ = lean_unbox_usize(v_i_1509_);
lean_dec(v_i_1509_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(v_00_u03b1_1506_, v_as_1507_, v_sz_boxed_1513_, v_i_boxed_1514_, v_b_1510_, v___y_1511_);
v_res_1515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1515_, 0, _res.v0);
}
lean_dec_ref(v___y_1511_);
lean_dec_ref(v_as_1507_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0(lean_object* v_descr_1516_, lean_object* v_a_1517_, lean_object* v_x_1518_){
_start:
{
lean_object* v_addEntry_1519_; lean_object* v___x_1520_; 
v_addEntry_1519_ = lean_ctor_get(v_descr_1516_, 4);
lean_inc(v_addEntry_1519_);
lean_dec_ref(v_descr_1516_);
v___x_1520_ = lean_apply_2(v_addEntry_1519_, v_x_1518_, v_a_1517_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(lean_object* v_a_1521_, lean_object* v_descr_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_){
_start:
{
if (!lean_is_scalar(v_a_1524_))
{
lean_object* v_head_1527_; lean_object* v_tail_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1543_; 
v_head_1527_ = lean_ctor_get(v_a_1524_, 0);
v_tail_1528_ = lean_ctor_get(v_a_1524_, 1);
v_isSharedCheck_1543_ = !lean_is_exclusive(v_a_1524_);
if (v_isSharedCheck_1543_ == 0)
{
v___x_1530_ = v_a_1524_;
v_isShared_1531_ = v_isSharedCheck_1543_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_tail_1528_);
lean_inc(v_head_1527_);
lean_dec(v_a_1524_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1543_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___y_1533_; lean_object* v_activeScopes_1538_; uint8_t v___x_1539_; 
v_activeScopes_1538_ = lean_ctor_get(v_head_1527_, 1);
v___x_1539_ = l_Lean_NameSet_contains(v_activeScopes_1538_, v_a_1521_);
if (v___x_1539_ == 0)
{
v___y_1533_ = v_head_1527_;
goto v___jp_1532_;
}
else
{
lean_object* v___f_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
lean_inc_n(v_a_1523_, 2);
lean_inc_ref_n(v_descr_1522_, 2);
v___f_1540_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1540_, 0, v_descr_1522_);
lean_closure_set(v___f_1540_, 1, v_a_1523_);
v___x_1541_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1527_, v___f_1540_);
v___x_1542_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_1522_, v___x_1541_, v_a_1523_);
v___y_1533_ = v___x_1542_;
goto v___jp_1532_;
}
v___jp_1532_:
{
lean_object* v___x_1535_; 
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 1, v_a_1525_);
lean_ctor_set(v___x_1530_, 0, v___y_1533_);
v___x_1535_ = v___x_1530_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___y_1533_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_a_1525_);
v___x_1535_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
v_a_1524_ = v_tail_1528_;
v_a_1525_ = v___x_1535_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1526_; 
lean_dec(v_a_1523_);
lean_dec_ref(v_descr_1522_);
v___x_1526_ = l_List_reverse___redArg(v_a_1525_);
return v___x_1526_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg___boxed(lean_object* v_a_1544_, lean_object* v_descr_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1544_, v_descr_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
lean_dec(v_a_1544_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(lean_object* v_descr_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_){
_start:
{
if (!lean_is_scalar(v_a_1552_))
{
lean_object* v_head_1555_; lean_object* v_tail_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1566_; 
v_head_1555_ = lean_ctor_get(v_a_1552_, 0);
v_tail_1556_ = lean_ctor_get(v_a_1552_, 1);
v_isSharedCheck_1566_ = !lean_is_exclusive(v_a_1552_);
if (v_isSharedCheck_1566_ == 0)
{
v___x_1558_ = v_a_1552_;
v_isShared_1559_ = v_isSharedCheck_1566_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_tail_1556_);
lean_inc(v_head_1555_);
lean_dec(v_a_1552_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1566_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___f_1560_; lean_object* v___x_1561_; lean_object* v___x_1563_; 
lean_inc(v_a_1551_);
lean_inc_ref(v_descr_1550_);
v___f_1560_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1560_, 0, v_descr_1550_);
lean_closure_set(v___f_1560_, 1, v_a_1551_);
v___x_1561_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1555_, v___f_1560_);
if (v_isShared_1559_ == 0)
{
lean_ctor_set(v___x_1558_, 1, v_a_1553_);
lean_ctor_set(v___x_1558_, 0, v___x_1561_);
v___x_1563_ = v___x_1558_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v___x_1561_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_a_1553_);
v___x_1563_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
v_a_1552_ = v_tail_1556_;
v_a_1553_ = v___x_1563_;
goto _start;
}
}
}
else
{
lean_object* v___x_1554_; 
lean_dec(v_a_1551_);
lean_dec_ref(v_descr_1550_);
v___x_1554_ = l_List_reverse___redArg(v_a_1553_);
return v___x_1554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn___redArg(lean_object* v_descr_1567_, lean_object* v_s_1568_, lean_object* v_e_1569_){
_start:
{
if (lean_ptr_tag(v_e_1569_) == 0)
{
lean_object* v_stateStack_1570_; lean_object* v_scopedEntries_1571_; lean_object* v_newEntries_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1592_; 
v_stateStack_1570_ = lean_ctor_get(v_s_1568_, 0);
v_scopedEntries_1571_ = lean_ctor_get(v_s_1568_, 1);
v_newEntries_1572_ = lean_ctor_get(v_s_1568_, 2);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_s_1568_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1574_ = v_s_1568_;
v_isShared_1575_ = v_isSharedCheck_1592_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_newEntries_1572_);
lean_inc(v_scopedEntries_1571_);
lean_inc(v_stateStack_1570_);
lean_dec(v_s_1568_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1592_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v_a_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1591_; 
v_a_1576_ = lean_ctor_get(v_e_1569_, 0);
v_isSharedCheck_1591_ = !lean_is_exclusive(v_e_1569_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1578_ = v_e_1569_;
v_isShared_1579_ = v_isSharedCheck_1591_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_a_1576_);
lean_dec(v_e_1569_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1591_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v_toOLeanEntry_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1585_; 
v_toOLeanEntry_1580_ = lean_ctor_get(v_descr_1567_, 3);
lean_inc(v_toOLeanEntry_1580_);
v___x_1581_ = lean_box(0);
lean_inc(v_a_1576_);
v___x_1582_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1567_, v_a_1576_, v_stateStack_1570_, v___x_1581_);
v___x_1583_ = lean_apply_1(v_toOLeanEntry_1580_, v_a_1576_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 0, v___x_1583_);
v___x_1585_ = v___x_1578_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v___x_1583_);
v___x_1585_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1586_; lean_object* v___x_1588_; 
v___x_1586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1586_, 0, v___x_1585_);
lean_ctor_set(v___x_1586_, 1, v_newEntries_1572_);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 2, v___x_1586_);
lean_ctor_set(v___x_1574_, 0, v___x_1582_);
v___x_1588_ = v___x_1574_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_scopedEntries_1571_);
lean_ctor_set(v_reuseFailAlloc_1589_, 2, v___x_1586_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
}
}
else
{
lean_object* v_stateStack_1593_; lean_object* v_scopedEntries_1594_; lean_object* v_newEntries_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1617_; 
v_stateStack_1593_ = lean_ctor_get(v_s_1568_, 0);
v_scopedEntries_1594_ = lean_ctor_get(v_s_1568_, 1);
v_newEntries_1595_ = lean_ctor_get(v_s_1568_, 2);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_s_1568_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1597_ = v_s_1568_;
v_isShared_1598_ = v_isSharedCheck_1617_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_newEntries_1595_);
lean_inc(v_scopedEntries_1594_);
lean_inc(v_stateStack_1593_);
lean_dec(v_s_1568_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1617_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v_a_1599_; lean_object* v_a_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1616_; 
v_a_1599_ = lean_ctor_get(v_e_1569_, 0);
v_a_1600_ = lean_ctor_get(v_e_1569_, 1);
v_isSharedCheck_1616_ = !lean_is_exclusive(v_e_1569_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1602_ = v_e_1569_;
v_isShared_1603_ = v_isSharedCheck_1616_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_a_1600_);
lean_inc(v_a_1599_);
lean_dec(v_e_1569_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1616_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_toOLeanEntry_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1610_; 
v_toOLeanEntry_1604_ = lean_ctor_get(v_descr_1567_, 3);
lean_inc(v_toOLeanEntry_1604_);
v___x_1605_ = lean_box(0);
lean_inc_n(v_a_1600_, 2);
v___x_1606_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1599_, v_descr_1567_, v_a_1600_, v_stateStack_1593_, v___x_1605_);
lean_inc(v_a_1599_);
v___x_1607_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_1594_, v_a_1599_, v_a_1600_);
v___x_1608_ = lean_apply_1(v_toOLeanEntry_1604_, v_a_1600_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 1, v___x_1608_);
v___x_1610_ = v___x_1602_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_a_1599_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v___x_1608_);
v___x_1610_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
lean_object* v___x_1611_; lean_object* v___x_1613_; 
v___x_1611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1611_, 0, v___x_1610_);
lean_ctor_set(v___x_1611_, 1, v_newEntries_1595_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 2, v___x_1611_);
lean_ctor_set(v___x_1597_, 1, v___x_1607_);
lean_ctor_set(v___x_1597_, 0, v___x_1606_);
v___x_1613_ = v___x_1597_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1606_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v___x_1607_);
lean_ctor_set(v_reuseFailAlloc_1614_, 2, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn(lean_object* v_00_u03b1_1618_, lean_object* v_00_u03b2_1619_, lean_object* v_00_u03c3_1620_, lean_object* v_descr_1621_, lean_object* v_s_1622_, lean_object* v_e_1623_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = l_Lean_ScopedEnvExtension_addEntryFn___redArg(v_descr_1621_, v_s_1622_, v_e_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0(lean_object* v_00_u03c3_1625_, lean_object* v_00_u03b2_1626_, lean_object* v_00_u03b1_1627_, lean_object* v_descr_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1628_, v_a_1629_, v_a_1630_, v_a_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(lean_object* v_00_u03c3_1633_, lean_object* v_a_1634_, lean_object* v_00_u03b2_1635_, lean_object* v_00_u03b1_1636_, lean_object* v_descr_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1634_, v_descr_1637_, v_a_1638_, v_a_1639_, v_a_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___boxed(lean_object* v_00_u03c3_1642_, lean_object* v_a_1643_, lean_object* v_00_u03b2_1644_, lean_object* v_00_u03b1_1645_, lean_object* v_descr_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_){
_start:
{
lean_object* v_res_1650_; 
v_res_1650_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(v_00_u03c3_1642_, v_a_1643_, v_00_u03b2_1644_, v_00_u03b1_1645_, v_descr_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
lean_dec(v_a_1643_);
return v_res_1650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(lean_object* v_descr_1651_, lean_object* v_env_1652_, lean_object* v_as_1653_, size_t v_sz_1654_, size_t v_i_1655_, lean_object* v_b_1656_){
_start:
{
lean_object* v_a_1658_; uint8_t v___x_1662_; 
v___x_1662_ = lean_usize_dec_lt(v_i_1655_, v_sz_1654_);
if (v___x_1662_ == 0)
{
lean_dec_ref(v_env_1652_);
lean_dec_ref(v_descr_1651_);
return v_b_1656_;
}
else
{
lean_object* v_snd_1663_; lean_object* v_fst_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1764_; 
v_snd_1663_ = lean_ctor_get(v_b_1656_, 1);
v_fst_1664_ = lean_ctor_get(v_b_1656_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_b_1656_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1666_ = v_b_1656_;
v_isShared_1667_ = v_isSharedCheck_1764_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_snd_1663_);
lean_inc(v_fst_1664_);
lean_dec(v_b_1656_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1764_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v_fst_1668_; lean_object* v_snd_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1763_; 
v_fst_1668_ = lean_ctor_get(v_snd_1663_, 0);
v_snd_1669_ = lean_ctor_get(v_snd_1663_, 1);
v_isSharedCheck_1763_ = !lean_is_exclusive(v_snd_1663_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1671_ = v_snd_1663_;
v_isShared_1672_ = v_isSharedCheck_1763_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_snd_1669_);
lean_inc(v_fst_1668_);
lean_dec(v_snd_1663_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1763_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
lean_object* v_a_1673_; 
v_a_1673_ = lean_array_uget(v_as_1653_, v_i_1655_);
if (lean_obj_tag(v_a_1673_) == 0)
{
lean_object* v_a_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1723_; 
v_a_1674_ = lean_ctor_get(v_a_1673_, 0);
v_isSharedCheck_1723_ = !lean_is_exclusive(v_a_1673_);
if (v_isSharedCheck_1723_ == 0)
{
v___x_1676_ = v_a_1673_;
v_isShared_1677_ = v_isSharedCheck_1723_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_a_1674_);
lean_dec(v_a_1673_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1723_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v_exportEntry_x3f_1678_; lean_object* v___x_1679_; lean_object* v_exported_1680_; lean_object* v_server_1681_; lean_object* v_private_1682_; lean_object* v___y_1684_; lean_object* v_server_1685_; lean_object* v_exported_1704_; 
v_exportEntry_x3f_1678_ = lean_ctor_get(v_descr_1651_, 7);
lean_inc_ref(v_exportEntry_x3f_1678_);
lean_inc_ref(v_env_1652_);
v___x_1679_ = lean_apply_2(v_exportEntry_x3f_1678_, v_env_1652_, v_a_1674_);
v_exported_1680_ = lean_ctor_get(v___x_1679_, 0);
lean_inc(v_exported_1680_);
v_server_1681_ = lean_ctor_get(v___x_1679_, 1);
lean_inc(v_server_1681_);
v_private_1682_ = lean_ctor_get(v___x_1679_, 2);
lean_inc(v_private_1682_);
lean_dec_ref(v___x_1679_);
if (lean_obj_tag(v_exported_1680_) == 1)
{
lean_object* v_val_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1722_; 
v_val_1714_ = lean_ctor_get(v_exported_1680_, 0);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_exported_1680_);
if (v_isSharedCheck_1722_ == 0)
{
v___x_1716_ = v_exported_1680_;
v_isShared_1717_ = v_isSharedCheck_1722_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_val_1714_);
lean_dec(v_exported_1680_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1722_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1719_; 
if (v_isShared_1717_ == 0)
{
lean_ctor_set_tag(v___x_1716_, 0);
v___x_1719_ = v___x_1716_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v_val_1714_);
v___x_1719_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
lean_object* v___x_1720_; 
v___x_1720_ = lean_array_push(v_fst_1664_, v___x_1719_);
v_exported_1704_ = v___x_1720_;
goto v___jp_1703_;
}
}
}
else
{
lean_dec(v_exported_1680_);
v_exported_1704_ = v_fst_1664_;
goto v___jp_1703_;
}
v___jp_1683_:
{
if (lean_obj_tag(v_private_1682_) == 1)
{
lean_object* v_val_1686_; lean_object* v___x_1688_; 
v_val_1686_ = lean_ctor_get(v_private_1682_, 0);
lean_inc(v_val_1686_);
lean_dec_ref_known(v_private_1682_, 1);
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 0, v_val_1686_);
v___x_1688_ = v___x_1676_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_val_1686_);
v___x_1688_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1689_; lean_object* v___x_1691_; 
v___x_1689_ = lean_array_push(v_snd_1669_, v___x_1688_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 1, v___x_1689_);
lean_ctor_set(v___x_1671_, 0, v_server_1685_);
v___x_1691_ = v___x_1671_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_server_1685_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v___x_1689_);
v___x_1691_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
lean_object* v___x_1693_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 1, v___x_1691_);
lean_ctor_set(v___x_1666_, 0, v___y_1684_);
v___x_1693_ = v___x_1666_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v___y_1684_);
lean_ctor_set(v_reuseFailAlloc_1694_, 1, v___x_1691_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
v_a_1658_ = v___x_1693_;
goto v___jp_1657_;
}
}
}
}
else
{
lean_object* v___x_1698_; 
lean_dec(v_private_1682_);
lean_del_object(v___x_1676_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 0, v_server_1685_);
v___x_1698_ = v___x_1671_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_server_1685_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_snd_1669_);
v___x_1698_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
lean_object* v___x_1700_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 1, v___x_1698_);
lean_ctor_set(v___x_1666_, 0, v___y_1684_);
v___x_1700_ = v___x_1666_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___y_1684_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v___x_1698_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
v_a_1658_ = v___x_1700_;
goto v___jp_1657_;
}
}
}
}
v___jp_1703_:
{
if (lean_obj_tag(v_server_1681_) == 1)
{
lean_object* v_val_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1713_; 
v_val_1705_ = lean_ctor_get(v_server_1681_, 0);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_server_1681_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1707_ = v_server_1681_;
v_isShared_1708_ = v_isSharedCheck_1713_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_val_1705_);
lean_dec(v_server_1681_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1713_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
lean_ctor_set_tag(v___x_1707_, 0);
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_val_1705_);
v___x_1710_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
lean_object* v___x_1711_; 
v___x_1711_ = lean_array_push(v_fst_1668_, v___x_1710_);
v___y_1684_ = v_exported_1704_;
v_server_1685_ = v___x_1711_;
goto v___jp_1683_;
}
}
}
else
{
lean_dec(v_server_1681_);
v___y_1684_ = v_exported_1704_;
v_server_1685_ = v_fst_1668_;
goto v___jp_1683_;
}
}
}
}
else
{
lean_object* v_a_1724_; lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1762_; 
v_a_1724_ = lean_ctor_get(v_a_1673_, 0);
v_a_1725_ = lean_ctor_get(v_a_1673_, 1);
v_isSharedCheck_1762_ = !lean_is_exclusive(v_a_1673_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1727_ = v_a_1673_;
v_isShared_1728_ = v_isSharedCheck_1762_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_inc(v_a_1724_);
lean_dec(v_a_1673_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1762_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v_exportEntry_x3f_1729_; lean_object* v___x_1730_; lean_object* v_exported_1731_; lean_object* v_server_1732_; lean_object* v_private_1733_; lean_object* v___y_1735_; lean_object* v_server_1736_; lean_object* v_exported_1755_; 
v_exportEntry_x3f_1729_ = lean_ctor_get(v_descr_1651_, 7);
lean_inc_ref(v_exportEntry_x3f_1729_);
lean_inc_ref(v_env_1652_);
v___x_1730_ = lean_apply_2(v_exportEntry_x3f_1729_, v_env_1652_, v_a_1725_);
v_exported_1731_ = lean_ctor_get(v___x_1730_, 0);
lean_inc(v_exported_1731_);
v_server_1732_ = lean_ctor_get(v___x_1730_, 1);
lean_inc(v_server_1732_);
v_private_1733_ = lean_ctor_get(v___x_1730_, 2);
lean_inc(v_private_1733_);
lean_dec_ref(v___x_1730_);
if (lean_obj_tag(v_exported_1731_) == 1)
{
lean_object* v_val_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v_val_1759_ = lean_ctor_get(v_exported_1731_, 0);
lean_inc(v_val_1759_);
lean_dec_ref_known(v_exported_1731_, 1);
lean_inc(v_a_1724_);
v___x_1760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1760_, 0, v_a_1724_);
lean_ctor_set(v___x_1760_, 1, v_val_1759_);
v___x_1761_ = lean_array_push(v_fst_1664_, v___x_1760_);
v_exported_1755_ = v___x_1761_;
goto v___jp_1754_;
}
else
{
lean_dec(v_exported_1731_);
v_exported_1755_ = v_fst_1664_;
goto v___jp_1754_;
}
v___jp_1734_:
{
if (lean_obj_tag(v_private_1733_) == 1)
{
lean_object* v_val_1737_; lean_object* v___x_1739_; 
v_val_1737_ = lean_ctor_get(v_private_1733_, 0);
lean_inc(v_val_1737_);
lean_dec_ref_known(v_private_1733_, 1);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 1, v_val_1737_);
v___x_1739_ = v___x_1727_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v_a_1724_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v_val_1737_);
v___x_1739_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1740_ = lean_array_push(v_snd_1669_, v___x_1739_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 1, v___x_1740_);
lean_ctor_set(v___x_1671_, 0, v_server_1736_);
v___x_1742_ = v___x_1671_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v_server_1736_);
lean_ctor_set(v_reuseFailAlloc_1746_, 1, v___x_1740_);
v___x_1742_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
lean_object* v___x_1744_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 1, v___x_1742_);
lean_ctor_set(v___x_1666_, 0, v___y_1735_);
v___x_1744_ = v___x_1666_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___y_1735_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v___x_1742_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
v_a_1658_ = v___x_1744_;
goto v___jp_1657_;
}
}
}
}
else
{
lean_object* v___x_1749_; 
lean_dec(v_private_1733_);
lean_del_object(v___x_1727_);
lean_dec(v_a_1724_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 0, v_server_1736_);
v___x_1749_ = v___x_1671_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v_server_1736_);
lean_ctor_set(v_reuseFailAlloc_1753_, 1, v_snd_1669_);
v___x_1749_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
lean_object* v___x_1751_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 1, v___x_1749_);
lean_ctor_set(v___x_1666_, 0, v___y_1735_);
v___x_1751_ = v___x_1666_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v___y_1735_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v___x_1749_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
v_a_1658_ = v___x_1751_;
goto v___jp_1657_;
}
}
}
}
v___jp_1754_:
{
if (lean_obj_tag(v_server_1732_) == 1)
{
lean_object* v_val_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_val_1756_ = lean_ctor_get(v_server_1732_, 0);
lean_inc(v_val_1756_);
lean_dec_ref_known(v_server_1732_, 1);
lean_inc(v_a_1724_);
v___x_1757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1757_, 0, v_a_1724_);
lean_ctor_set(v___x_1757_, 1, v_val_1756_);
v___x_1758_ = lean_array_push(v_fst_1668_, v___x_1757_);
v___y_1735_ = v_exported_1755_;
v_server_1736_ = v___x_1758_;
goto v___jp_1734_;
}
else
{
lean_dec(v_server_1732_);
v___y_1735_ = v_exported_1755_;
v_server_1736_ = v_fst_1668_;
goto v___jp_1734_;
}
}
}
}
}
}
}
v___jp_1657_:
{
size_t v___x_1659_; size_t v___x_1660_; 
v___x_1659_ = ((size_t)1ULL);
v___x_1660_ = lean_usize_add(v_i_1655_, v___x_1659_);
v_i_1655_ = v___x_1660_;
v_b_1656_ = v_a_1658_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg___boxed(lean_object* v_descr_1765_, lean_object* v_env_1766_, lean_object* v_as_1767_, lean_object* v_sz_1768_, lean_object* v_i_1769_, lean_object* v_b_1770_){
_start:
{
size_t v_sz_boxed_1771_; size_t v_i_boxed_1772_; lean_object* v_res_1773_; 
v_sz_boxed_1771_ = lean_unbox_usize(v_sz_1768_);
lean_dec(v_sz_1768_);
v_i_boxed_1772_ = lean_unbox_usize(v_i_1769_);
lean_dec(v_i_1769_);
v_res_1773_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1765_, v_env_1766_, v_as_1767_, v_sz_boxed_1771_, v_i_boxed_1772_, v_b_1770_);
lean_dec_ref(v_as_1767_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(lean_object* v_descr_1781_, lean_object* v_env_1782_, lean_object* v_s_1783_){
_start:
{
lean_object* v_newEntries_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1801_; 
v_newEntries_1784_ = lean_ctor_get(v_s_1783_, 2);
v_isSharedCheck_1801_ = !lean_is_exclusive(v_s_1783_);
if (v_isSharedCheck_1801_ == 0)
{
lean_object* v_unused_1802_; lean_object* v_unused_1803_; 
v_unused_1802_ = lean_ctor_get(v_s_1783_, 1);
lean_dec(v_unused_1802_);
v_unused_1803_ = lean_ctor_get(v_s_1783_, 0);
lean_dec(v_unused_1803_);
v___x_1786_ = v_s_1783_;
v_isShared_1787_ = v_isSharedCheck_1801_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_newEntries_1784_);
lean_dec(v_s_1783_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1801_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; size_t v_sz_1791_; size_t v___x_1792_; lean_object* v___x_1793_; lean_object* v_snd_1794_; lean_object* v_fst_1795_; lean_object* v_fst_1796_; lean_object* v_snd_1797_; lean_object* v___x_1799_; 
v___x_1788_ = lean_array_mk(v_newEntries_1784_);
v___x_1789_ = l_Array_reverse___redArg(v___x_1788_);
v___x_1790_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2));
v_sz_1791_ = lean_array_size(v___x_1789_);
v___x_1792_ = ((size_t)0ULL);
v___x_1793_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1781_, v_env_1782_, v___x_1789_, v_sz_1791_, v___x_1792_, v___x_1790_);
lean_dec_ref(v___x_1789_);
v_snd_1794_ = lean_ctor_get(v___x_1793_, 1);
lean_inc(v_snd_1794_);
v_fst_1795_ = lean_ctor_get(v___x_1793_, 0);
lean_inc(v_fst_1795_);
lean_dec_ref(v___x_1793_);
v_fst_1796_ = lean_ctor_get(v_snd_1794_, 0);
lean_inc(v_fst_1796_);
v_snd_1797_ = lean_ctor_get(v_snd_1794_, 1);
lean_inc(v_snd_1797_);
lean_dec(v_snd_1794_);
if (v_isShared_1787_ == 0)
{
lean_ctor_set(v___x_1786_, 2, v_snd_1797_);
lean_ctor_set(v___x_1786_, 1, v_fst_1796_);
lean_ctor_set(v___x_1786_, 0, v_fst_1795_);
v___x_1799_ = v___x_1786_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v_fst_1795_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v_fst_1796_);
lean_ctor_set(v_reuseFailAlloc_1800_, 2, v_snd_1797_);
v___x_1799_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
return v___x_1799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn(lean_object* v_00_u03b1_1804_, lean_object* v_00_u03b2_1805_, lean_object* v_00_u03c3_1806_, lean_object* v_descr_1807_, lean_object* v_env_1808_, lean_object* v_s_1809_){
_start:
{
lean_object* v___x_1810_; 
v___x_1810_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_1807_, v_env_1808_, v_s_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(lean_object* v_00_u03b1_1811_, lean_object* v_00_u03b2_1812_, lean_object* v_00_u03c3_1813_, lean_object* v_descr_1814_, lean_object* v_env_1815_, lean_object* v_as_1816_, size_t v_sz_1817_, size_t v_i_1818_, lean_object* v_b_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1814_, v_env_1815_, v_as_1816_, v_sz_1817_, v_i_1818_, v_b_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___boxed(lean_object* v_00_u03b1_1821_, lean_object* v_00_u03b2_1822_, lean_object* v_00_u03c3_1823_, lean_object* v_descr_1824_, lean_object* v_env_1825_, lean_object* v_as_1826_, lean_object* v_sz_1827_, lean_object* v_i_1828_, lean_object* v_b_1829_){
_start:
{
size_t v_sz_boxed_1830_; size_t v_i_boxed_1831_; lean_object* v_res_1832_; 
v_sz_boxed_1830_ = lean_unbox_usize(v_sz_1827_);
lean_dec(v_sz_1827_);
v_i_boxed_1831_ = lean_unbox_usize(v_i_1828_);
lean_dec(v_i_1828_);
v_res_1832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(v_00_u03b1_1821_, v_00_u03b2_1822_, v_00_u03c3_1823_, v_descr_1824_, v_env_1825_, v_as_1826_, v_sz_boxed_1830_, v_i_boxed_1831_, v_b_1829_);
lean_dec_ref(v_as_1826_);
return v_res_1832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(lean_object* v_x_1833_, lean_object* v___y_1834_){
_start:
{
lean_object* v___x_1836_; uint8_t v_tag_1837_; 
v___x_1836_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v_tag_1837_ = 1;
struct lean_results_1 _res = {v___x_1836_, v_tag_1837_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed(lean_object* v_x_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
lean_object* v_res_1841_; 
{
struct lean_results_1 _res = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(v_x_1838_, v___y_1839_);
v_res_1841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1841_, 0, _res.v0);
}
lean_dec_ref(v___y_1839_);
lean_dec_ref(v_x_1838_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(lean_object* v_s_1842_, lean_object* v_x_1843_){
_start:
{
lean_inc_ref(v_s_1842_);
return v_s_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed(lean_object* v_s_1844_, lean_object* v_x_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(v_s_1844_, v_x_1845_);
lean_dec_ref(v_x_1845_);
lean_dec_ref(v_s_1844_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(lean_object* v_x_1849_, lean_object* v_x_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0));
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed(lean_object* v_x_1852_, lean_object* v_x_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(v_x_1852_, v_x_1853_);
lean_dec_ref(v_x_1853_);
lean_dec_ref(v_x_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(lean_object* v_x_1855_){
_start:
{
lean_object* v___x_1856_; 
v___x_1856_ = lean_box(0);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed(lean_object* v_x_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(v_x_1857_);
lean_dec_ref(v_x_1857_);
return v_res_1858_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1863_; 
v___x_1863_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1863_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5(void){
_start:
{
lean_object* v___f_1864_; lean_object* v___f_1865_; lean_object* v___f_1866_; lean_object* v___f_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___f_1864_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3));
v___f_1865_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2));
v___f_1866_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1));
v___f_1867_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0));
v___x_1868_ = lean_box(0);
v___x_1869_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4);
v___x_1870_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1869_);
lean_ctor_set(v___x_1870_, 1, v___x_1868_);
lean_ctor_set(v___x_1870_, 2, v___f_1867_);
lean_ctor_set(v___x_1870_, 3, v___f_1866_);
lean_ctor_set(v___x_1870_, 4, v___f_1865_);
lean_ctor_set(v___x_1870_, 5, v___f_1864_);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg(lean_object* v_inst_1871_){
_start:
{
lean_object* v___f_1872_; lean_object* v___f_1873_; lean_object* v___f_1874_; lean_object* v___f_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; 
v___f_1872_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___f_1873_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1873_, 0, v_inst_1871_);
v___f_1874_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_1875_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2));
v___x_1876_ = lean_box(0);
v___x_1877_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_1878_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4));
v___x_1879_ = 0;
v___x_1880_ = lean_box(0);
v___x_1881_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5);
v___x_1882_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1882_, 0, v___x_1876_);
lean_ctor_set(v___x_1882_, 1, v___x_1877_);
lean_ctor_set(v___x_1882_, 2, v___f_1872_);
lean_ctor_set(v___x_1882_, 3, v___f_1873_);
lean_ctor_set(v___x_1882_, 4, v___f_1874_);
lean_ctor_set(v___x_1882_, 5, v___f_1874_);
lean_ctor_set(v___x_1882_, 6, v___x_1878_);
lean_ctor_set(v___x_1882_, 7, v___f_1875_);
lean_ctor_set(v___x_1882_, 8, v___x_1880_);
lean_ctor_set(v___x_1882_, 9, v___x_1881_);
lean_ctor_set_uint8(v___x_1882_, sizeof(void*)*10, v___x_1879_);
lean_ctor_set_uint8(v___x_1882_, sizeof(void*)*10 + 1, v___x_1879_);
v___x_1883_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5);
v___x_1884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1882_);
lean_ctor_set(v___x_1884_, 1, v___x_1883_);
return v___x_1884_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default(lean_object* v_00_u03b1_1885_, lean_object* v_00_u03b2_1886_, lean_object* v_00_u03c3_1887_, lean_object* v_inst_1888_){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1888_);
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension___redArg(lean_object* v_inst_1890_){
_start:
{
lean_object* v___x_1891_; 
v___x_1891_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension(lean_object* v_a_1892_, lean_object* v_inst_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1893_);
return v___x_1896_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; uint8_t v_tag_1902_; 
v___x_1900_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_));
v___x_1901_ = lean_st_mk_ref(v___x_1900_);
v_tag_1902_ = 0;
struct lean_results_1 _res = {v___x_1901_, v_tag_1902_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2____boxed(lean_object* v_a_1903_){
_start:
{
lean_object* v_res_1904_; 
{
struct lean_results_1 _res = l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
v_res_1904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1904_, 0, _res.v0);
}
return v_res_1904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(lean_object* v_x_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0));
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0___boxed(lean_object* v_x_1907_){
_start:
{
lean_object* v_res_1908_; 
v_res_1908_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(v_x_1907_);
lean_dec_ref(v_x_1907_);
return v_res_1908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(lean_object* v_s_1912_){
_start:
{
lean_object* v_newEntries_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
v_newEntries_1913_ = lean_ctor_get(v_s_1912_, 2);
v___x_1914_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1));
v___x_1915_ = l_List_lengthTR___redArg(v_newEntries_1913_);
v___x_1916_ = l_Nat_reprFast(v___x_1915_);
lean_dec(v___x_1915_);
v___x_1917_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
v___x_1918_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1914_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___boxed(lean_object* v_s_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(v_s_1919_);
lean_dec_ref(v_s_1919_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(lean_object* v_descr_1925_, lean_object* v_addImported_1926_){
_start:
{
lean_object* v_name_1928_; uint8_t v_trackGen_1929_; uint8_t v_logWrites_1930_; lean_object* v_entryDecl_x3f_1931_; lean_object* v___f_1932_; lean_object* v___f_1933_; 
v_name_1928_ = lean_ctor_get(v_descr_1925_, 0);
v_trackGen_1929_ = lean_ctor_get_uint8(v_descr_1925_, sizeof(void*)*10);
v_logWrites_1930_ = lean_ctor_get_uint8(v_descr_1925_, sizeof(void*)*10 + 1);
v_entryDecl_x3f_1931_ = lean_ctor_get(v_descr_1925_, 8);
v___f_1932_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0));
v___f_1933_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1));
if (v_logWrites_1930_ == 0)
{
goto v___jp_1934_;
}
else
{
if (!lean_is_scalar(v_entryDecl_x3f_1931_))
{
goto v___jp_1934_;
}
else
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; uint8_t v_tag_1957_; 
lean_inc(v_name_1928_);
lean_dec_ref(v_addImported_1926_);
lean_dec_ref(v_descr_1925_);
v___x_1951_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2));
v___x_1952_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1928_, v_logWrites_1930_);
v___x_1953_ = lean_string_append(v___x_1951_, v___x_1952_);
lean_dec_ref(v___x_1952_);
v___x_1954_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3));
v___x_1955_ = lean_string_append(v___x_1953_, v___x_1954_);
v___x_1956_ = lean_mk_io_user_error(v___x_1955_);
v_tag_1957_ = 1;
struct lean_results_1 _res = {v___x_1956_, v_tag_1957_};
return _res;
}
}
v___jp_1934_:
{
lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
lean_inc_ref_n(v_descr_1925_, 3);
v___x_1935_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_mkInitial___boxed), 5, 4);
lean_closure_set(v___x_1935_, 0, lean_box(0));
lean_closure_set(v___x_1935_, 1, lean_box(0));
lean_closure_set(v___x_1935_, 2, lean_box(0));
lean_closure_set(v___x_1935_, 3, v_descr_1925_);
v___x_1936_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntryFn), 6, 4);
lean_closure_set(v___x_1936_, 0, lean_box(0));
lean_closure_set(v___x_1936_, 1, lean_box(0));
lean_closure_set(v___x_1936_, 2, lean_box(0));
lean_closure_set(v___x_1936_, 3, v_descr_1925_);
v___x_1937_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_exportEntriesFn), 6, 4);
lean_closure_set(v___x_1937_, 0, lean_box(0));
lean_closure_set(v___x_1937_, 1, lean_box(0));
lean_closure_set(v___x_1937_, 2, lean_box(0));
lean_closure_set(v___x_1937_, 3, v_descr_1925_);
v___x_1938_ = lean_box(2);
v___x_1939_ = lean_box(0);
lean_inc(v_name_1928_);
v___x_1940_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1940_, 0, v_name_1928_);
lean_ctor_set(v___x_1940_, 1, v___x_1935_);
lean_ctor_set(v___x_1940_, 2, v_addImported_1926_);
lean_ctor_set(v___x_1940_, 3, v___x_1936_);
lean_ctor_set(v___x_1940_, 4, v___x_1937_);
lean_ctor_set(v___x_1940_, 5, v___f_1933_);
lean_ctor_set(v___x_1940_, 6, v___x_1938_);
lean_ctor_set(v___x_1940_, 7, v___x_1939_);
lean_ctor_set_uint8(v___x_1940_, sizeof(void*)*8, v_trackGen_1929_);
lean_ctor_set_uint8(v___x_1940_, sizeof(void*)*8 + 1, v_logWrites_1930_);
v___x_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
lean_ctor_set(v___x_1941_, 1, v___f_1932_);
{
struct lean_results_1 _res = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1941_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
if (v___y_1943_ == 0)
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; uint8_t v_tag_1949_; 
v___x_1944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1944_, 0, v_descr_1925_);
lean_ctor_set(v___x_1944_, 1, v___y_1942_);
v___x_1945_ = l_Lean_scopedEnvExtensionsRef;
v___x_1946_ = lean_st_ref_take(v___x_1945_);
lean_inc_ref(v___x_1944_);
v___x_1947_ = lean_array_push(v___x_1946_, v___x_1944_);
v___x_1948_ = lean_st_ref_put(v___x_1945_, v___x_1947_);
v_tag_1949_ = 0;
struct lean_results_1 _res = {v___x_1944_, v_tag_1949_};
return _res;
}
else
{
uint8_t v_tag_1950_; 
lean_dec_ref(v_descr_1925_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1942_, v_tag_1950_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___boxed(lean_object* v_descr_1958_, lean_object* v_addImported_1959_, lean_object* v_a_1960_){
_start:
{
lean_object* v_res_1961_; 
{
struct lean_results_1 _res = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1958_, v_addImported_1959_);
v_res_1961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1961_, 0, _res.v0);
}
return v_res_1961_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(lean_object* v_00_u03b1_1962_, lean_object* v_00_u03b2_1963_, lean_object* v_00_u03c3_1964_, lean_object* v_descr_1965_, lean_object* v_addImported_1966_){
_start:
{
return l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1965_, v_addImported_1966_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___boxed(lean_object* v_00_u03b1_1970_, lean_object* v_00_u03b2_1971_, lean_object* v_00_u03c3_1972_, lean_object* v_descr_1973_, lean_object* v_addImported_1974_, lean_object* v_a_1975_){
_start:
{
lean_object* v_res_1976_; 
{
struct lean_results_1 _res = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(v_00_u03b1_1970_, v_00_u03b2_1971_, v_00_u03c3_1972_, v_descr_1973_, v_addImported_1974_);
v_res_1976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1976_, 0, _res.v0);
}
return v_res_1976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerScopedEnvExtension___redArg(lean_object* v_descr_1977_){
_start:
{
lean_object* v___x_1979_; 
lean_inc_ref(v_descr_1977_);
v___x_1979_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedFn___boxed), 7, 4);
lean_closure_set(v___x_1979_, 0, lean_box(0));
lean_closure_set(v___x_1979_, 1, lean_box(0));
lean_closure_set(v___x_1979_, 2, lean_box(0));
lean_closure_set(v___x_1979_, 3, v_descr_1977_);
return l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1977_, v___x_1979_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg___boxed(lean_object* v_descr_1982_, lean_object* v_a_1983_){
_start:
{
lean_object* v_res_1984_; 
{
struct lean_results_1 _res = l_Lean_registerScopedEnvExtension___redArg(v_descr_1982_);
v_res_1984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1984_, 0, _res.v0);
}
return v_res_1984_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerScopedEnvExtension(lean_object* v_00_u03b1_1985_, lean_object* v_00_u03b2_1986_, lean_object* v_00_u03c3_1987_, lean_object* v_descr_1988_){
_start:
{
return l_Lean_registerScopedEnvExtension___redArg(v_descr_1988_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___boxed(lean_object* v_00_u03b1_1992_, lean_object* v_00_u03b2_1993_, lean_object* v_00_u03c3_1994_, lean_object* v_descr_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v_res_1997_; 
{
struct lean_results_1 _res = l_Lean_registerScopedEnvExtension(v_00_u03b1_1992_, v_00_u03b2_1993_, v_00_u03c3_1994_, v_descr_1995_);
v_res_1997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1997_, 0, _res.v0);
}
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0(lean_object* v_f_1998_, lean_object* v_ps_1999_){
_start:
{
lean_object* v_importedEntries_2000_; lean_object* v_state_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2009_; 
v_importedEntries_2000_ = lean_ctor_get(v_ps_1999_, 0);
v_state_2001_ = lean_ctor_get(v_ps_1999_, 1);
v_isSharedCheck_2009_ = !lean_is_exclusive(v_ps_1999_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_2003_ = v_ps_1999_;
v_isShared_2004_ = v_isSharedCheck_2009_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_state_2001_);
lean_inc(v_importedEntries_2000_);
lean_dec(v_ps_1999_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2009_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2005_ = lean_apply_1(v_f_1998_, v_state_2001_);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 1, v___x_2005_);
v___x_2007_ = v___x_2003_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_importedEntries_2000_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v___x_2005_);
v___x_2007_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
return v___x_2007_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(lean_object* v_as_2010_, size_t v_i_2011_, size_t v_stop_2012_, lean_object* v_b_2013_){
_start:
{
uint8_t v___x_2014_; 
v___x_2014_ = lean_usize_dec_eq(v_i_2011_, v_stop_2012_);
if (v___x_2014_ == 0)
{
lean_object* v___x_2015_; lean_object* v___x_2016_; size_t v___x_2017_; size_t v___x_2018_; 
v___x_2015_ = lean_array_uget_borrowed(v_as_2010_, v_i_2011_);
lean_inc(v___x_2015_);
v___x_2016_ = l_Lean_Environment_logDeclChange(v_b_2013_, v___x_2015_);
v___x_2017_ = ((size_t)1ULL);
v___x_2018_ = lean_usize_add(v_i_2011_, v___x_2017_);
v_i_2011_ = v___x_2018_;
v_b_2013_ = v___x_2016_;
goto _start;
}
else
{
return v_b_2013_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0___boxed(lean_object* v_as_2020_, lean_object* v_i_2021_, lean_object* v_stop_2022_, lean_object* v_b_2023_){
_start:
{
size_t v_i_boxed_2024_; size_t v_stop_boxed_2025_; lean_object* v_res_2026_; 
v_i_boxed_2024_ = lean_unbox_usize(v_i_2021_);
lean_dec(v_i_2021_);
v_stop_boxed_2025_ = lean_unbox_usize(v_stop_2022_);
lean_dec(v_stop_2022_);
v_res_2026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_as_2020_, v_i_boxed_2024_, v_stop_boxed_2025_, v_b_2023_);
lean_dec_ref(v_as_2020_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(lean_object* v_ext_2027_, lean_object* v_env_2028_, uint8_t v_changed_2029_, lean_object* v_f_2030_, lean_object* v_changedDecls_2031_){
_start:
{
lean_object* v___f_2032_; uint8_t v___y_2034_; lean_object* v___y_2035_; 
v___f_2032_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2032_, 0, v_f_2030_);
if (v_changed_2029_ == 0)
{
v___y_2034_ = v_changed_2029_;
v___y_2035_ = v_env_2028_;
goto v___jp_2033_;
}
else
{
lean_object* v_descr_2041_; uint8_t v___x_2042_; 
v_descr_2041_ = lean_ctor_get(v_ext_2027_, 0);
v___x_2042_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_2041_);
if (v___x_2042_ == 0)
{
v___y_2034_ = v___x_2042_;
v___y_2035_ = v_env_2028_;
goto v___jp_2033_;
}
else
{
uint8_t v_logWrites_2043_; 
v_logWrites_2043_ = lean_ctor_get_uint8(v_descr_2041_, sizeof(void*)*10 + 1);
if (v_logWrites_2043_ == 0)
{
v___y_2034_ = v___x_2042_;
v___y_2035_ = v_env_2028_;
goto v___jp_2033_;
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2044_ = lean_unsigned_to_nat(0u);
v___x_2045_ = lean_array_get_size(v_changedDecls_2031_);
v___x_2046_ = lean_nat_dec_lt(v___x_2044_, v___x_2045_);
if (v___x_2046_ == 0)
{
v___y_2034_ = v___x_2042_;
v___y_2035_ = v_env_2028_;
goto v___jp_2033_;
}
else
{
size_t v___x_2047_; size_t v___x_2048_; lean_object* v___x_2049_; 
v___x_2047_ = ((size_t)0ULL);
v___x_2048_ = lean_usize_of_nat(v___x_2045_);
v___x_2049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_changedDecls_2031_, v___x_2047_, v___x_2048_, v_env_2028_);
v___y_2034_ = v___x_2042_;
v___y_2035_ = v___x_2049_;
goto v___jp_2033_;
}
}
}
}
v___jp_2033_:
{
lean_object* v_ext_2036_; lean_object* v_toEnvExtension_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
v_ext_2036_ = lean_ctor_get(v_ext_2027_, 1);
lean_inc_ref(v_ext_2036_);
lean_dec_ref(v_ext_2027_);
v_toEnvExtension_2037_ = lean_ctor_get(v_ext_2036_, 0);
lean_inc_ref(v_toEnvExtension_2037_);
lean_dec_ref(v_ext_2036_);
v___x_2038_ = lean_box(1);
v___x_2039_ = lean_box(0);
v___x_2040_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2037_, v___y_2035_, v___f_2032_, v___x_2038_, v___x_2039_, v___y_2034_);
return v___x_2040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___boxed(lean_object* v_ext_2050_, lean_object* v_env_2051_, lean_object* v_changed_2052_, lean_object* v_f_2053_, lean_object* v_changedDecls_2054_){
_start:
{
uint8_t v_changed_boxed_2055_; lean_object* v_res_2056_; 
v_changed_boxed_2055_ = lean_unbox(v_changed_2052_);
v_res_2056_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2050_, v_env_2051_, v_changed_boxed_2055_, v_f_2053_, v_changedDecls_2054_);
lean_dec_ref(v_changedDecls_2054_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(lean_object* v_00_u03b1_2057_, lean_object* v_00_u03b2_2058_, lean_object* v_00_u03c3_2059_, lean_object* v_ext_2060_, lean_object* v_env_2061_, uint8_t v_changed_2062_, lean_object* v_f_2063_, lean_object* v_changedDecls_2064_){
_start:
{
lean_object* v___x_2065_; 
v___x_2065_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2060_, v_env_2061_, v_changed_2062_, v_f_2063_, v_changedDecls_2064_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___boxed(lean_object* v_00_u03b1_2066_, lean_object* v_00_u03b2_2067_, lean_object* v_00_u03c3_2068_, lean_object* v_ext_2069_, lean_object* v_env_2070_, lean_object* v_changed_2071_, lean_object* v_f_2072_, lean_object* v_changedDecls_2073_){
_start:
{
uint8_t v_changed_boxed_2074_; lean_object* v_res_2075_; 
v_changed_boxed_2074_ = lean_unbox(v_changed_2071_);
v_res_2075_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(v_00_u03b1_2066_, v_00_u03b2_2067_, v_00_u03c3_2068_, v_ext_2069_, v_env_2070_, v_changed_boxed_2074_, v_f_2072_, v_changedDecls_2073_);
lean_dec_ref(v_changedDecls_2073_);
return v_res_2075_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(uint8_t v___x_2076_, lean_object* v_s_2077_){
_start:
{
lean_object* v_stateStack_2078_; 
v_stateStack_2078_ = lean_ctor_get(v_s_2077_, 0);
if (!lean_is_scalar(v_stateStack_2078_))
{
lean_object* v_head_2079_; lean_object* v_scopedEntries_2080_; lean_object* v_newEntries_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2101_; 
lean_inc_ref(v_stateStack_2078_);
v_head_2079_ = lean_ctor_get(v_stateStack_2078_, 0);
lean_inc(v_head_2079_);
v_scopedEntries_2080_ = lean_ctor_get(v_s_2077_, 1);
v_newEntries_2081_ = lean_ctor_get(v_s_2077_, 2);
v_isSharedCheck_2101_ = !lean_is_exclusive(v_s_2077_);
if (v_isSharedCheck_2101_ == 0)
{
lean_object* v_unused_2102_; 
v_unused_2102_ = lean_ctor_get(v_s_2077_, 0);
lean_dec(v_unused_2102_);
v___x_2083_ = v_s_2077_;
v_isShared_2084_ = v_isSharedCheck_2101_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_newEntries_2081_);
lean_inc(v_scopedEntries_2080_);
lean_dec(v_s_2077_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2101_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v_state_2085_; lean_object* v_activeScopes_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2099_; 
v_state_2085_ = lean_ctor_get(v_head_2079_, 0);
v_activeScopes_2086_ = lean_ctor_get(v_head_2079_, 1);
v_isSharedCheck_2099_ = !lean_is_exclusive(v_head_2079_);
if (v_isSharedCheck_2099_ == 0)
{
lean_object* v_unused_2100_; 
v_unused_2100_ = lean_ctor_get(v_head_2079_, 2);
lean_dec(v_unused_2100_);
v___x_2088_ = v_head_2079_;
v_isShared_2089_ = v_isSharedCheck_2099_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_activeScopes_2086_);
lean_inc(v_state_2085_);
lean_dec(v_head_2079_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2099_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
uint8_t v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2093_; 
v___x_2090_ = 1;
v___x_2091_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
if (v_isShared_2089_ == 0)
{
lean_ctor_set(v___x_2088_, 2, v___x_2091_);
v___x_2093_ = v___x_2088_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v_state_2085_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_activeScopes_2086_);
lean_ctor_set(v_reuseFailAlloc_2098_, 2, v___x_2091_);
v___x_2093_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
lean_ctor_set_uint8(v___x_2093_, sizeof(void*)*3, v___x_2090_);
lean_ctor_set_uint8(v___x_2093_, sizeof(void*)*3 + 1, v___x_2076_);
v___x_2094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2093_);
lean_ctor_set(v___x_2094_, 1, v_stateStack_2078_);
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 0, v___x_2094_);
v___x_2096_ = v___x_2083_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2094_);
lean_ctor_set(v_reuseFailAlloc_2097_, 1, v_scopedEntries_2080_);
lean_ctor_set(v_reuseFailAlloc_2097_, 2, v_newEntries_2081_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
}
}
else
{
return v_s_2077_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0___boxed(lean_object* v___x_2103_, lean_object* v_s_2104_){
_start:
{
uint8_t v___x_59__boxed_2105_; lean_object* v_res_2106_; 
v___x_59__boxed_2105_ = lean_unbox(v___x_2103_);
v_res_2106_ = l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(v___x_59__boxed_2105_, v_s_2104_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg(lean_object* v_ext_2110_, lean_object* v_env_2111_){
_start:
{
uint8_t v___x_2112_; lean_object* v___f_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2112_ = 0;
v___f_2113_ = ((lean_object*)(l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0));
v___x_2114_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2115_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2110_, v_env_2111_, v___x_2112_, v___f_2113_, v___x_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope(lean_object* v_00_u03b1_2116_, lean_object* v_00_u03b2_2117_, lean_object* v_00_u03c3_2118_, lean_object* v_ext_2119_, lean_object* v_env_2120_){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = l_Lean_ScopedEnvExtension_pushScope___redArg(v_ext_2119_, v_env_2120_);
return v___x_2121_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg___lam__0(lean_object* v_tail_2122_, lean_object* v_s_2123_){
_start:
{
lean_object* v_scopedEntries_2124_; lean_object* v_newEntries_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2132_; 
v_scopedEntries_2124_ = lean_ctor_get(v_s_2123_, 1);
v_newEntries_2125_ = lean_ctor_get(v_s_2123_, 2);
v_isSharedCheck_2132_ = !lean_is_exclusive(v_s_2123_);
if (v_isSharedCheck_2132_ == 0)
{
lean_object* v_unused_2133_; 
v_unused_2133_ = lean_ctor_get(v_s_2123_, 0);
lean_dec(v_unused_2133_);
v___x_2127_ = v_s_2123_;
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_newEntries_2125_);
lean_inc(v_scopedEntries_2124_);
lean_dec(v_s_2123_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2130_; 
if (v_isShared_2128_ == 0)
{
lean_ctor_set(v___x_2127_, 0, v_tail_2122_);
v___x_2130_ = v___x_2127_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v_tail_2122_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v_scopedEntries_2124_);
lean_ctor_set(v_reuseFailAlloc_2131_, 2, v_newEntries_2125_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
return v___x_2130_;
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2134_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_2135_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2134_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg(lean_object* v_ext_2136_, lean_object* v_env_2137_){
_start:
{
lean_object* v_ext_2138_; lean_object* v_toEnvExtension_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; uint8_t v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v_state_2145_; lean_object* v_stateStack_2146_; 
v_ext_2138_ = lean_ctor_get(v_ext_2136_, 1);
v_toEnvExtension_2139_ = lean_ctor_get(v_ext_2138_, 0);
v___x_2140_ = lean_box(1);
v___x_2141_ = lean_box(0);
v___x_2142_ = 0;
v___x_2143_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2144_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2143_, v_toEnvExtension_2139_, v_env_2137_, v___x_2140_, v___x_2141_, v___x_2142_);
v_state_2145_ = lean_ctor_get(v___x_2144_, 1);
lean_inc(v_state_2145_);
lean_dec(v___x_2144_);
v_stateStack_2146_ = lean_ctor_get(v_state_2145_, 0);
lean_inc(v_stateStack_2146_);
lean_dec(v_state_2145_);
if (lean_obj_tag(v_stateStack_2146_) == 1)
{
lean_object* v_tail_2147_; 
v_tail_2147_ = lean_ctor_get(v_stateStack_2146_, 1);
lean_inc(v_tail_2147_);
if (lean_obj_tag(v_tail_2147_) == 1)
{
lean_object* v_head_2148_; uint8_t v_scopeChanged_2149_; lean_object* v_scopeChangedDecls_2150_; lean_object* v___f_2151_; lean_object* v___x_2152_; 
v_head_2148_ = lean_ctor_get(v_stateStack_2146_, 0);
lean_inc(v_head_2148_);
lean_dec_ref_known(v_stateStack_2146_, 2);
v_scopeChanged_2149_ = lean_ctor_get_uint8(v_head_2148_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2150_ = lean_ctor_get(v_head_2148_, 2);
lean_inc_ref(v_scopeChangedDecls_2150_);
lean_dec(v_head_2148_);
v___f_2151_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2151_, 0, v_tail_2147_);
v___x_2152_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2136_, v_env_2137_, v_scopeChanged_2149_, v___f_2151_, v_scopeChangedDecls_2150_);
lean_dec_ref(v_scopeChangedDecls_2150_);
return v___x_2152_;
}
else
{
lean_dec_ref_known(v_stateStack_2146_, 2);
lean_dec(v_tail_2147_);
lean_dec_ref(v_ext_2136_);
return v_env_2137_;
}
}
else
{
lean_dec(v_stateStack_2146_);
lean_dec_ref(v_ext_2136_);
return v_env_2137_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope(lean_object* v_00_u03b1_2153_, lean_object* v_00_u03b2_2154_, lean_object* v_00_u03c3_2155_, lean_object* v_ext_2156_, lean_object* v_env_2157_){
_start:
{
lean_object* v___x_2158_; 
v___x_2158_ = l_Lean_ScopedEnvExtension_popScope___redArg(v_ext_2156_, v_env_2157_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(lean_object* v_a_2159_, lean_object* v_a_2160_){
_start:
{
lean_object* v_zero_2161_; uint8_t v_isZero_2162_; 
v_zero_2161_ = lean_unsigned_to_nat(0u);
v_isZero_2162_ = lean_nat_dec_eq(v_a_2159_, v_zero_2161_);
if (v_isZero_2162_ == 1)
{
return v_a_2160_;
}
else
{
if (!lean_is_scalar(v_a_2160_))
{
lean_object* v_head_2163_; lean_object* v_tail_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2185_; 
v_head_2163_ = lean_ctor_get(v_a_2160_, 0);
v_tail_2164_ = lean_ctor_get(v_a_2160_, 1);
v_isSharedCheck_2185_ = !lean_is_exclusive(v_a_2160_);
if (v_isSharedCheck_2185_ == 0)
{
v___x_2166_ = v_a_2160_;
v_isShared_2167_ = v_isSharedCheck_2185_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_tail_2164_);
lean_inc(v_head_2163_);
lean_dec(v_a_2160_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2185_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v_state_2168_; lean_object* v_activeScopes_2169_; uint8_t v_scopeChanged_2170_; lean_object* v_scopeChangedDecls_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2184_; 
v_state_2168_ = lean_ctor_get(v_head_2163_, 0);
v_activeScopes_2169_ = lean_ctor_get(v_head_2163_, 1);
v_scopeChanged_2170_ = lean_ctor_get_uint8(v_head_2163_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2171_ = lean_ctor_get(v_head_2163_, 2);
v_isSharedCheck_2184_ = !lean_is_exclusive(v_head_2163_);
if (v_isSharedCheck_2184_ == 0)
{
v___x_2173_ = v_head_2163_;
v_isShared_2174_ = v_isSharedCheck_2184_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_scopeChangedDecls_2171_);
lean_inc(v_activeScopes_2169_);
lean_inc(v_state_2168_);
lean_dec(v_head_2163_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2184_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v_one_2175_; lean_object* v_n_2176_; lean_object* v___x_2178_; 
v_one_2175_ = lean_unsigned_to_nat(1u);
v_n_2176_ = lean_nat_sub(v_a_2159_, v_one_2175_);
if (v_isShared_2174_ == 0)
{
v___x_2178_ = v___x_2173_;
goto v_reusejp_2177_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v_state_2168_);
lean_ctor_set(v_reuseFailAlloc_2183_, 1, v_activeScopes_2169_);
lean_ctor_set(v_reuseFailAlloc_2183_, 2, v_scopeChangedDecls_2171_);
lean_ctor_set_uint8(v_reuseFailAlloc_2183_, sizeof(void*)*3 + 1, v_scopeChanged_2170_);
v___x_2178_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2177_;
}
v_reusejp_2177_:
{
lean_object* v___x_2179_; lean_object* v___x_2181_; 
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*3, v_isZero_2162_);
v___x_2179_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_n_2176_, v_tail_2164_);
lean_dec(v_n_2176_);
if (v_isShared_2167_ == 0)
{
lean_ctor_set(v___x_2166_, 1, v___x_2179_);
lean_ctor_set(v___x_2166_, 0, v___x_2178_);
v___x_2181_ = v___x_2166_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v___x_2178_);
lean_ctor_set(v_reuseFailAlloc_2182_, 1, v___x_2179_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
return v___x_2181_;
}
}
}
}
}
else
{
return v_a_2160_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg___boxed(lean_object* v_a_2186_, lean_object* v_a_2187_){
_start:
{
lean_object* v_res_2188_; 
v_res_2188_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2186_, v_a_2187_);
lean_dec(v_a_2186_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(lean_object* v_00_u03c3_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_){
_start:
{
lean_object* v___x_2192_; 
v___x_2192_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2190_, v_a_2191_);
return v___x_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___boxed(lean_object* v_00_u03c3_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_){
_start:
{
lean_object* v_res_2196_; 
v_res_2196_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(v_00_u03c3_2193_, v_a_2194_, v_a_2195_);
lean_dec(v_a_2194_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(lean_object* v_depth_2197_, lean_object* v_s_2198_){
_start:
{
lean_object* v_stateStack_2199_; lean_object* v_scopedEntries_2200_; lean_object* v_newEntries_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2209_; 
v_stateStack_2199_ = lean_ctor_get(v_s_2198_, 0);
v_scopedEntries_2200_ = lean_ctor_get(v_s_2198_, 1);
v_newEntries_2201_ = lean_ctor_get(v_s_2198_, 2);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_s_2198_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2203_ = v_s_2198_;
v_isShared_2204_ = v_isSharedCheck_2209_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_newEntries_2201_);
lean_inc(v_scopedEntries_2200_);
lean_inc(v_stateStack_2199_);
lean_dec(v_s_2198_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2209_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2207_; 
v___x_2205_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_depth_2197_, v_stateStack_2199_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2205_);
v___x_2207_ = v___x_2203_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v_scopedEntries_2200_);
lean_ctor_set(v_reuseFailAlloc_2208_, 2, v_newEntries_2201_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed(lean_object* v_depth_2210_, lean_object* v_s_2211_){
_start:
{
lean_object* v_res_2212_; 
v_res_2212_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(v_depth_2210_, v_s_2211_);
lean_dec(v_depth_2210_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(lean_object* v_ext_2213_, lean_object* v_env_2214_, lean_object* v_depth_2215_){
_start:
{
lean_object* v___f_2216_; uint8_t v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___f_2216_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2216_, 0, v_depth_2215_);
v___x_2217_ = 0;
v___x_2218_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2219_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2213_, v_env_2214_, v___x_2217_, v___f_2216_, v___x_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal(lean_object* v_00_u03b1_2220_, lean_object* v_00_u03b2_2221_, lean_object* v_00_u03c3_2222_, lean_object* v_ext_2223_, lean_object* v_env_2224_, lean_object* v_depth_2225_){
_start:
{
lean_object* v___x_2226_; 
v___x_2226_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_ext_2223_, v_env_2224_, v_depth_2225_);
return v___x_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg(lean_object* v_ext_2229_, lean_object* v_b_2230_){
_start:
{
lean_object* v_descr_2231_; lean_object* v_entryDecl_x3f_2232_; 
v_descr_2231_ = lean_ctor_get(v_ext_2229_, 0);
lean_inc_ref(v_descr_2231_);
lean_dec_ref(v_ext_2229_);
v_entryDecl_x3f_2232_ = lean_ctor_get(v_descr_2231_, 8);
lean_inc(v_entryDecl_x3f_2232_);
lean_dec_ref(v_descr_2231_);
if (lean_obj_tag(v_entryDecl_x3f_2232_) == 1)
{
lean_object* v_val_2233_; lean_object* v___x_2235_; uint8_t v_isShared_2236_; uint8_t v_isSharedCheck_2241_; 
v_val_2233_ = lean_ctor_get(v_entryDecl_x3f_2232_, 0);
v_isSharedCheck_2241_ = !lean_is_exclusive(v_entryDecl_x3f_2232_);
if (v_isSharedCheck_2241_ == 0)
{
v___x_2235_ = v_entryDecl_x3f_2232_;
v_isShared_2236_ = v_isSharedCheck_2241_;
goto v_resetjp_2234_;
}
else
{
lean_inc(v_val_2233_);
lean_dec(v_entryDecl_x3f_2232_);
v___x_2235_ = lean_box(0);
v_isShared_2236_ = v_isSharedCheck_2241_;
goto v_resetjp_2234_;
}
v_resetjp_2234_:
{
lean_object* v___x_2237_; lean_object* v___x_2239_; 
v___x_2237_ = lean_apply_1(v_val_2233_, v_b_2230_);
if (v_isShared_2236_ == 0)
{
lean_ctor_set(v___x_2235_, 0, v___x_2237_);
v___x_2239_ = v___x_2235_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2237_);
v___x_2239_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
return v___x_2239_;
}
}
}
else
{
lean_object* v___x_2242_; 
lean_dec(v_entryDecl_x3f_2232_);
lean_dec(v_b_2230_);
v___x_2242_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2242_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog(lean_object* v_00_u03b1_2243_, lean_object* v_00_u03b2_2244_, lean_object* v_00_u03c3_2245_, lean_object* v_ext_2246_, lean_object* v_b_2247_){
_start:
{
lean_object* v_descr_2248_; lean_object* v_entryDecl_x3f_2249_; 
v_descr_2248_ = lean_ctor_get(v_ext_2246_, 0);
lean_inc_ref(v_descr_2248_);
lean_dec_ref(v_ext_2246_);
v_entryDecl_x3f_2249_ = lean_ctor_get(v_descr_2248_, 8);
lean_inc(v_entryDecl_x3f_2249_);
lean_dec_ref(v_descr_2248_);
if (lean_obj_tag(v_entryDecl_x3f_2249_) == 1)
{
lean_object* v_val_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2258_; 
v_val_2250_ = lean_ctor_get(v_entryDecl_x3f_2249_, 0);
v_isSharedCheck_2258_ = !lean_is_exclusive(v_entryDecl_x3f_2249_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2252_ = v_entryDecl_x3f_2249_;
v_isShared_2253_ = v_isSharedCheck_2258_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_val_2250_);
lean_dec(v_entryDecl_x3f_2249_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2258_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v___x_2254_; lean_object* v___x_2256_; 
v___x_2254_ = lean_apply_1(v_val_2250_, v_b_2247_);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 0, v___x_2254_);
v___x_2256_ = v___x_2252_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v___x_2254_);
v___x_2256_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
return v___x_2256_;
}
}
}
else
{
lean_object* v___x_2259_; 
lean_dec(v_entryDecl_x3f_2249_);
lean_dec(v_b_2247_);
v___x_2259_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0(lean_object* v_addEntryFn_2260_, lean_object* v___x_2261_, lean_object* v_s_2262_){
_start:
{
lean_object* v_importedEntries_2263_; lean_object* v_state_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2272_; 
v_importedEntries_2263_ = lean_ctor_get(v_s_2262_, 0);
v_state_2264_ = lean_ctor_get(v_s_2262_, 1);
v_isSharedCheck_2272_ = !lean_is_exclusive(v_s_2262_);
if (v_isSharedCheck_2272_ == 0)
{
v___x_2266_ = v_s_2262_;
v_isShared_2267_ = v_isSharedCheck_2272_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_state_2264_);
lean_inc(v_importedEntries_2263_);
lean_dec(v_s_2262_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2272_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v_state_2268_; lean_object* v___x_2270_; 
v_state_2268_ = lean_apply_2(v_addEntryFn_2260_, v_state_2264_, v___x_2261_);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v_state_2268_);
v___x_2270_ = v___x_2266_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2271_; 
v_reuseFailAlloc_2271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2271_, 0, v_importedEntries_2263_);
lean_ctor_set(v_reuseFailAlloc_2271_, 1, v_state_2268_);
v___x_2270_ = v_reuseFailAlloc_2271_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
return v___x_2270_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg(lean_object* v_ext_2273_, lean_object* v_env_2274_, lean_object* v_b_2275_){
_start:
{
lean_object* v_ext_2276_; lean_object* v_toEnvExtension_2277_; lean_object* v_descr_2278_; lean_object* v_addEntryFn_2279_; lean_object* v_asyncMode_2280_; uint8_t v_logWrites_2281_; lean_object* v_entryDecl_x3f_2282_; lean_object* v___x_2283_; lean_object* v___f_2284_; lean_object* v___x_2285_; lean_object* v_declName_2287_; 
v_ext_2276_ = lean_ctor_get(v_ext_2273_, 1);
lean_inc_ref(v_ext_2276_);
v_toEnvExtension_2277_ = lean_ctor_get(v_ext_2276_, 0);
lean_inc_ref(v_toEnvExtension_2277_);
v_descr_2278_ = lean_ctor_get(v_ext_2273_, 0);
lean_inc_ref(v_descr_2278_);
lean_dec_ref(v_ext_2273_);
v_addEntryFn_2279_ = lean_ctor_get(v_ext_2276_, 3);
lean_inc(v_addEntryFn_2279_);
lean_dec_ref(v_ext_2276_);
v_asyncMode_2280_ = lean_ctor_get(v_toEnvExtension_2277_, 2);
lean_inc(v_asyncMode_2280_);
v_logWrites_2281_ = lean_ctor_get_uint8(v_toEnvExtension_2277_, sizeof(void*)*6);
v_entryDecl_x3f_2282_ = lean_ctor_get(v_descr_2278_, 8);
lean_inc(v_entryDecl_x3f_2282_);
lean_dec_ref(v_descr_2278_);
lean_inc(v_b_2275_);
v___x_2283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2283_, 0, v_b_2275_);
v___f_2284_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2284_, 0, v_addEntryFn_2279_);
lean_closure_set(v___f_2284_, 1, v___x_2283_);
v___x_2285_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2282_) == 1)
{
lean_object* v_val_2292_; lean_object* v___x_2293_; 
v_val_2292_ = lean_ctor_get(v_entryDecl_x3f_2282_, 0);
lean_inc(v_val_2292_);
lean_dec_ref_known(v_entryDecl_x3f_2282_, 1);
v___x_2293_ = lean_apply_1(v_val_2292_, v_b_2275_);
v_declName_2287_ = v___x_2293_;
goto v___jp_2286_;
}
else
{
lean_dec(v_entryDecl_x3f_2282_);
lean_dec(v_b_2275_);
v_declName_2287_ = v___x_2285_;
goto v___jp_2286_;
}
v___jp_2286_:
{
uint8_t v___x_2288_; 
v___x_2288_ = 1;
if (v_logWrites_2281_ == 0)
{
lean_object* v___x_2289_; 
lean_dec(v_declName_2287_);
v___x_2289_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2277_, v_env_2274_, v___f_2284_, v_asyncMode_2280_, v___x_2285_, v___x_2288_);
lean_dec(v_asyncMode_2280_);
return v___x_2289_;
}
else
{
lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2290_ = l_Lean_Environment_logDeclChange(v_env_2274_, v_declName_2287_);
v___x_2291_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2277_, v___x_2290_, v___f_2284_, v_asyncMode_2280_, v___x_2285_, v___x_2288_);
lean_dec(v_asyncMode_2280_);
return v___x_2291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry(lean_object* v_00_u03b1_2294_, lean_object* v_00_u03b2_2295_, lean_object* v_00_u03c3_2296_, lean_object* v_ext_2297_, lean_object* v_env_2298_, lean_object* v_b_2299_){
_start:
{
lean_object* v___x_2300_; 
v___x_2300_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2297_, v_env_2298_, v_b_2299_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry___redArg(lean_object* v_ext_2301_, lean_object* v_env_2302_, lean_object* v_namespaceName_2303_, lean_object* v_b_2304_){
_start:
{
lean_object* v_ext_2305_; lean_object* v_toEnvExtension_2306_; lean_object* v_descr_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2328_; 
v_ext_2305_ = lean_ctor_get(v_ext_2301_, 1);
lean_inc_ref(v_ext_2305_);
v_toEnvExtension_2306_ = lean_ctor_get(v_ext_2305_, 0);
lean_inc_ref(v_toEnvExtension_2306_);
v_descr_2307_ = lean_ctor_get(v_ext_2301_, 0);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_ext_2301_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; 
v_unused_2329_ = lean_ctor_get(v_ext_2301_, 1);
lean_dec(v_unused_2329_);
v___x_2309_ = v_ext_2301_;
v_isShared_2310_ = v_isSharedCheck_2328_;
goto v_resetjp_2308_;
}
else
{
lean_inc(v_descr_2307_);
lean_dec(v_ext_2301_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2328_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v_addEntryFn_2311_; lean_object* v_asyncMode_2312_; uint8_t v_logWrites_2313_; lean_object* v_entryDecl_x3f_2314_; lean_object* v___x_2316_; 
v_addEntryFn_2311_ = lean_ctor_get(v_ext_2305_, 3);
lean_inc(v_addEntryFn_2311_);
lean_dec_ref(v_ext_2305_);
v_asyncMode_2312_ = lean_ctor_get(v_toEnvExtension_2306_, 2);
lean_inc(v_asyncMode_2312_);
v_logWrites_2313_ = lean_ctor_get_uint8(v_toEnvExtension_2306_, sizeof(void*)*6);
v_entryDecl_x3f_2314_ = lean_ctor_get(v_descr_2307_, 8);
lean_inc(v_entryDecl_x3f_2314_);
lean_dec_ref(v_descr_2307_);
lean_inc(v_b_2304_);
if (v_isShared_2310_ == 0)
{
lean_ctor_set_tag(v___x_2309_, 1);
lean_ctor_set(v___x_2309_, 1, v_b_2304_);
lean_ctor_set(v___x_2309_, 0, v_namespaceName_2303_);
v___x_2316_ = v___x_2309_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v_namespaceName_2303_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_b_2304_);
v___x_2316_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
lean_object* v___f_2317_; lean_object* v___x_2318_; lean_object* v_declName_2320_; 
v___f_2317_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2317_, 0, v_addEntryFn_2311_);
lean_closure_set(v___f_2317_, 1, v___x_2316_);
v___x_2318_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2314_) == 1)
{
lean_object* v_val_2325_; lean_object* v___x_2326_; 
v_val_2325_ = lean_ctor_get(v_entryDecl_x3f_2314_, 0);
lean_inc(v_val_2325_);
lean_dec_ref_known(v_entryDecl_x3f_2314_, 1);
v___x_2326_ = lean_apply_1(v_val_2325_, v_b_2304_);
v_declName_2320_ = v___x_2326_;
goto v___jp_2319_;
}
else
{
lean_dec(v_entryDecl_x3f_2314_);
lean_dec(v_b_2304_);
v_declName_2320_ = v___x_2318_;
goto v___jp_2319_;
}
v___jp_2319_:
{
uint8_t v___x_2321_; 
v___x_2321_ = 1;
if (v_logWrites_2313_ == 0)
{
lean_object* v___x_2322_; 
lean_dec(v_declName_2320_);
v___x_2322_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2306_, v_env_2302_, v___f_2317_, v_asyncMode_2312_, v___x_2318_, v___x_2321_);
lean_dec(v_asyncMode_2312_);
return v___x_2322_;
}
else
{
lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2323_ = l_Lean_Environment_logDeclChange(v_env_2302_, v_declName_2320_);
v___x_2324_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2306_, v___x_2323_, v___f_2317_, v_asyncMode_2312_, v___x_2318_, v___x_2321_);
lean_dec(v_asyncMode_2312_);
return v___x_2324_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry(lean_object* v_00_u03b1_2330_, lean_object* v_00_u03b2_2331_, lean_object* v_00_u03c3_2332_, lean_object* v_ext_2333_, lean_object* v_env_2334_, lean_object* v_namespaceName_2335_, lean_object* v_b_2336_){
_start:
{
lean_object* v___x_2337_; 
v___x_2337_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2333_, v_env_2334_, v_namespaceName_2335_, v_b_2336_);
return v___x_2337_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg___lam__0(lean_object* v_descr_2338_, lean_object* v_b_2339_, lean_object* v_x_2340_){
_start:
{
lean_object* v_addEntry_2341_; lean_object* v___x_2342_; 
v_addEntry_2341_ = lean_ctor_get(v_descr_2338_, 4);
lean_inc(v_addEntry_2341_);
lean_dec_ref(v_descr_2338_);
v___x_2342_ = lean_apply_2(v_addEntry_2341_, v_x_2340_, v_b_2339_);
return v___x_2342_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg(lean_object* v_ext_2343_, lean_object* v_states_2344_, lean_object* v_b_2345_){
_start:
{
if (!lean_is_scalar(v_states_2344_))
{
lean_object* v_head_2346_; lean_object* v_tail_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2363_; 
v_head_2346_ = lean_ctor_get(v_states_2344_, 0);
v_tail_2347_ = lean_ctor_get(v_states_2344_, 1);
v_isSharedCheck_2363_ = !lean_is_exclusive(v_states_2344_);
if (v_isSharedCheck_2363_ == 0)
{
v___x_2349_ = v_states_2344_;
v_isShared_2350_ = v_isSharedCheck_2363_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_tail_2347_);
lean_inc(v_head_2346_);
lean_dec(v_states_2344_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2363_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v_descr_2351_; lean_object* v___f_2352_; lean_object* v___x_2353_; lean_object* v_top_2354_; uint8_t v_delimitsLocal_2355_; 
v_descr_2351_ = lean_ctor_get(v_ext_2343_, 0);
lean_inc_n(v_b_2345_, 2);
lean_inc_ref_n(v_descr_2351_, 2);
v___f_2352_ = lean_alloc_closure((void*)(l_Lean_stateStackModify___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2352_, 0, v_descr_2351_);
lean_closure_set(v___f_2352_, 1, v_b_2345_);
v___x_2353_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_2346_, v___f_2352_);
v_top_2354_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2351_, v___x_2353_, v_b_2345_);
v_delimitsLocal_2355_ = lean_ctor_get_uint8(v_top_2354_, sizeof(void*)*3);
if (v_delimitsLocal_2355_ == 0)
{
lean_object* v___x_2356_; lean_object* v___x_2358_; 
v___x_2356_ = l_Lean_stateStackModify___redArg(v_ext_2343_, v_tail_2347_, v_b_2345_);
if (v_isShared_2350_ == 0)
{
lean_ctor_set(v___x_2349_, 1, v___x_2356_);
lean_ctor_set(v___x_2349_, 0, v_top_2354_);
v___x_2358_ = v___x_2349_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_top_2354_);
lean_ctor_set(v_reuseFailAlloc_2359_, 1, v___x_2356_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
else
{
lean_object* v___x_2361_; 
lean_dec(v_b_2345_);
lean_dec_ref(v_ext_2343_);
if (v_isShared_2350_ == 0)
{
lean_ctor_set(v___x_2349_, 0, v_top_2354_);
v___x_2361_ = v___x_2349_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v_top_2354_);
lean_ctor_set(v_reuseFailAlloc_2362_, 1, v_tail_2347_);
v___x_2361_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
return v___x_2361_;
}
}
}
}
else
{
lean_dec(v_b_2345_);
lean_dec_ref(v_ext_2343_);
return v_states_2344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify(lean_object* v_00_u03b1_2364_, lean_object* v_00_u03b2_2365_, lean_object* v_00_u03c3_2366_, lean_object* v_ext_2367_, lean_object* v_states_2368_, lean_object* v_b_2369_){
_start:
{
lean_object* v___x_2370_; 
v___x_2370_ = l_Lean_stateStackModify___redArg(v_ext_2367_, v_states_2368_, v_b_2369_);
return v___x_2370_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0(lean_object* v_ext_2371_, lean_object* v_b_2372_, lean_object* v_ps_2373_){
_start:
{
lean_object* v_state_2374_; lean_object* v_importedEntries_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2393_; 
v_state_2374_ = lean_ctor_get(v_ps_2373_, 1);
v_importedEntries_2375_ = lean_ctor_get(v_ps_2373_, 0);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_ps_2373_);
if (v_isSharedCheck_2393_ == 0)
{
v___x_2377_ = v_ps_2373_;
v_isShared_2378_ = v_isSharedCheck_2393_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_state_2374_);
lean_inc(v_importedEntries_2375_);
lean_dec(v_ps_2373_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2393_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v_stateStack_2379_; lean_object* v_scopedEntries_2380_; lean_object* v_newEntries_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2392_; 
v_stateStack_2379_ = lean_ctor_get(v_state_2374_, 0);
v_scopedEntries_2380_ = lean_ctor_get(v_state_2374_, 1);
v_newEntries_2381_ = lean_ctor_get(v_state_2374_, 2);
v_isSharedCheck_2392_ = !lean_is_exclusive(v_state_2374_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2383_ = v_state_2374_;
v_isShared_2384_ = v_isSharedCheck_2392_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_newEntries_2381_);
lean_inc(v_scopedEntries_2380_);
lean_inc(v_stateStack_2379_);
lean_dec(v_state_2374_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2392_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2385_; lean_object* v___x_2387_; 
v___x_2385_ = l_Lean_stateStackModify___redArg(v_ext_2371_, v_stateStack_2379_, v_b_2372_);
if (v_isShared_2384_ == 0)
{
lean_ctor_set(v___x_2383_, 0, v___x_2385_);
v___x_2387_ = v___x_2383_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2385_);
lean_ctor_set(v_reuseFailAlloc_2391_, 1, v_scopedEntries_2380_);
lean_ctor_set(v_reuseFailAlloc_2391_, 2, v_newEntries_2381_);
v___x_2387_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
lean_object* v___x_2389_; 
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 1, v___x_2387_);
v___x_2389_ = v___x_2377_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_importedEntries_2375_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v___x_2387_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
return v___x_2389_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg(lean_object* v_ext_2394_, lean_object* v_env_2395_, lean_object* v_b_2396_){
_start:
{
lean_object* v_descr_2397_; lean_object* v_ext_2398_; lean_object* v_entryDecl_x3f_2399_; lean_object* v___f_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; lean_object* v_declName_2405_; 
v_descr_2397_ = lean_ctor_get(v_ext_2394_, 0);
v_ext_2398_ = lean_ctor_get(v_ext_2394_, 1);
lean_inc_ref(v_ext_2398_);
v_entryDecl_x3f_2399_ = lean_ctor_get(v_descr_2397_, 8);
lean_inc(v_entryDecl_x3f_2399_);
lean_inc(v_b_2396_);
v___f_2400_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2400_, 0, v_ext_2394_);
lean_closure_set(v___f_2400_, 1, v_b_2396_);
v___x_2401_ = lean_box(1);
v___x_2402_ = lean_box(0);
v___x_2403_ = 1;
if (lean_obj_tag(v_entryDecl_x3f_2399_) == 1)
{
lean_object* v_val_2411_; lean_object* v___x_2412_; 
v_val_2411_ = lean_ctor_get(v_entryDecl_x3f_2399_, 0);
lean_inc(v_val_2411_);
lean_dec_ref_known(v_entryDecl_x3f_2399_, 1);
v___x_2412_ = lean_apply_1(v_val_2411_, v_b_2396_);
v_declName_2405_ = v___x_2412_;
goto v___jp_2404_;
}
else
{
lean_dec(v_entryDecl_x3f_2399_);
lean_dec(v_b_2396_);
v_declName_2405_ = v___x_2402_;
goto v___jp_2404_;
}
v___jp_2404_:
{
lean_object* v_toEnvExtension_2406_; uint8_t v_logWrites_2407_; 
v_toEnvExtension_2406_ = lean_ctor_get(v_ext_2398_, 0);
lean_inc_ref(v_toEnvExtension_2406_);
lean_dec_ref(v_ext_2398_);
v_logWrites_2407_ = lean_ctor_get_uint8(v_toEnvExtension_2406_, sizeof(void*)*6);
if (v_logWrites_2407_ == 0)
{
lean_object* v___x_2408_; 
lean_dec(v_declName_2405_);
v___x_2408_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2406_, v_env_2395_, v___f_2400_, v___x_2401_, v___x_2402_, v___x_2403_);
return v___x_2408_;
}
else
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2409_ = l_Lean_Environment_logDeclChange(v_env_2395_, v_declName_2405_);
v___x_2410_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2406_, v___x_2409_, v___f_2400_, v___x_2401_, v___x_2402_, v___x_2403_);
return v___x_2410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry(lean_object* v_00_u03b1_2413_, lean_object* v_00_u03b2_2414_, lean_object* v_00_u03c3_2415_, lean_object* v_ext_2416_, lean_object* v_env_2417_, lean_object* v_b_2418_){
_start:
{
lean_object* v___x_2419_; 
v___x_2419_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2416_, v_env_2417_, v_b_2418_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object* v_env_2420_, lean_object* v_ext_2421_, lean_object* v_b_2422_, uint8_t v_kind_2423_, lean_object* v_namespaceName_2424_){
_start:
{
switch(v_kind_2423_)
{
case 0:
{
lean_object* v___x_2425_; 
lean_dec(v_namespaceName_2424_);
v___x_2425_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2421_, v_env_2420_, v_b_2422_);
return v___x_2425_;
}
case 1:
{
lean_object* v___x_2426_; 
lean_dec(v_namespaceName_2424_);
v___x_2426_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2421_, v_env_2420_, v_b_2422_);
return v___x_2426_;
}
case 2:
{
lean_object* v___x_2427_; 
v___x_2427_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2421_, v_env_2420_, v_namespaceName_2424_, v_b_2422_);
return v___x_2427_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg___boxed(lean_object* v_env_2428_, lean_object* v_ext_2429_, lean_object* v_b_2430_, lean_object* v_kind_2431_, lean_object* v_namespaceName_2432_){
_start:
{
uint8_t v_kind_boxed_2433_; lean_object* v_res_2434_; 
v_kind_boxed_2433_ = lean_unbox(v_kind_2431_);
v_res_2434_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2428_, v_ext_2429_, v_b_2430_, v_kind_boxed_2433_, v_namespaceName_2432_);
return v_res_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore(lean_object* v_00_u03b1_2435_, lean_object* v_00_u03b2_2436_, lean_object* v_00_u03c3_2437_, lean_object* v_env_2438_, lean_object* v_ext_2439_, lean_object* v_b_2440_, uint8_t v_kind_2441_, lean_object* v_namespaceName_2442_){
_start:
{
lean_object* v___x_2443_; 
v___x_2443_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2438_, v_ext_2439_, v_b_2440_, v_kind_2441_, v_namespaceName_2442_);
return v___x_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___boxed(lean_object* v_00_u03b1_2444_, lean_object* v_00_u03b2_2445_, lean_object* v_00_u03c3_2446_, lean_object* v_env_2447_, lean_object* v_ext_2448_, lean_object* v_b_2449_, lean_object* v_kind_2450_, lean_object* v_namespaceName_2451_){
_start:
{
uint8_t v_kind_boxed_2452_; lean_object* v_res_2453_; 
v_kind_boxed_2452_ = lean_unbox(v_kind_2450_);
v_res_2453_ = l_Lean_ScopedEnvExtension_addCore(v_00_u03b1_2444_, v_00_u03b2_2445_, v_00_u03c3_2446_, v_env_2447_, v_ext_2448_, v_b_2449_, v_kind_boxed_2452_, v_namespaceName_2451_);
return v_res_2453_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0(lean_object* v_ext_2454_, lean_object* v_b_2455_, uint8_t v_kind_2456_, lean_object* v_ns_2457_, lean_object* v_x_2458_){
_start:
{
lean_object* v___x_2459_; 
v___x_2459_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_x_2458_, v_ext_2454_, v_b_2455_, v_kind_2456_, v_ns_2457_);
return v___x_2459_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed(lean_object* v_ext_2460_, lean_object* v_b_2461_, lean_object* v_kind_2462_, lean_object* v_ns_2463_, lean_object* v_x_2464_){
_start:
{
uint8_t v_kind_boxed_2465_; lean_object* v_res_2466_; 
v_kind_boxed_2465_ = lean_unbox(v_kind_2462_);
v_res_2466_ = l_Lean_ScopedEnvExtension_add___redArg___lam__0(v_ext_2460_, v_b_2461_, v_kind_boxed_2465_, v_ns_2463_, v_x_2464_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1(lean_object* v_inst_2467_, lean_object* v_ext_2468_, lean_object* v_b_2469_, uint8_t v_kind_2470_, lean_object* v_ns_2471_){
_start:
{
lean_object* v_modifyEnv_2472_; lean_object* v___x_2473_; lean_object* v___f_2474_; lean_object* v___x_2475_; 
v_modifyEnv_2472_ = lean_ctor_get(v_inst_2467_, 1);
lean_inc(v_modifyEnv_2472_);
lean_dec_ref(v_inst_2467_);
v___x_2473_ = lean_box(v_kind_2470_);
v___f_2474_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2474_, 0, v_ext_2468_);
lean_closure_set(v___f_2474_, 1, v_b_2469_);
lean_closure_set(v___f_2474_, 2, v___x_2473_);
lean_closure_set(v___f_2474_, 3, v_ns_2471_);
v___x_2475_ = lean_apply_1(v_modifyEnv_2472_, v___f_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed(lean_object* v_inst_2476_, lean_object* v_ext_2477_, lean_object* v_b_2478_, lean_object* v_kind_2479_, lean_object* v_ns_2480_){
_start:
{
uint8_t v_kind_boxed_2481_; lean_object* v_res_2482_; 
v_kind_boxed_2481_ = lean_unbox(v_kind_2479_);
v_res_2482_ = l_Lean_ScopedEnvExtension_add___redArg___lam__1(v_inst_2476_, v_ext_2477_, v_b_2478_, v_kind_boxed_2481_, v_ns_2480_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg(lean_object* v_inst_2483_, lean_object* v_inst_2484_, lean_object* v_inst_2485_, lean_object* v_ext_2486_, lean_object* v_b_2487_, uint8_t v_kind_2488_){
_start:
{
lean_object* v_toBind_2489_; lean_object* v_getCurrNamespace_2490_; lean_object* v___x_2491_; lean_object* v___f_2492_; lean_object* v___x_2493_; 
v_toBind_2489_ = lean_ctor_get(v_inst_2483_, 1);
lean_inc(v_toBind_2489_);
lean_dec_ref(v_inst_2483_);
v_getCurrNamespace_2490_ = lean_ctor_get(v_inst_2484_, 0);
lean_inc(v_getCurrNamespace_2490_);
lean_dec_ref(v_inst_2484_);
v___x_2491_ = lean_box(v_kind_2488_);
v___f_2492_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2492_, 0, v_inst_2485_);
lean_closure_set(v___f_2492_, 1, v_ext_2486_);
lean_closure_set(v___f_2492_, 2, v_b_2487_);
lean_closure_set(v___f_2492_, 3, v___x_2491_);
v___x_2493_ = lean_apply_4(v_toBind_2489_, lean_box(0), lean_box(0), v_getCurrNamespace_2490_, v___f_2492_);
return v___x_2493_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___boxed(lean_object* v_inst_2494_, lean_object* v_inst_2495_, lean_object* v_inst_2496_, lean_object* v_ext_2497_, lean_object* v_b_2498_, lean_object* v_kind_2499_){
_start:
{
uint8_t v_kind_boxed_2500_; lean_object* v_res_2501_; 
v_kind_boxed_2500_ = lean_unbox(v_kind_2499_);
v_res_2501_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2494_, v_inst_2495_, v_inst_2496_, v_ext_2497_, v_b_2498_, v_kind_boxed_2500_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add(lean_object* v_m_2502_, lean_object* v_00_u03b1_2503_, lean_object* v_00_u03b2_2504_, lean_object* v_00_u03c3_2505_, lean_object* v_inst_2506_, lean_object* v_inst_2507_, lean_object* v_inst_2508_, lean_object* v_ext_2509_, lean_object* v_b_2510_, uint8_t v_kind_2511_){
_start:
{
lean_object* v___x_2512_; 
v___x_2512_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2506_, v_inst_2507_, v_inst_2508_, v_ext_2509_, v_b_2510_, v_kind_2511_);
return v___x_2512_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___boxed(lean_object* v_m_2513_, lean_object* v_00_u03b1_2514_, lean_object* v_00_u03b2_2515_, lean_object* v_00_u03c3_2516_, lean_object* v_inst_2517_, lean_object* v_inst_2518_, lean_object* v_inst_2519_, lean_object* v_ext_2520_, lean_object* v_b_2521_, lean_object* v_kind_2522_){
_start:
{
uint8_t v_kind_boxed_2523_; lean_object* v_res_2524_; 
v_kind_boxed_2523_ = lean_unbox(v_kind_2522_);
v_res_2524_ = l_Lean_ScopedEnvExtension_add(v_m_2513_, v_00_u03b1_2514_, v_00_u03b2_2515_, v_00_u03c3_2516_, v_inst_2517_, v_inst_2518_, v_inst_2519_, v_ext_2520_, v_b_2521_, v_kind_boxed_2523_);
return v_res_2524_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2528_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__2));
v___x_2529_ = lean_unsigned_to_nat(16u);
v___x_2530_ = lean_unsigned_to_nat(340u);
v___x_2531_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__1));
v___x_2532_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__0));
v___x_2533_ = l_mkPanicMessageWithDecl(v___x_2532_, v___x_2531_, v___x_2530_, v___x_2529_, v___x_2528_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object* v_inst_2534_, lean_object* v_ext_2535_, lean_object* v_env_2536_, lean_object* v_asyncMode_2537_, uint8_t v_genRecorded_2538_){
_start:
{
lean_object* v_ext_2539_; lean_object* v_toEnvExtension_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v_state_2544_; lean_object* v_stateStack_2545_; 
v_ext_2539_ = lean_ctor_get(v_ext_2535_, 1);
v_toEnvExtension_2540_ = lean_ctor_get(v_ext_2539_, 0);
v___x_2541_ = lean_box(0);
v___x_2542_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2543_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2542_, v_toEnvExtension_2540_, v_env_2536_, v_asyncMode_2537_, v___x_2541_, v_genRecorded_2538_);
v_state_2544_ = lean_ctor_get(v___x_2543_, 1);
lean_inc(v_state_2544_);
lean_dec(v___x_2543_);
v_stateStack_2545_ = lean_ctor_get(v_state_2544_, 0);
lean_inc(v_stateStack_2545_);
lean_dec(v_state_2544_);
if (lean_obj_tag(v_stateStack_2545_) == 1)
{
lean_object* v_head_2546_; lean_object* v_state_2547_; lean_object* v___x_2548_; 
v_head_2546_ = lean_ctor_get(v_stateStack_2545_, 0);
lean_inc(v_head_2546_);
lean_dec_ref_known(v_stateStack_2545_, 2);
v_state_2547_ = lean_ctor_get(v_head_2546_, 0);
lean_inc_ref(v_state_2547_);
lean_dec(v_head_2546_);
v___x_2548_ = lean_thunk_get_own(v_state_2547_);
lean_dec_ref(v_state_2547_);
return v___x_2548_;
}
else
{
lean_object* v___x_2549_; lean_object* v___x_2550_; 
lean_dec(v_stateStack_2545_);
v___x_2549_ = lean_obj_once(&l_Lean_ScopedEnvExtension_getState___redArg___closed__3, &l_Lean_ScopedEnvExtension_getState___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3);
v___x_2550_ = l_panic___redArg(v_inst_2534_, v___x_2549_);
return v___x_2550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg___boxed(lean_object* v_inst_2551_, lean_object* v_ext_2552_, lean_object* v_env_2553_, lean_object* v_asyncMode_2554_, lean_object* v_genRecorded_2555_){
_start:
{
uint8_t v_genRecorded_boxed_2556_; lean_object* v_res_2557_; 
v_genRecorded_boxed_2556_ = lean_unbox(v_genRecorded_2555_);
v_res_2557_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2551_, v_ext_2552_, v_env_2553_, v_asyncMode_2554_, v_genRecorded_boxed_2556_);
lean_dec(v_asyncMode_2554_);
lean_dec_ref(v_env_2553_);
lean_dec_ref(v_ext_2552_);
lean_dec(v_inst_2551_);
return v_res_2557_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState(lean_object* v_00_u03c3_2558_, lean_object* v_00_u03b1_2559_, lean_object* v_00_u03b2_2560_, lean_object* v_inst_2561_, lean_object* v_ext_2562_, lean_object* v_env_2563_, lean_object* v_asyncMode_2564_, uint8_t v_genRecorded_2565_){
_start:
{
lean_object* v___x_2566_; 
v___x_2566_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2561_, v_ext_2562_, v_env_2563_, v_asyncMode_2564_, v_genRecorded_2565_);
return v___x_2566_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___boxed(lean_object* v_00_u03c3_2567_, lean_object* v_00_u03b1_2568_, lean_object* v_00_u03b2_2569_, lean_object* v_inst_2570_, lean_object* v_ext_2571_, lean_object* v_env_2572_, lean_object* v_asyncMode_2573_, lean_object* v_genRecorded_2574_){
_start:
{
uint8_t v_genRecorded_boxed_2575_; lean_object* v_res_2576_; 
v_genRecorded_boxed_2575_ = lean_unbox(v_genRecorded_2574_);
v_res_2576_ = l_Lean_ScopedEnvExtension_getState(v_00_u03c3_2567_, v_00_u03b1_2568_, v_00_u03b2_2569_, v_inst_2570_, v_ext_2571_, v_env_2572_, v_asyncMode_2573_, v_genRecorded_boxed_2575_);
lean_dec(v_asyncMode_2573_);
lean_dec_ref(v_env_2572_);
lean_dec_ref(v_ext_2571_);
lean_dec(v_inst_2570_);
return v_res_2576_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0(lean_object* v___y_2577_, lean_object* v_tail_2578_, lean_object* v_s_2579_){
_start:
{
lean_object* v_scopedEntries_2580_; lean_object* v_newEntries_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2589_; 
v_scopedEntries_2580_ = lean_ctor_get(v_s_2579_, 1);
v_newEntries_2581_ = lean_ctor_get(v_s_2579_, 2);
v_isSharedCheck_2589_ = !lean_is_exclusive(v_s_2579_);
if (v_isSharedCheck_2589_ == 0)
{
lean_object* v_unused_2590_; 
v_unused_2590_ = lean_ctor_get(v_s_2579_, 0);
lean_dec(v_unused_2590_);
v___x_2583_ = v_s_2579_;
v_isShared_2584_ = v_isSharedCheck_2589_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_newEntries_2581_);
lean_inc(v_scopedEntries_2580_);
lean_dec(v_s_2579_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2589_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2585_; lean_object* v___x_2587_; 
v___x_2585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2585_, 0, v___y_2577_);
lean_ctor_set(v___x_2585_, 1, v_tail_2578_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 0, v___x_2585_);
v___x_2587_ = v___x_2583_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v_scopedEntries_2580_);
lean_ctor_set(v_reuseFailAlloc_2588_, 2, v_newEntries_2581_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0(lean_object* v_descr_2591_, lean_object* v___x_2592_, lean_object* v_x_2593_){
_start:
{
lean_object* v_addEntry_2594_; lean_object* v___x_2595_; 
v_addEntry_2594_ = lean_ctor_get(v_descr_2591_, 4);
lean_inc(v_addEntry_2594_);
lean_dec_ref(v_descr_2591_);
v___x_2595_ = lean_apply_2(v_addEntry_2594_, v_x_2593_, v___x_2592_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(lean_object* v_ext_2596_, lean_object* v_as_2597_, size_t v_i_2598_, size_t v_stop_2599_, lean_object* v_b_2600_){
_start:
{
uint8_t v___x_2601_; 
v___x_2601_ = lean_usize_dec_eq(v_i_2598_, v_stop_2599_);
if (v___x_2601_ == 0)
{
lean_object* v_descr_2602_; lean_object* v___x_2603_; lean_object* v___f_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; size_t v___x_2607_; size_t v___x_2608_; 
v_descr_2602_ = lean_ctor_get(v_ext_2596_, 0);
v___x_2603_ = lean_array_uget_borrowed(v_as_2597_, v_i_2598_);
lean_inc_n(v___x_2603_, 2);
lean_inc_ref_n(v_descr_2602_, 2);
v___f_2604_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2604_, 0, v_descr_2602_);
lean_closure_set(v___f_2604_, 1, v___x_2603_);
v___x_2605_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_b_2600_, v___f_2604_);
v___x_2606_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2602_, v___x_2605_, v___x_2603_);
v___x_2607_ = ((size_t)1ULL);
v___x_2608_ = lean_usize_add(v_i_2598_, v___x_2607_);
v_i_2598_ = v___x_2608_;
v_b_2600_ = v___x_2606_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2596_);
return v_b_2600_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___boxed(lean_object* v_ext_2610_, lean_object* v_as_2611_, lean_object* v_i_2612_, lean_object* v_stop_2613_, lean_object* v_b_2614_){
_start:
{
size_t v_i_boxed_2615_; size_t v_stop_boxed_2616_; lean_object* v_res_2617_; 
v_i_boxed_2615_ = lean_unbox_usize(v_i_2612_);
lean_dec(v_i_2612_);
v_stop_boxed_2616_ = lean_unbox_usize(v_stop_2613_);
lean_dec(v_stop_2613_);
v_res_2617_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2610_, v_as_2611_, v_i_boxed_2615_, v_stop_boxed_2616_, v_b_2614_);
lean_dec_ref(v_as_2611_);
return v_res_2617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(lean_object* v_ext_2618_, lean_object* v_x_2619_, lean_object* v_x_2620_){
_start:
{
if (lean_ptr_tag(v_x_2619_) == 0)
{
lean_object* v_cs_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; uint8_t v___x_2624_; 
v_cs_2621_ = lean_ctor_get(v_x_2619_, 0);
v___x_2622_ = lean_unsigned_to_nat(0u);
v___x_2623_ = lean_array_get_size(v_cs_2621_);
v___x_2624_ = lean_nat_dec_lt(v___x_2622_, v___x_2623_);
if (v___x_2624_ == 0)
{
lean_dec_ref(v_ext_2618_);
return v_x_2620_;
}
else
{
size_t v___x_2625_; size_t v___x_2626_; lean_object* v___x_2627_; 
v___x_2625_ = ((size_t)0ULL);
v___x_2626_ = lean_usize_of_nat(v___x_2623_);
v___x_2627_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2618_, v_cs_2621_, v___x_2625_, v___x_2626_, v_x_2620_);
return v___x_2627_;
}
}
else
{
lean_object* v_vs_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; 
v_vs_2628_ = lean_ctor_get(v_x_2619_, 0);
v___x_2629_ = lean_unsigned_to_nat(0u);
v___x_2630_ = lean_array_get_size(v_vs_2628_);
v___x_2631_ = lean_nat_dec_lt(v___x_2629_, v___x_2630_);
if (v___x_2631_ == 0)
{
lean_dec_ref(v_ext_2618_);
return v_x_2620_;
}
else
{
size_t v___x_2632_; size_t v___x_2633_; lean_object* v___x_2634_; 
v___x_2632_ = ((size_t)0ULL);
v___x_2633_ = lean_usize_of_nat(v___x_2630_);
v___x_2634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2618_, v_vs_2628_, v___x_2632_, v___x_2633_, v_x_2620_);
return v___x_2634_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(lean_object* v_ext_2635_, lean_object* v_as_2636_, size_t v_i_2637_, size_t v_stop_2638_, lean_object* v_b_2639_){
_start:
{
uint8_t v___x_2640_; 
v___x_2640_ = lean_usize_dec_eq(v_i_2637_, v_stop_2638_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; lean_object* v___x_2642_; size_t v___x_2643_; size_t v___x_2644_; 
v___x_2641_ = lean_array_uget_borrowed(v_as_2636_, v_i_2637_);
lean_inc_ref(v_ext_2635_);
v___x_2642_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2635_, v___x_2641_, v_b_2639_);
v___x_2643_ = ((size_t)1ULL);
v___x_2644_ = lean_usize_add(v_i_2637_, v___x_2643_);
v_i_2637_ = v___x_2644_;
v_b_2639_ = v___x_2642_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2635_);
return v_b_2639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_ext_2646_, lean_object* v_as_2647_, lean_object* v_i_2648_, lean_object* v_stop_2649_, lean_object* v_b_2650_){
_start:
{
size_t v_i_boxed_2651_; size_t v_stop_boxed_2652_; lean_object* v_res_2653_; 
v_i_boxed_2651_ = lean_unbox_usize(v_i_2648_);
lean_dec(v_i_2648_);
v_stop_boxed_2652_ = lean_unbox_usize(v_stop_2649_);
lean_dec(v_stop_2649_);
v_res_2653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2646_, v_as_2647_, v_i_boxed_2651_, v_stop_boxed_2652_, v_b_2650_);
lean_dec_ref(v_as_2647_);
return v_res_2653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg___boxed(lean_object* v_ext_2654_, lean_object* v_x_2655_, lean_object* v_x_2656_){
_start:
{
lean_object* v_res_2657_; 
v_res_2657_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2654_, v_x_2655_, v_x_2656_);
lean_dec_ref(v_x_2655_);
return v_res_2657_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2658_; 
v___x_2658_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(lean_object* v_ext_2659_, lean_object* v_x_2660_, size_t v_x_2661_, size_t v_x_2662_, lean_object* v_x_2663_){
_start:
{
if (lean_ptr_tag(v_x_2660_) == 0)
{
lean_object* v_cs_2664_; lean_object* v___x_2665_; size_t v___x_2666_; lean_object* v_j_2667_; lean_object* v___x_2668_; size_t v___x_2669_; size_t v___x_2670_; size_t v___x_2671_; size_t v___x_2672_; size_t v___x_2673_; size_t v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; uint8_t v___x_2679_; 
v_cs_2664_ = lean_ctor_get(v_x_2660_, 0);
v___x_2665_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2666_ = lean_usize_shift_right(v_x_2661_, v_x_2662_);
v_j_2667_ = lean_usize_to_nat(v___x_2666_);
v___x_2668_ = lean_array_get_borrowed(v___x_2665_, v_cs_2664_, v_j_2667_);
v___x_2669_ = ((size_t)1ULL);
v___x_2670_ = lean_usize_shift_left(v___x_2669_, v_x_2662_);
v___x_2671_ = lean_usize_sub(v___x_2670_, v___x_2669_);
v___x_2672_ = lean_usize_land(v_x_2661_, v___x_2671_);
v___x_2673_ = ((size_t)5ULL);
v___x_2674_ = lean_usize_sub(v_x_2662_, v___x_2673_);
lean_inc_ref(v_ext_2659_);
v___x_2675_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2659_, v___x_2668_, v___x_2672_, v___x_2674_, v_x_2663_);
v___x_2676_ = lean_unsigned_to_nat(1u);
v___x_2677_ = lean_nat_add(v_j_2667_, v___x_2676_);
lean_dec(v_j_2667_);
v___x_2678_ = lean_array_get_size(v_cs_2664_);
v___x_2679_ = lean_nat_dec_lt(v___x_2677_, v___x_2678_);
if (v___x_2679_ == 0)
{
lean_dec(v___x_2677_);
lean_dec_ref(v_ext_2659_);
return v___x_2675_;
}
else
{
size_t v___x_2680_; size_t v___x_2681_; lean_object* v___x_2682_; 
v___x_2680_ = lean_usize_of_nat(v___x_2677_);
lean_dec(v___x_2677_);
v___x_2681_ = lean_usize_of_nat(v___x_2678_);
v___x_2682_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2659_, v_cs_2664_, v___x_2680_, v___x_2681_, v___x_2675_);
return v___x_2682_;
}
}
else
{
lean_object* v_vs_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; uint8_t v___x_2686_; 
v_vs_2683_ = lean_ctor_get(v_x_2660_, 0);
v___x_2684_ = lean_usize_to_nat(v_x_2661_);
v___x_2685_ = lean_array_get_size(v_vs_2683_);
v___x_2686_ = lean_nat_dec_lt(v___x_2684_, v___x_2685_);
if (v___x_2686_ == 0)
{
lean_dec(v___x_2684_);
lean_dec_ref(v_ext_2659_);
return v_x_2663_;
}
else
{
size_t v___x_2687_; size_t v___x_2688_; lean_object* v___x_2689_; 
v___x_2687_ = lean_usize_of_nat(v___x_2684_);
lean_dec(v___x_2684_);
v___x_2688_ = lean_usize_of_nat(v___x_2685_);
v___x_2689_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2659_, v_vs_2683_, v___x_2687_, v___x_2688_, v_x_2663_);
return v___x_2689_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___boxed(lean_object* v_ext_2690_, lean_object* v_x_2691_, lean_object* v_x_2692_, lean_object* v_x_2693_, lean_object* v_x_2694_){
_start:
{
size_t v_x_1659__boxed_2695_; size_t v_x_1660__boxed_2696_; lean_object* v_res_2697_; 
v_x_1659__boxed_2695_ = lean_unbox_usize(v_x_2692_);
lean_dec(v_x_2692_);
v_x_1660__boxed_2696_ = lean_unbox_usize(v_x_2693_);
lean_dec(v_x_2693_);
v_res_2697_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2690_, v_x_2691_, v_x_1659__boxed_2695_, v_x_1660__boxed_2696_, v_x_2694_);
lean_dec_ref(v_x_2691_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(lean_object* v_ext_2698_, lean_object* v_t_2699_, lean_object* v_init_2700_, lean_object* v_start_2701_){
_start:
{
lean_object* v___x_2702_; uint8_t v___x_2703_; 
v___x_2702_ = lean_unsigned_to_nat(0u);
v___x_2703_ = lean_nat_dec_eq(v_start_2701_, v___x_2702_);
if (v___x_2703_ == 0)
{
lean_object* v_root_2704_; lean_object* v_tail_2705_; size_t v_shift_2706_; lean_object* v_tailOff_2707_; uint8_t v___x_2708_; 
v_root_2704_ = lean_ctor_get(v_t_2699_, 0);
v_tail_2705_ = lean_ctor_get(v_t_2699_, 1);
v_shift_2706_ = lean_ctor_get_usize(v_t_2699_, 4);
v_tailOff_2707_ = lean_ctor_get(v_t_2699_, 3);
v___x_2708_ = lean_nat_dec_le(v_tailOff_2707_, v_start_2701_);
if (v___x_2708_ == 0)
{
size_t v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v___x_2712_; 
v___x_2709_ = lean_usize_of_nat(v_start_2701_);
lean_inc_ref(v_ext_2698_);
v___x_2710_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2698_, v_root_2704_, v___x_2709_, v_shift_2706_, v_init_2700_);
v___x_2711_ = lean_array_get_size(v_tail_2705_);
v___x_2712_ = lean_nat_dec_lt(v___x_2702_, v___x_2711_);
if (v___x_2712_ == 0)
{
lean_dec_ref(v_ext_2698_);
return v___x_2710_;
}
else
{
size_t v___x_2713_; size_t v___x_2714_; lean_object* v___x_2715_; 
v___x_2713_ = ((size_t)0ULL);
v___x_2714_ = lean_usize_of_nat(v___x_2711_);
v___x_2715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2698_, v_tail_2705_, v___x_2713_, v___x_2714_, v___x_2710_);
return v___x_2715_;
}
}
else
{
lean_object* v___x_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v___x_2716_ = lean_nat_sub(v_start_2701_, v_tailOff_2707_);
v___x_2717_ = lean_array_get_size(v_tail_2705_);
v___x_2718_ = lean_nat_dec_lt(v___x_2716_, v___x_2717_);
if (v___x_2718_ == 0)
{
lean_dec(v___x_2716_);
lean_dec_ref(v_ext_2698_);
return v_init_2700_;
}
else
{
size_t v___x_2719_; size_t v___x_2720_; lean_object* v___x_2721_; 
v___x_2719_ = lean_usize_of_nat(v___x_2716_);
lean_dec(v___x_2716_);
v___x_2720_ = lean_usize_of_nat(v___x_2717_);
v___x_2721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2698_, v_tail_2705_, v___x_2719_, v___x_2720_, v_init_2700_);
return v___x_2721_;
}
}
}
else
{
lean_object* v_root_2722_; lean_object* v_tail_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; uint8_t v___x_2726_; 
v_root_2722_ = lean_ctor_get(v_t_2699_, 0);
v_tail_2723_ = lean_ctor_get(v_t_2699_, 1);
lean_inc_ref(v_ext_2698_);
v___x_2724_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2698_, v_root_2722_, v_init_2700_);
v___x_2725_ = lean_array_get_size(v_tail_2723_);
v___x_2726_ = lean_nat_dec_lt(v___x_2702_, v___x_2725_);
if (v___x_2726_ == 0)
{
lean_dec_ref(v_ext_2698_);
return v___x_2724_;
}
else
{
size_t v___x_2727_; size_t v___x_2728_; lean_object* v___x_2729_; 
v___x_2727_ = ((size_t)0ULL);
v___x_2728_ = lean_usize_of_nat(v___x_2725_);
v___x_2729_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2698_, v_tail_2723_, v___x_2727_, v___x_2728_, v___x_2724_);
return v___x_2729_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg___boxed(lean_object* v_ext_2730_, lean_object* v_t_2731_, lean_object* v_init_2732_, lean_object* v_start_2733_){
_start:
{
lean_object* v_res_2734_; 
v_res_2734_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2730_, v_t_2731_, v_init_2732_, v_start_2733_);
lean_dec(v_start_2733_);
lean_dec_ref(v_t_2731_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(lean_object* v_val_2735_, lean_object* v_as_2736_, size_t v_i_2737_, size_t v_stop_2738_, lean_object* v_b_2739_){
_start:
{
uint8_t v___x_2740_; 
v___x_2740_ = lean_usize_dec_eq(v_i_2737_, v_stop_2738_);
if (v___x_2740_ == 0)
{
lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; size_t v___x_2744_; size_t v___x_2745_; 
v___x_2741_ = lean_array_uget_borrowed(v_as_2736_, v_i_2737_);
lean_inc_ref(v_val_2735_);
lean_inc(v___x_2741_);
v___x_2742_ = lean_apply_1(v_val_2735_, v___x_2741_);
v___x_2743_ = lean_array_push(v_b_2739_, v___x_2742_);
v___x_2744_ = ((size_t)1ULL);
v___x_2745_ = lean_usize_add(v_i_2737_, v___x_2744_);
v_i_2737_ = v___x_2745_;
v_b_2739_ = v___x_2743_;
goto _start;
}
else
{
lean_dec_ref(v_val_2735_);
return v_b_2739_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg___boxed(lean_object* v_val_2747_, lean_object* v_as_2748_, lean_object* v_i_2749_, lean_object* v_stop_2750_, lean_object* v_b_2751_){
_start:
{
size_t v_i_boxed_2752_; size_t v_stop_boxed_2753_; lean_object* v_res_2754_; 
v_i_boxed_2752_ = lean_unbox_usize(v_i_2749_);
lean_dec(v_i_2749_);
v_stop_boxed_2753_ = lean_unbox_usize(v_stop_2750_);
lean_dec(v_stop_2750_);
v_res_2754_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2747_, v_as_2748_, v_i_boxed_2752_, v_stop_boxed_2753_, v_b_2751_);
lean_dec_ref(v_as_2748_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(lean_object* v_val_2755_, lean_object* v_x_2756_, lean_object* v_x_2757_){
_start:
{
if (lean_ptr_tag(v_x_2756_) == 0)
{
lean_object* v_cs_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; uint8_t v___x_2761_; 
v_cs_2758_ = lean_ctor_get(v_x_2756_, 0);
v___x_2759_ = lean_unsigned_to_nat(0u);
v___x_2760_ = lean_array_get_size(v_cs_2758_);
v___x_2761_ = lean_nat_dec_lt(v___x_2759_, v___x_2760_);
if (v___x_2761_ == 0)
{
lean_dec_ref(v_val_2755_);
return v_x_2757_;
}
else
{
size_t v___x_2762_; size_t v___x_2763_; lean_object* v___x_2764_; 
v___x_2762_ = ((size_t)0ULL);
v___x_2763_ = lean_usize_of_nat(v___x_2760_);
v___x_2764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2755_, v_cs_2758_, v___x_2762_, v___x_2763_, v_x_2757_);
return v___x_2764_;
}
}
else
{
lean_object* v_vs_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; uint8_t v___x_2768_; 
v_vs_2765_ = lean_ctor_get(v_x_2756_, 0);
v___x_2766_ = lean_unsigned_to_nat(0u);
v___x_2767_ = lean_array_get_size(v_vs_2765_);
v___x_2768_ = lean_nat_dec_lt(v___x_2766_, v___x_2767_);
if (v___x_2768_ == 0)
{
lean_dec_ref(v_val_2755_);
return v_x_2757_;
}
else
{
size_t v___x_2769_; size_t v___x_2770_; lean_object* v___x_2771_; 
v___x_2769_ = ((size_t)0ULL);
v___x_2770_ = lean_usize_of_nat(v___x_2767_);
v___x_2771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2755_, v_vs_2765_, v___x_2769_, v___x_2770_, v_x_2757_);
return v___x_2771_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(lean_object* v_val_2772_, lean_object* v_as_2773_, size_t v_i_2774_, size_t v_stop_2775_, lean_object* v_b_2776_){
_start:
{
uint8_t v___x_2777_; 
v___x_2777_ = lean_usize_dec_eq(v_i_2774_, v_stop_2775_);
if (v___x_2777_ == 0)
{
lean_object* v___x_2778_; lean_object* v___x_2779_; size_t v___x_2780_; size_t v___x_2781_; 
v___x_2778_ = lean_array_uget_borrowed(v_as_2773_, v_i_2774_);
lean_inc_ref(v_val_2772_);
v___x_2779_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2772_, v___x_2778_, v_b_2776_);
v___x_2780_ = ((size_t)1ULL);
v___x_2781_ = lean_usize_add(v_i_2774_, v___x_2780_);
v_i_2774_ = v___x_2781_;
v_b_2776_ = v___x_2779_;
goto _start;
}
else
{
lean_dec_ref(v_val_2772_);
return v_b_2776_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_val_2783_, lean_object* v_as_2784_, lean_object* v_i_2785_, lean_object* v_stop_2786_, lean_object* v_b_2787_){
_start:
{
size_t v_i_boxed_2788_; size_t v_stop_boxed_2789_; lean_object* v_res_2790_; 
v_i_boxed_2788_ = lean_unbox_usize(v_i_2785_);
lean_dec(v_i_2785_);
v_stop_boxed_2789_ = lean_unbox_usize(v_stop_2786_);
lean_dec(v_stop_2786_);
v_res_2790_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2783_, v_as_2784_, v_i_boxed_2788_, v_stop_boxed_2789_, v_b_2787_);
lean_dec_ref(v_as_2784_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg___boxed(lean_object* v_val_2791_, lean_object* v_x_2792_, lean_object* v_x_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2791_, v_x_2792_, v_x_2793_);
lean_dec_ref(v_x_2792_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(lean_object* v_val_2795_, lean_object* v_x_2796_, size_t v_x_2797_, size_t v_x_2798_, lean_object* v_x_2799_){
_start:
{
if (lean_ptr_tag(v_x_2796_) == 0)
{
lean_object* v_cs_2800_; lean_object* v___x_2801_; size_t v___x_2802_; lean_object* v_j_2803_; lean_object* v___x_2804_; size_t v___x_2805_; size_t v___x_2806_; size_t v___x_2807_; size_t v___x_2808_; size_t v___x_2809_; size_t v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; uint8_t v___x_2815_; 
v_cs_2800_ = lean_ctor_get(v_x_2796_, 0);
v___x_2801_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2802_ = lean_usize_shift_right(v_x_2797_, v_x_2798_);
v_j_2803_ = lean_usize_to_nat(v___x_2802_);
v___x_2804_ = lean_array_get_borrowed(v___x_2801_, v_cs_2800_, v_j_2803_);
v___x_2805_ = ((size_t)1ULL);
v___x_2806_ = lean_usize_shift_left(v___x_2805_, v_x_2798_);
v___x_2807_ = lean_usize_sub(v___x_2806_, v___x_2805_);
v___x_2808_ = lean_usize_land(v_x_2797_, v___x_2807_);
v___x_2809_ = ((size_t)5ULL);
v___x_2810_ = lean_usize_sub(v_x_2798_, v___x_2809_);
lean_inc_ref(v_val_2795_);
v___x_2811_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2795_, v___x_2804_, v___x_2808_, v___x_2810_, v_x_2799_);
v___x_2812_ = lean_unsigned_to_nat(1u);
v___x_2813_ = lean_nat_add(v_j_2803_, v___x_2812_);
lean_dec(v_j_2803_);
v___x_2814_ = lean_array_get_size(v_cs_2800_);
v___x_2815_ = lean_nat_dec_lt(v___x_2813_, v___x_2814_);
if (v___x_2815_ == 0)
{
lean_dec(v___x_2813_);
lean_dec_ref(v_val_2795_);
return v___x_2811_;
}
else
{
size_t v___x_2816_; size_t v___x_2817_; lean_object* v___x_2818_; 
v___x_2816_ = lean_usize_of_nat(v___x_2813_);
lean_dec(v___x_2813_);
v___x_2817_ = lean_usize_of_nat(v___x_2814_);
v___x_2818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2795_, v_cs_2800_, v___x_2816_, v___x_2817_, v___x_2811_);
return v___x_2818_;
}
}
else
{
lean_object* v_vs_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; uint8_t v___x_2822_; 
v_vs_2819_ = lean_ctor_get(v_x_2796_, 0);
v___x_2820_ = lean_usize_to_nat(v_x_2797_);
v___x_2821_ = lean_array_get_size(v_vs_2819_);
v___x_2822_ = lean_nat_dec_lt(v___x_2820_, v___x_2821_);
if (v___x_2822_ == 0)
{
lean_dec(v___x_2820_);
lean_dec_ref(v_val_2795_);
return v_x_2799_;
}
else
{
size_t v___x_2823_; size_t v___x_2824_; lean_object* v___x_2825_; 
v___x_2823_ = lean_usize_of_nat(v___x_2820_);
lean_dec(v___x_2820_);
v___x_2824_ = lean_usize_of_nat(v___x_2821_);
v___x_2825_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2795_, v_vs_2819_, v___x_2823_, v___x_2824_, v_x_2799_);
return v___x_2825_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg___boxed(lean_object* v_val_2826_, lean_object* v_x_2827_, lean_object* v_x_2828_, lean_object* v_x_2829_, lean_object* v_x_2830_){
_start:
{
size_t v_x_1837__boxed_2831_; size_t v_x_1838__boxed_2832_; lean_object* v_res_2833_; 
v_x_1837__boxed_2831_ = lean_unbox_usize(v_x_2828_);
lean_dec(v_x_2828_);
v_x_1838__boxed_2832_ = lean_unbox_usize(v_x_2829_);
lean_dec(v_x_2829_);
v_res_2833_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2826_, v_x_2827_, v_x_1837__boxed_2831_, v_x_1838__boxed_2832_, v_x_2830_);
lean_dec_ref(v_x_2827_);
return v_res_2833_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(lean_object* v_val_2834_, lean_object* v_t_2835_, lean_object* v_init_2836_, lean_object* v_start_2837_){
_start:
{
lean_object* v___x_2838_; uint8_t v___x_2839_; 
v___x_2838_ = lean_unsigned_to_nat(0u);
v___x_2839_ = lean_nat_dec_eq(v_start_2837_, v___x_2838_);
if (v___x_2839_ == 0)
{
lean_object* v_root_2840_; lean_object* v_tail_2841_; size_t v_shift_2842_; lean_object* v_tailOff_2843_; uint8_t v___x_2844_; 
v_root_2840_ = lean_ctor_get(v_t_2835_, 0);
v_tail_2841_ = lean_ctor_get(v_t_2835_, 1);
v_shift_2842_ = lean_ctor_get_usize(v_t_2835_, 4);
v_tailOff_2843_ = lean_ctor_get(v_t_2835_, 3);
v___x_2844_ = lean_nat_dec_le(v_tailOff_2843_, v_start_2837_);
if (v___x_2844_ == 0)
{
size_t v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; uint8_t v___x_2848_; 
v___x_2845_ = lean_usize_of_nat(v_start_2837_);
lean_inc_ref(v_val_2834_);
v___x_2846_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2834_, v_root_2840_, v___x_2845_, v_shift_2842_, v_init_2836_);
v___x_2847_ = lean_array_get_size(v_tail_2841_);
v___x_2848_ = lean_nat_dec_lt(v___x_2838_, v___x_2847_);
if (v___x_2848_ == 0)
{
lean_dec_ref(v_val_2834_);
return v___x_2846_;
}
else
{
size_t v___x_2849_; size_t v___x_2850_; lean_object* v___x_2851_; 
v___x_2849_ = ((size_t)0ULL);
v___x_2850_ = lean_usize_of_nat(v___x_2847_);
v___x_2851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2834_, v_tail_2841_, v___x_2849_, v___x_2850_, v___x_2846_);
return v___x_2851_;
}
}
else
{
lean_object* v___x_2852_; lean_object* v___x_2853_; uint8_t v___x_2854_; 
v___x_2852_ = lean_nat_sub(v_start_2837_, v_tailOff_2843_);
v___x_2853_ = lean_array_get_size(v_tail_2841_);
v___x_2854_ = lean_nat_dec_lt(v___x_2852_, v___x_2853_);
if (v___x_2854_ == 0)
{
lean_dec(v___x_2852_);
lean_dec_ref(v_val_2834_);
return v_init_2836_;
}
else
{
size_t v___x_2855_; size_t v___x_2856_; lean_object* v___x_2857_; 
v___x_2855_ = lean_usize_of_nat(v___x_2852_);
lean_dec(v___x_2852_);
v___x_2856_ = lean_usize_of_nat(v___x_2853_);
v___x_2857_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2834_, v_tail_2841_, v___x_2855_, v___x_2856_, v_init_2836_);
return v___x_2857_;
}
}
}
else
{
lean_object* v_root_2858_; lean_object* v_tail_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; uint8_t v___x_2862_; 
v_root_2858_ = lean_ctor_get(v_t_2835_, 0);
v_tail_2859_ = lean_ctor_get(v_t_2835_, 1);
lean_inc_ref(v_val_2834_);
v___x_2860_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2834_, v_root_2858_, v_init_2836_);
v___x_2861_ = lean_array_get_size(v_tail_2859_);
v___x_2862_ = lean_nat_dec_lt(v___x_2838_, v___x_2861_);
if (v___x_2862_ == 0)
{
lean_dec_ref(v_val_2834_);
return v___x_2860_;
}
else
{
size_t v___x_2863_; size_t v___x_2864_; lean_object* v___x_2865_; 
v___x_2863_ = ((size_t)0ULL);
v___x_2864_ = lean_usize_of_nat(v___x_2861_);
v___x_2865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2834_, v_tail_2859_, v___x_2863_, v___x_2864_, v___x_2860_);
return v___x_2865_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg___boxed(lean_object* v_val_2866_, lean_object* v_t_2867_, lean_object* v_init_2868_, lean_object* v_start_2869_){
_start:
{
lean_object* v_res_2870_; 
v_res_2870_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2866_, v_t_2867_, v_init_2868_, v_start_2869_);
lean_dec(v_start_2869_);
lean_dec_ref(v_t_2867_);
return v_res_2870_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg(lean_object* v_ext_2871_, lean_object* v_env_2872_, lean_object* v_namespaceName_2873_){
_start:
{
lean_object* v_ext_2874_; lean_object* v_descr_2875_; lean_object* v_toEnvExtension_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v_state_2882_; lean_object* v_stateStack_2883_; 
v_ext_2874_ = lean_ctor_get(v_ext_2871_, 1);
v_descr_2875_ = lean_ctor_get(v_ext_2871_, 0);
v_toEnvExtension_2876_ = lean_ctor_get(v_ext_2874_, 0);
v___x_2877_ = lean_box(1);
v___x_2878_ = lean_box(0);
v___x_2879_ = 0;
v___x_2880_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2881_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2880_, v_toEnvExtension_2876_, v_env_2872_, v___x_2877_, v___x_2878_, v___x_2879_);
v_state_2882_ = lean_ctor_get(v___x_2881_, 1);
lean_inc(v_state_2882_);
lean_dec(v___x_2881_);
v_stateStack_2883_ = lean_ctor_get(v_state_2882_, 0);
lean_inc(v_stateStack_2883_);
if (lean_obj_tag(v_stateStack_2883_) == 1)
{
lean_object* v_head_2884_; lean_object* v_scopedEntries_2885_; lean_object* v_tail_2886_; lean_object* v_state_2887_; lean_object* v_activeScopes_2888_; uint8_t v_delimitsLocal_2889_; uint8_t v_scopeChanged_2890_; lean_object* v_scopeChangedDecls_2891_; lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_2926_; 
v_head_2884_ = lean_ctor_get(v_stateStack_2883_, 0);
lean_inc(v_head_2884_);
v_scopedEntries_2885_ = lean_ctor_get(v_state_2882_, 1);
lean_inc_ref(v_scopedEntries_2885_);
lean_dec(v_state_2882_);
v_tail_2886_ = lean_ctor_get(v_stateStack_2883_, 1);
lean_inc(v_tail_2886_);
lean_dec_ref_known(v_stateStack_2883_, 2);
v_state_2887_ = lean_ctor_get(v_head_2884_, 0);
v_activeScopes_2888_ = lean_ctor_get(v_head_2884_, 1);
v_delimitsLocal_2889_ = lean_ctor_get_uint8(v_head_2884_, sizeof(void*)*3);
v_scopeChanged_2890_ = lean_ctor_get_uint8(v_head_2884_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2891_ = lean_ctor_get(v_head_2884_, 2);
v_isSharedCheck_2926_ = !lean_is_exclusive(v_head_2884_);
if (v_isSharedCheck_2926_ == 0)
{
v___x_2893_ = v_head_2884_;
v_isShared_2894_ = v_isSharedCheck_2926_;
goto v_resetjp_2892_;
}
else
{
lean_inc(v_scopeChangedDecls_2891_);
lean_inc(v_activeScopes_2888_);
lean_inc(v_state_2887_);
lean_dec(v_head_2884_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_2926_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
uint8_t v___x_2895_; 
v___x_2895_ = l_Lean_NameSet_contains(v_activeScopes_2888_, v_namespaceName_2873_);
if (v___x_2895_ == 0)
{
lean_object* v_activeScopes_2896_; lean_object* v_bs_x3f_2897_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2905_; lean_object* v___y_2908_; 
lean_inc(v_namespaceName_2873_);
v_activeScopes_2896_ = l_Lean_NameSet_insert(v_activeScopes_2888_, v_namespaceName_2873_);
v_bs_x3f_2897_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_2885_, v_namespaceName_2873_);
lean_dec(v_namespaceName_2873_);
lean_dec_ref(v_scopedEntries_2885_);
if (lean_obj_tag(v_bs_x3f_2897_) == 1)
{
lean_object* v_val_2916_; uint8_t v___x_2917_; lean_object* v___x_2919_; 
v_val_2916_ = lean_ctor_get(v_bs_x3f_2897_, 0);
v___x_2917_ = 1;
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 1, v_activeScopes_2896_);
v___x_2919_ = v___x_2893_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_state_2887_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v_activeScopes_2896_);
lean_ctor_set(v_reuseFailAlloc_2922_, 2, v_scopeChangedDecls_2891_);
lean_ctor_set_uint8(v_reuseFailAlloc_2922_, sizeof(void*)*3 + 1, v_scopeChanged_2890_);
v___x_2919_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
lean_ctor_set_uint8(v___x_2919_, sizeof(void*)*3, v___x_2917_);
v___x_2920_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_ext_2871_);
v___x_2921_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2871_, v_val_2916_, v___x_2919_, v___x_2920_);
v___y_2908_ = v___x_2921_;
goto v___jp_2907_;
}
}
else
{
lean_object* v___x_2924_; 
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 1, v_activeScopes_2896_);
v___x_2924_ = v___x_2893_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2925_; 
v_reuseFailAlloc_2925_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2925_, 0, v_state_2887_);
lean_ctor_set(v_reuseFailAlloc_2925_, 1, v_activeScopes_2896_);
lean_ctor_set(v_reuseFailAlloc_2925_, 2, v_scopeChangedDecls_2891_);
lean_ctor_set_uint8(v_reuseFailAlloc_2925_, sizeof(void*)*3, v_delimitsLocal_2889_);
lean_ctor_set_uint8(v_reuseFailAlloc_2925_, sizeof(void*)*3 + 1, v_scopeChanged_2890_);
v___x_2924_ = v_reuseFailAlloc_2925_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
v___y_2908_ = v___x_2924_;
goto v___jp_2907_;
}
}
v___jp_2898_:
{
if (!lean_is_scalar(v_bs_x3f_2897_))
{
uint8_t v___x_2902_; lean_object* v___x_2903_; 
lean_dec_ref_known(v_bs_x3f_2897_, 1);
v___x_2902_ = 1;
v___x_2903_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2871_, v_env_2872_, v___x_2902_, v___y_2899_, v___y_2900_);
lean_dec_ref(v___y_2900_);
return v___x_2903_;
}
else
{
lean_object* v___x_2901_; 
v___x_2901_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2871_, v_env_2872_, v___x_2895_, v___y_2899_, v___y_2900_);
lean_dec_ref(v___y_2900_);
return v___x_2901_;
}
}
v___jp_2904_:
{
lean_object* v___x_2906_; 
v___x_2906_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___y_2899_ = v___y_2905_;
v___y_2900_ = v___x_2906_;
goto v___jp_2898_;
}
v___jp_2907_:
{
lean_object* v___f_2909_; 
v___f_2909_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2909_, 0, v___y_2908_);
lean_closure_set(v___f_2909_, 1, v_tail_2886_);
if (lean_obj_tag(v_bs_x3f_2897_) == 1)
{
lean_object* v_entryDecl_x3f_2910_; 
v_entryDecl_x3f_2910_ = lean_ctor_get(v_descr_2875_, 8);
if (lean_obj_tag(v_entryDecl_x3f_2910_) == 1)
{
lean_object* v_val_2911_; lean_object* v_val_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
v_val_2911_ = lean_ctor_get(v_bs_x3f_2897_, 0);
v_val_2912_ = lean_ctor_get(v_entryDecl_x3f_2910_, 0);
v___x_2913_ = lean_unsigned_to_nat(0u);
v___x_2914_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
lean_inc(v_val_2912_);
v___x_2915_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2912_, v_val_2911_, v___x_2914_, v___x_2913_);
v___y_2899_ = v___f_2909_;
v___y_2900_ = v___x_2915_;
goto v___jp_2898_;
}
else
{
v___y_2905_ = v___f_2909_;
goto v___jp_2904_;
}
}
else
{
v___y_2905_ = v___f_2909_;
goto v___jp_2904_;
}
}
}
else
{
lean_del_object(v___x_2893_);
lean_dec_ref(v_scopeChangedDecls_2891_);
lean_dec(v_activeScopes_2888_);
lean_dec_ref(v_state_2887_);
lean_dec(v_tail_2886_);
lean_dec_ref(v_scopedEntries_2885_);
lean_dec(v_namespaceName_2873_);
lean_dec_ref(v_ext_2871_);
return v_env_2872_;
}
}
}
else
{
lean_dec(v_stateStack_2883_);
lean_dec(v_state_2882_);
lean_dec(v_namespaceName_2873_);
lean_dec_ref(v_ext_2871_);
return v_env_2872_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped(lean_object* v_00_u03b1_2927_, lean_object* v_00_u03b2_2928_, lean_object* v_00_u03c3_2929_, lean_object* v_ext_2930_, lean_object* v_env_2931_, lean_object* v_namespaceName_2932_){
_start:
{
lean_object* v___x_2933_; 
v___x_2933_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_ext_2930_, v_env_2931_, v_namespaceName_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(lean_object* v_00_u03b2_2934_, lean_object* v_val_2935_, lean_object* v_t_2936_, lean_object* v_init_2937_, lean_object* v_start_2938_){
_start:
{
lean_object* v___x_2939_; 
v___x_2939_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2935_, v_t_2936_, v_init_2937_, v_start_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___boxed(lean_object* v_00_u03b2_2940_, lean_object* v_val_2941_, lean_object* v_t_2942_, lean_object* v_init_2943_, lean_object* v_start_2944_){
_start:
{
lean_object* v_res_2945_; 
v_res_2945_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(v_00_u03b2_2940_, v_val_2941_, v_t_2942_, v_init_2943_, v_start_2944_);
lean_dec(v_start_2944_);
lean_dec_ref(v_t_2942_);
return v_res_2945_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(lean_object* v_00_u03b2_2946_, lean_object* v_00_u03c3_2947_, lean_object* v_00_u03b1_2948_, lean_object* v_ext_2949_, lean_object* v_t_2950_, lean_object* v_init_2951_, lean_object* v_start_2952_){
_start:
{
lean_object* v___x_2953_; 
v___x_2953_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2949_, v_t_2950_, v_init_2951_, v_start_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___boxed(lean_object* v_00_u03b2_2954_, lean_object* v_00_u03c3_2955_, lean_object* v_00_u03b1_2956_, lean_object* v_ext_2957_, lean_object* v_t_2958_, lean_object* v_init_2959_, lean_object* v_start_2960_){
_start:
{
lean_object* v_res_2961_; 
v_res_2961_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(v_00_u03b2_2954_, v_00_u03c3_2955_, v_00_u03b1_2956_, v_ext_2957_, v_t_2958_, v_init_2959_, v_start_2960_);
lean_dec(v_start_2960_);
lean_dec_ref(v_t_2958_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(lean_object* v_00_u03b2_2962_, lean_object* v_val_2963_, lean_object* v_x_2964_, size_t v_x_2965_, size_t v_x_2966_, lean_object* v_x_2967_){
_start:
{
lean_object* v___x_2968_; 
v___x_2968_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2963_, v_x_2964_, v_x_2965_, v_x_2966_, v_x_2967_);
return v___x_2968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2969_, lean_object* v_val_2970_, lean_object* v_x_2971_, lean_object* v_x_2972_, lean_object* v_x_2973_, lean_object* v_x_2974_){
_start:
{
size_t v_x_2046__boxed_2975_; size_t v_x_2047__boxed_2976_; lean_object* v_res_2977_; 
v_x_2046__boxed_2975_ = lean_unbox_usize(v_x_2972_);
lean_dec(v_x_2972_);
v_x_2047__boxed_2976_ = lean_unbox_usize(v_x_2973_);
lean_dec(v_x_2973_);
v_res_2977_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(v_00_u03b2_2969_, v_val_2970_, v_x_2971_, v_x_2046__boxed_2975_, v_x_2047__boxed_2976_, v_x_2974_);
lean_dec_ref(v_x_2971_);
return v_res_2977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(lean_object* v_00_u03b2_2978_, lean_object* v_val_2979_, lean_object* v_as_2980_, size_t v_i_2981_, size_t v_stop_2982_, lean_object* v_b_2983_){
_start:
{
lean_object* v___x_2984_; 
v___x_2984_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2979_, v_as_2980_, v_i_2981_, v_stop_2982_, v_b_2983_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2985_, lean_object* v_val_2986_, lean_object* v_as_2987_, lean_object* v_i_2988_, lean_object* v_stop_2989_, lean_object* v_b_2990_){
_start:
{
size_t v_i_boxed_2991_; size_t v_stop_boxed_2992_; lean_object* v_res_2993_; 
v_i_boxed_2991_ = lean_unbox_usize(v_i_2988_);
lean_dec(v_i_2988_);
v_stop_boxed_2992_ = lean_unbox_usize(v_stop_2989_);
lean_dec(v_stop_2989_);
v_res_2993_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(v_00_u03b2_2985_, v_val_2986_, v_as_2987_, v_i_boxed_2991_, v_stop_boxed_2992_, v_b_2990_);
lean_dec_ref(v_as_2987_);
return v_res_2993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(lean_object* v_00_u03b2_2994_, lean_object* v_val_2995_, lean_object* v_x_2996_, lean_object* v_x_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2995_, v_x_2996_, v_x_2997_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2999_, lean_object* v_val_3000_, lean_object* v_x_3001_, lean_object* v_x_3002_){
_start:
{
lean_object* v_res_3003_; 
v_res_3003_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(v_00_u03b2_2999_, v_val_3000_, v_x_3001_, v_x_3002_);
lean_dec_ref(v_x_3001_);
return v_res_3003_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(lean_object* v_00_u03b2_3004_, lean_object* v_00_u03c3_3005_, lean_object* v_00_u03b1_3006_, lean_object* v_ext_3007_, lean_object* v_x_3008_, size_t v_x_3009_, size_t v_x_3010_, lean_object* v_x_3011_){
_start:
{
lean_object* v___x_3012_; 
v___x_3012_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_3007_, v_x_3008_, v_x_3009_, v_x_3010_, v_x_3011_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___boxed(lean_object* v_00_u03b2_3013_, lean_object* v_00_u03c3_3014_, lean_object* v_00_u03b1_3015_, lean_object* v_ext_3016_, lean_object* v_x_3017_, lean_object* v_x_3018_, lean_object* v_x_3019_, lean_object* v_x_3020_){
_start:
{
size_t v_x_2078__boxed_3021_; size_t v_x_2079__boxed_3022_; lean_object* v_res_3023_; 
v_x_2078__boxed_3021_ = lean_unbox_usize(v_x_3018_);
lean_dec(v_x_3018_);
v_x_2079__boxed_3022_ = lean_unbox_usize(v_x_3019_);
lean_dec(v_x_3019_);
v_res_3023_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(v_00_u03b2_3013_, v_00_u03c3_3014_, v_00_u03b1_3015_, v_ext_3016_, v_x_3017_, v_x_2078__boxed_3021_, v_x_2079__boxed_3022_, v_x_3020_);
lean_dec_ref(v_x_3017_);
return v_res_3023_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(lean_object* v_00_u03b2_3024_, lean_object* v_00_u03c3_3025_, lean_object* v_00_u03b1_3026_, lean_object* v_ext_3027_, lean_object* v_as_3028_, size_t v_i_3029_, size_t v_stop_3030_, lean_object* v_b_3031_){
_start:
{
lean_object* v___x_3032_; 
v___x_3032_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_3027_, v_as_3028_, v_i_3029_, v_stop_3030_, v_b_3031_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___boxed(lean_object* v_00_u03b2_3033_, lean_object* v_00_u03c3_3034_, lean_object* v_00_u03b1_3035_, lean_object* v_ext_3036_, lean_object* v_as_3037_, lean_object* v_i_3038_, lean_object* v_stop_3039_, lean_object* v_b_3040_){
_start:
{
size_t v_i_boxed_3041_; size_t v_stop_boxed_3042_; lean_object* v_res_3043_; 
v_i_boxed_3041_ = lean_unbox_usize(v_i_3038_);
lean_dec(v_i_3038_);
v_stop_boxed_3042_ = lean_unbox_usize(v_stop_3039_);
lean_dec(v_stop_3039_);
v_res_3043_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(v_00_u03b2_3033_, v_00_u03c3_3034_, v_00_u03b1_3035_, v_ext_3036_, v_as_3037_, v_i_boxed_3041_, v_stop_boxed_3042_, v_b_3040_);
lean_dec_ref(v_as_3037_);
return v_res_3043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(lean_object* v_00_u03b2_3044_, lean_object* v_00_u03c3_3045_, lean_object* v_00_u03b1_3046_, lean_object* v_ext_3047_, lean_object* v_x_3048_, lean_object* v_x_3049_){
_start:
{
lean_object* v___x_3050_; 
v___x_3050_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_3047_, v_x_3048_, v_x_3049_);
return v___x_3050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___boxed(lean_object* v_00_u03b2_3051_, lean_object* v_00_u03c3_3052_, lean_object* v_00_u03b1_3053_, lean_object* v_ext_3054_, lean_object* v_x_3055_, lean_object* v_x_3056_){
_start:
{
lean_object* v_res_3057_; 
v_res_3057_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(v_00_u03b2_3051_, v_00_u03c3_3052_, v_00_u03b1_3053_, v_ext_3054_, v_x_3055_, v_x_3056_);
lean_dec_ref(v_x_3055_);
return v_res_3057_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3058_, lean_object* v_val_3059_, lean_object* v_as_3060_, size_t v_i_3061_, size_t v_stop_3062_, lean_object* v_b_3063_){
_start:
{
lean_object* v___x_3064_; 
v___x_3064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_3059_, v_as_3060_, v_i_3061_, v_stop_3062_, v_b_3063_);
return v___x_3064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3065_, lean_object* v_val_3066_, lean_object* v_as_3067_, lean_object* v_i_3068_, lean_object* v_stop_3069_, lean_object* v_b_3070_){
_start:
{
size_t v_i_boxed_3071_; size_t v_stop_boxed_3072_; lean_object* v_res_3073_; 
v_i_boxed_3071_ = lean_unbox_usize(v_i_3068_);
lean_dec(v_i_3068_);
v_stop_boxed_3072_ = lean_unbox_usize(v_stop_3069_);
lean_dec(v_stop_3069_);
v_res_3073_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(v_00_u03b2_3065_, v_val_3066_, v_as_3067_, v_i_boxed_3071_, v_stop_boxed_3072_, v_b_3070_);
lean_dec_ref(v_as_3067_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_3074_, lean_object* v_00_u03c3_3075_, lean_object* v_00_u03b1_3076_, lean_object* v_ext_3077_, lean_object* v_as_3078_, size_t v_i_3079_, size_t v_stop_3080_, lean_object* v_b_3081_){
_start:
{
lean_object* v___x_3082_; 
v___x_3082_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_3077_, v_as_3078_, v_i_3079_, v_stop_3080_, v_b_3081_);
return v___x_3082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3083_, lean_object* v_00_u03c3_3084_, lean_object* v_00_u03b1_3085_, lean_object* v_ext_3086_, lean_object* v_as_3087_, lean_object* v_i_3088_, lean_object* v_stop_3089_, lean_object* v_b_3090_){
_start:
{
size_t v_i_boxed_3091_; size_t v_stop_boxed_3092_; lean_object* v_res_3093_; 
v_i_boxed_3091_ = lean_unbox_usize(v_i_3088_);
lean_dec(v_i_3088_);
v_stop_boxed_3092_ = lean_unbox_usize(v_stop_3089_);
lean_dec(v_stop_3089_);
v_res_3093_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(v_00_u03b2_3083_, v_00_u03c3_3084_, v_00_u03b1_3085_, v_ext_3086_, v_as_3087_, v_i_boxed_3091_, v_stop_boxed_3092_, v_b_3090_);
lean_dec_ref(v_as_3087_);
return v_res_3093_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_3094_, lean_object* v_descr_3095_, lean_object* v_ps_3096_){
_start:
{
lean_object* v_state_3097_; lean_object* v_stateStack_3098_; 
v_state_3097_ = lean_ctor_get(v_ps_3096_, 1);
lean_inc(v_state_3097_);
v_stateStack_3098_ = lean_ctor_get(v_state_3097_, 0);
lean_inc(v_stateStack_3098_);
if (lean_obj_tag(v_stateStack_3098_) == 1)
{
lean_object* v_importedEntries_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3141_; 
v_importedEntries_3099_ = lean_ctor_get(v_ps_3096_, 0);
v_isSharedCheck_3141_ = !lean_is_exclusive(v_ps_3096_);
if (v_isSharedCheck_3141_ == 0)
{
lean_object* v_unused_3142_; 
v_unused_3142_ = lean_ctor_get(v_ps_3096_, 1);
lean_dec(v_unused_3142_);
v___x_3101_ = v_ps_3096_;
v_isShared_3102_ = v_isSharedCheck_3141_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_importedEntries_3099_);
lean_dec(v_ps_3096_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3141_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v_scopedEntries_3103_; lean_object* v_newEntries_3104_; lean_object* v___x_3106_; uint8_t v_isShared_3107_; uint8_t v_isSharedCheck_3139_; 
v_scopedEntries_3103_ = lean_ctor_get(v_state_3097_, 1);
v_newEntries_3104_ = lean_ctor_get(v_state_3097_, 2);
v_isSharedCheck_3139_ = !lean_is_exclusive(v_state_3097_);
if (v_isSharedCheck_3139_ == 0)
{
lean_object* v_unused_3140_; 
v_unused_3140_ = lean_ctor_get(v_state_3097_, 0);
lean_dec(v_unused_3140_);
v___x_3106_ = v_state_3097_;
v_isShared_3107_ = v_isSharedCheck_3139_;
goto v_resetjp_3105_;
}
else
{
lean_inc(v_newEntries_3104_);
lean_inc(v_scopedEntries_3103_);
lean_dec(v_state_3097_);
v___x_3106_ = lean_box(0);
v_isShared_3107_ = v_isSharedCheck_3139_;
goto v_resetjp_3105_;
}
v_resetjp_3105_:
{
lean_object* v_head_3108_; lean_object* v_tail_3109_; lean_object* v___x_3111_; uint8_t v_isShared_3112_; uint8_t v_isSharedCheck_3138_; 
v_head_3108_ = lean_ctor_get(v_stateStack_3098_, 0);
v_tail_3109_ = lean_ctor_get(v_stateStack_3098_, 1);
v_isSharedCheck_3138_ = !lean_is_exclusive(v_stateStack_3098_);
if (v_isSharedCheck_3138_ == 0)
{
v___x_3111_ = v_stateStack_3098_;
v_isShared_3112_ = v_isSharedCheck_3138_;
goto v_resetjp_3110_;
}
else
{
lean_inc(v_tail_3109_);
lean_inc(v_head_3108_);
lean_dec(v_stateStack_3098_);
v___x_3111_ = lean_box(0);
v_isShared_3112_ = v_isSharedCheck_3138_;
goto v_resetjp_3110_;
}
v_resetjp_3110_:
{
uint8_t v___y_3114_; uint8_t v_scopeChanged_3136_; 
v_scopeChanged_3136_ = lean_ctor_get_uint8(v_head_3108_, sizeof(void*)*3 + 1);
if (v_scopeChanged_3136_ == 0)
{
uint8_t v___x_3137_; 
v___x_3137_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_3095_);
v___y_3114_ = v___x_3137_;
goto v___jp_3113_;
}
else
{
v___y_3114_ = v_scopeChanged_3136_;
goto v___jp_3113_;
}
v___jp_3113_:
{
lean_object* v___x_3115_; lean_object* v_state_3116_; lean_object* v_activeScopes_3117_; uint8_t v_delimitsLocal_3118_; lean_object* v_scopeChangedDecls_3119_; lean_object* v___x_3121_; uint8_t v_isShared_3122_; uint8_t v_isSharedCheck_3135_; 
v___x_3115_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_3108_, v_f_3094_);
v_state_3116_ = lean_ctor_get(v___x_3115_, 0);
v_activeScopes_3117_ = lean_ctor_get(v___x_3115_, 1);
v_delimitsLocal_3118_ = lean_ctor_get_uint8(v___x_3115_, sizeof(void*)*3);
v_scopeChangedDecls_3119_ = lean_ctor_get(v___x_3115_, 2);
v_isSharedCheck_3135_ = !lean_is_exclusive(v___x_3115_);
if (v_isSharedCheck_3135_ == 0)
{
v___x_3121_ = v___x_3115_;
v_isShared_3122_ = v_isSharedCheck_3135_;
goto v_resetjp_3120_;
}
else
{
lean_inc(v_scopeChangedDecls_3119_);
lean_inc(v_activeScopes_3117_);
lean_inc(v_state_3116_);
lean_dec(v___x_3115_);
v___x_3121_ = lean_box(0);
v_isShared_3122_ = v_isSharedCheck_3135_;
goto v_resetjp_3120_;
}
v_resetjp_3120_:
{
lean_object* v___x_3124_; 
if (v_isShared_3122_ == 0)
{
v___x_3124_ = v___x_3121_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3134_; 
v_reuseFailAlloc_3134_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3134_, 0, v_state_3116_);
lean_ctor_set(v_reuseFailAlloc_3134_, 1, v_activeScopes_3117_);
lean_ctor_set(v_reuseFailAlloc_3134_, 2, v_scopeChangedDecls_3119_);
lean_ctor_set_uint8(v_reuseFailAlloc_3134_, sizeof(void*)*3, v_delimitsLocal_3118_);
v___x_3124_ = v_reuseFailAlloc_3134_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___x_3126_; 
lean_ctor_set_uint8(v___x_3124_, sizeof(void*)*3 + 1, v___y_3114_);
if (v_isShared_3112_ == 0)
{
lean_ctor_set(v___x_3111_, 0, v___x_3124_);
v___x_3126_ = v___x_3111_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v___x_3124_);
lean_ctor_set(v_reuseFailAlloc_3133_, 1, v_tail_3109_);
v___x_3126_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
lean_object* v___x_3128_; 
if (v_isShared_3107_ == 0)
{
lean_ctor_set(v___x_3106_, 0, v___x_3126_);
v___x_3128_ = v___x_3106_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v___x_3126_);
lean_ctor_set(v_reuseFailAlloc_3132_, 1, v_scopedEntries_3103_);
lean_ctor_set(v_reuseFailAlloc_3132_, 2, v_newEntries_3104_);
v___x_3128_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
lean_object* v___x_3130_; 
if (v_isShared_3102_ == 0)
{
lean_ctor_set(v___x_3101_, 1, v___x_3128_);
v___x_3130_ = v___x_3101_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3131_; 
v_reuseFailAlloc_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3131_, 0, v_importedEntries_3099_);
lean_ctor_set(v_reuseFailAlloc_3131_, 1, v___x_3128_);
v___x_3130_ = v_reuseFailAlloc_3131_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
return v___x_3130_;
}
}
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
lean_object* v_importedEntries_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3150_; 
lean_dec(v_stateStack_3098_);
lean_dec(v_f_3094_);
v_importedEntries_3143_ = lean_ctor_get(v_ps_3096_, 0);
v_isSharedCheck_3150_ = !lean_is_exclusive(v_ps_3096_);
if (v_isSharedCheck_3150_ == 0)
{
lean_object* v_unused_3151_; 
v_unused_3151_ = lean_ctor_get(v_ps_3096_, 1);
lean_dec(v_unused_3151_);
v___x_3145_ = v_ps_3096_;
v_isShared_3146_ = v_isSharedCheck_3150_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_importedEntries_3143_);
lean_dec(v_ps_3096_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3150_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3148_; 
if (v_isShared_3146_ == 0)
{
v___x_3148_ = v___x_3145_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v_importedEntries_3143_);
lean_ctor_set(v_reuseFailAlloc_3149_, 1, v_state_3097_);
v___x_3148_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
return v___x_3148_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed(lean_object* v_f_3152_, lean_object* v_descr_3153_, lean_object* v_ps_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(v_f_3152_, v_descr_3153_, v_ps_3154_);
lean_dec_ref(v_descr_3153_);
return v_res_3155_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object* v_ext_3156_, lean_object* v_env_3157_, lean_object* v_f_3158_){
_start:
{
lean_object* v_ext_3159_; lean_object* v_toEnvExtension_3160_; lean_object* v_descr_3161_; lean_object* v_asyncMode_3162_; uint8_t v_logWrites_3163_; lean_object* v___f_3164_; lean_object* v___x_3165_; uint8_t v___x_3166_; 
v_ext_3159_ = lean_ctor_get(v_ext_3156_, 1);
v_toEnvExtension_3160_ = lean_ctor_get(v_ext_3159_, 0);
lean_inc_ref(v_toEnvExtension_3160_);
v_descr_3161_ = lean_ctor_get(v_ext_3156_, 0);
lean_inc_ref(v_descr_3161_);
lean_dec_ref(v_ext_3156_);
v_asyncMode_3162_ = lean_ctor_get(v_toEnvExtension_3160_, 2);
lean_inc(v_asyncMode_3162_);
v_logWrites_3163_ = lean_ctor_get_uint8(v_toEnvExtension_3160_, sizeof(void*)*6);
v___f_3164_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3164_, 0, v_f_3158_);
lean_closure_set(v___f_3164_, 1, v_descr_3161_);
v___x_3165_ = lean_box(0);
v___x_3166_ = 1;
if (v_logWrites_3163_ == 0)
{
lean_object* v___x_3167_; 
v___x_3167_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3160_, v_env_3157_, v___f_3164_, v_asyncMode_3162_, v___x_3165_, v___x_3166_);
lean_dec(v_asyncMode_3162_);
return v___x_3167_;
}
else
{
lean_object* v___x_3168_; lean_object* v___x_3169_; 
lean_inc_ref(v_toEnvExtension_3160_);
v___x_3168_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3160_, v_env_3157_);
lean_dec_ref(v_env_3157_);
v___x_3169_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3160_, v___x_3168_, v___f_3164_, v_asyncMode_3162_, v___x_3165_, v___x_3166_);
lean_dec(v_asyncMode_3162_);
return v___x_3169_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState(lean_object* v_00_u03b1_3170_, lean_object* v_00_u03b2_3171_, lean_object* v_00_u03c3_3172_, lean_object* v_ext_3173_, lean_object* v_env_3174_, lean_object* v_f_3175_){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_3173_, v_env_3174_, v_f_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__0(lean_object* v_toPure_3177_, lean_object* v_____s_3178_){
_start:
{
lean_object* v___x_3179_; lean_object* v___x_3180_; 
v___x_3179_ = lean_box(0);
v___x_3180_ = lean_apply_2(v_toPure_3177_, lean_box(0), v___x_3179_);
return v___x_3180_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__1(lean_object* v___x_3181_, lean_object* v_toPure_3182_, lean_object* v_r_3183_){
_start:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3181_);
v___x_3185_ = lean_apply_2(v_toPure_3182_, lean_box(0), v___x_3184_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__2(lean_object* v_inst_3186_, lean_object* v_toBind_3187_, lean_object* v___f_3188_, lean_object* v_a_3189_, lean_object* v_x_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v_modifyEnv_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; 
v_modifyEnv_3192_ = lean_ctor_get(v_inst_3186_, 1);
lean_inc(v_modifyEnv_3192_);
lean_dec_ref(v_inst_3186_);
v___x_3193_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_pushScope), 5, 4);
lean_closure_set(v___x_3193_, 0, lean_box(0));
lean_closure_set(v___x_3193_, 1, lean_box(0));
lean_closure_set(v___x_3193_, 2, lean_box(0));
lean_closure_set(v___x_3193_, 3, v_a_3189_);
v___x_3194_ = lean_apply_1(v_modifyEnv_3192_, v___x_3193_);
v___x_3195_ = lean_apply_4(v_toBind_3187_, lean_box(0), lean_box(0), v___x_3194_, v___f_3188_);
return v___x_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__3(lean_object* v_toPure_3196_, lean_object* v_inst_3197_, lean_object* v_toBind_3198_, lean_object* v_inst_3199_, lean_object* v___f_3200_, lean_object* v_____do__lift_3201_){
_start:
{
lean_object* v___x_3202_; lean_object* v___f_3203_; lean_object* v___f_3204_; size_t v_sz_3205_; size_t v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3202_ = lean_box(0);
v___f_3203_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3203_, 0, v___x_3202_);
lean_closure_set(v___f_3203_, 1, v_toPure_3196_);
lean_inc(v_toBind_3198_);
v___f_3204_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3204_, 0, v_inst_3197_);
lean_closure_set(v___f_3204_, 1, v_toBind_3198_);
lean_closure_set(v___f_3204_, 2, v___f_3203_);
v_sz_3205_ = lean_array_size(v_____do__lift_3201_);
v___x_3206_ = ((size_t)0ULL);
v___x_3207_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3199_, v_____do__lift_3201_, v___f_3204_, v_sz_3205_, v___x_3206_, v___x_3202_);
v___x_3208_ = lean_apply_4(v_toBind_3198_, lean_box(0), lean_box(0), v___x_3207_, v___f_3200_);
return v___x_3208_;
}
}
static lean_object* _init_l_Lean_pushScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_3209_; lean_object* v___x_3210_; 
v___x_3209_ = l_Lean_scopedEnvExtensionsRef;
v___x_3210_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3210_, 0, lean_box(0));
lean_closure_set(v___x_3210_, 1, lean_box(0));
lean_closure_set(v___x_3210_, 2, v___x_3209_);
return v___x_3210_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg(lean_object* v_inst_3211_, lean_object* v_inst_3212_, lean_object* v_inst_3213_){
_start:
{
lean_object* v_toApplicative_3214_; lean_object* v_toBind_3215_; lean_object* v_toPure_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___f_3219_; lean_object* v___f_3220_; lean_object* v___x_3221_; 
v_toApplicative_3214_ = lean_ctor_get(v_inst_3211_, 0);
v_toBind_3215_ = lean_ctor_get(v_inst_3211_, 1);
lean_inc_n(v_toBind_3215_, 2);
v_toPure_3216_ = lean_ctor_get(v_toApplicative_3214_, 1);
lean_inc_n(v_toPure_3216_, 2);
v___x_3217_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3218_ = lean_apply_2(v_inst_3213_, lean_box(0), v___x_3217_);
v___f_3219_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3219_, 0, v_toPure_3216_);
v___f_3220_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__3), 6, 5);
lean_closure_set(v___f_3220_, 0, v_toPure_3216_);
lean_closure_set(v___f_3220_, 1, v_inst_3212_);
lean_closure_set(v___f_3220_, 2, v_toBind_3215_);
lean_closure_set(v___f_3220_, 3, v_inst_3211_);
lean_closure_set(v___f_3220_, 4, v___f_3219_);
v___x_3221_ = lean_apply_4(v_toBind_3215_, lean_box(0), lean_box(0), v___x_3218_, v___f_3220_);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope(lean_object* v_m_3222_, lean_object* v_inst_3223_, lean_object* v_inst_3224_, lean_object* v_inst_3225_){
_start:
{
lean_object* v___x_3226_; 
v___x_3226_ = l_Lean_pushScope___redArg(v_inst_3223_, v_inst_3224_, v_inst_3225_);
return v___x_3226_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__2(lean_object* v_inst_3227_, lean_object* v_toBind_3228_, lean_object* v___f_3229_, lean_object* v_a_3230_, lean_object* v_x_3231_, lean_object* v___y_3232_){
_start:
{
lean_object* v_modifyEnv_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v_modifyEnv_3233_ = lean_ctor_get(v_inst_3227_, 1);
lean_inc(v_modifyEnv_3233_);
lean_dec_ref(v_inst_3227_);
v___x_3234_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope), 5, 4);
lean_closure_set(v___x_3234_, 0, lean_box(0));
lean_closure_set(v___x_3234_, 1, lean_box(0));
lean_closure_set(v___x_3234_, 2, lean_box(0));
lean_closure_set(v___x_3234_, 3, v_a_3230_);
v___x_3235_ = lean_apply_1(v_modifyEnv_3233_, v___x_3234_);
v___x_3236_ = lean_apply_4(v_toBind_3228_, lean_box(0), lean_box(0), v___x_3235_, v___f_3229_);
return v___x_3236_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__0(lean_object* v_toPure_3237_, lean_object* v_inst_3238_, lean_object* v_toBind_3239_, lean_object* v_inst_3240_, lean_object* v___f_3241_, lean_object* v_____do__lift_3242_){
_start:
{
lean_object* v___x_3243_; lean_object* v___f_3244_; lean_object* v___f_3245_; size_t v_sz_3246_; size_t v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; 
v___x_3243_ = lean_box(0);
v___f_3244_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3244_, 0, v___x_3243_);
lean_closure_set(v___f_3244_, 1, v_toPure_3237_);
lean_inc(v_toBind_3239_);
v___f_3245_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3245_, 0, v_inst_3238_);
lean_closure_set(v___f_3245_, 1, v_toBind_3239_);
lean_closure_set(v___f_3245_, 2, v___f_3244_);
v_sz_3246_ = lean_array_size(v_____do__lift_3242_);
v___x_3247_ = ((size_t)0ULL);
v___x_3248_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3240_, v_____do__lift_3242_, v___f_3245_, v_sz_3246_, v___x_3247_, v___x_3243_);
v___x_3249_ = lean_apply_4(v_toBind_3239_, lean_box(0), lean_box(0), v___x_3248_, v___f_3241_);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg(lean_object* v_inst_3250_, lean_object* v_inst_3251_, lean_object* v_inst_3252_){
_start:
{
lean_object* v_toApplicative_3253_; lean_object* v_toBind_3254_; lean_object* v_toPure_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___f_3258_; lean_object* v___f_3259_; lean_object* v___x_3260_; 
v_toApplicative_3253_ = lean_ctor_get(v_inst_3250_, 0);
v_toBind_3254_ = lean_ctor_get(v_inst_3250_, 1);
lean_inc_n(v_toBind_3254_, 2);
v_toPure_3255_ = lean_ctor_get(v_toApplicative_3253_, 1);
lean_inc_n(v_toPure_3255_, 2);
v___x_3256_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3257_ = lean_apply_2(v_inst_3252_, lean_box(0), v___x_3256_);
v___f_3258_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3258_, 0, v_toPure_3255_);
v___f_3259_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3259_, 0, v_toPure_3255_);
lean_closure_set(v___f_3259_, 1, v_inst_3251_);
lean_closure_set(v___f_3259_, 2, v_toBind_3254_);
lean_closure_set(v___f_3259_, 3, v_inst_3250_);
lean_closure_set(v___f_3259_, 4, v___f_3258_);
v___x_3260_ = lean_apply_4(v_toBind_3254_, lean_box(0), lean_box(0), v___x_3257_, v___f_3259_);
return v___x_3260_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope(lean_object* v_m_3261_, lean_object* v_inst_3262_, lean_object* v_inst_3263_, lean_object* v_inst_3264_){
_start:
{
lean_object* v___x_3265_; 
v___x_3265_ = l_Lean_popScope___redArg(v_inst_3262_, v_inst_3263_, v_inst_3264_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__2(lean_object* v_a_3266_, lean_object* v_depth_3267_, lean_object* v_x_3268_){
_start:
{
lean_object* v___x_3269_; 
v___x_3269_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_a_3266_, v_x_3268_, v_depth_3267_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__0(lean_object* v_inst_3270_, lean_object* v_depth_3271_, lean_object* v_toBind_3272_, lean_object* v___f_3273_, lean_object* v_a_3274_, lean_object* v_x_3275_, lean_object* v___y_3276_){
_start:
{
lean_object* v_modifyEnv_3277_; lean_object* v___f_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; 
v_modifyEnv_3277_ = lean_ctor_get(v_inst_3270_, 1);
lean_inc(v_modifyEnv_3277_);
lean_dec_ref(v_inst_3270_);
v___f_3278_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3278_, 0, v_a_3274_);
lean_closure_set(v___f_3278_, 1, v_depth_3271_);
v___x_3279_ = lean_apply_1(v_modifyEnv_3277_, v___f_3278_);
v___x_3280_ = lean_apply_4(v_toBind_3272_, lean_box(0), lean_box(0), v___x_3279_, v___f_3273_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__1(lean_object* v_toPure_3281_, lean_object* v_inst_3282_, lean_object* v_depth_3283_, lean_object* v_toBind_3284_, lean_object* v_inst_3285_, lean_object* v___f_3286_, lean_object* v_____do__lift_3287_){
_start:
{
lean_object* v___x_3288_; lean_object* v___f_3289_; lean_object* v___f_3290_; size_t v_sz_3291_; size_t v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; 
v___x_3288_ = lean_box(0);
v___f_3289_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3289_, 0, v___x_3288_);
lean_closure_set(v___f_3289_, 1, v_toPure_3281_);
lean_inc(v_toBind_3284_);
v___f_3290_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3290_, 0, v_inst_3282_);
lean_closure_set(v___f_3290_, 1, v_depth_3283_);
lean_closure_set(v___f_3290_, 2, v_toBind_3284_);
lean_closure_set(v___f_3290_, 3, v___f_3289_);
v_sz_3291_ = lean_array_size(v_____do__lift_3287_);
v___x_3292_ = ((size_t)0ULL);
v___x_3293_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3285_, v_____do__lift_3287_, v___f_3290_, v_sz_3291_, v___x_3292_, v___x_3288_);
v___x_3294_ = lean_apply_4(v_toBind_3284_, lean_box(0), lean_box(0), v___x_3293_, v___f_3286_);
return v___x_3294_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg(lean_object* v_inst_3295_, lean_object* v_inst_3296_, lean_object* v_inst_3297_, lean_object* v_depth_3298_){
_start:
{
lean_object* v_toApplicative_3299_; lean_object* v_toBind_3300_; lean_object* v_toPure_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___f_3304_; lean_object* v___f_3305_; lean_object* v___x_3306_; 
v_toApplicative_3299_ = lean_ctor_get(v_inst_3295_, 0);
v_toBind_3300_ = lean_ctor_get(v_inst_3295_, 1);
lean_inc_n(v_toBind_3300_, 2);
v_toPure_3301_ = lean_ctor_get(v_toApplicative_3299_, 1);
lean_inc_n(v_toPure_3301_, 2);
v___x_3302_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3303_ = lean_apply_2(v_inst_3297_, lean_box(0), v___x_3302_);
v___f_3304_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3304_, 0, v_toPure_3301_);
v___f_3305_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3305_, 0, v_toPure_3301_);
lean_closure_set(v___f_3305_, 1, v_inst_3296_);
lean_closure_set(v___f_3305_, 2, v_depth_3298_);
lean_closure_set(v___f_3305_, 3, v_toBind_3300_);
lean_closure_set(v___f_3305_, 4, v_inst_3295_);
lean_closure_set(v___f_3305_, 5, v___f_3304_);
v___x_3306_ = lean_apply_4(v_toBind_3300_, lean_box(0), lean_box(0), v___x_3303_, v___f_3305_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal(lean_object* v_m_3307_, lean_object* v_inst_3308_, lean_object* v_inst_3309_, lean_object* v_inst_3310_, lean_object* v_depth_3311_){
_start:
{
lean_object* v___x_3312_; 
v___x_3312_ = l_Lean_setDelimitsLocal___redArg(v_inst_3308_, v_inst_3309_, v_inst_3310_, v_depth_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__2(lean_object* v_a_3313_, lean_object* v_namespaceName_3314_, lean_object* v_x_3315_){
_start:
{
lean_object* v___x_3316_; 
v___x_3316_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_a_3313_, v_x_3315_, v_namespaceName_3314_);
return v___x_3316_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__0(lean_object* v_inst_3317_, lean_object* v_namespaceName_3318_, lean_object* v_toBind_3319_, lean_object* v___f_3320_, lean_object* v_a_3321_, lean_object* v_x_3322_, lean_object* v___y_3323_){
_start:
{
lean_object* v_modifyEnv_3324_; lean_object* v___f_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v_modifyEnv_3324_ = lean_ctor_get(v_inst_3317_, 1);
lean_inc(v_modifyEnv_3324_);
lean_dec_ref(v_inst_3317_);
v___f_3325_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3325_, 0, v_a_3321_);
lean_closure_set(v___f_3325_, 1, v_namespaceName_3318_);
v___x_3326_ = lean_apply_1(v_modifyEnv_3324_, v___f_3325_);
v___x_3327_ = lean_apply_4(v_toBind_3319_, lean_box(0), lean_box(0), v___x_3326_, v___f_3320_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__1(lean_object* v_toPure_3328_, lean_object* v_inst_3329_, lean_object* v_namespaceName_3330_, lean_object* v_toBind_3331_, lean_object* v_inst_3332_, lean_object* v___f_3333_, lean_object* v_____do__lift_3334_){
_start:
{
lean_object* v___x_3335_; lean_object* v___f_3336_; lean_object* v___f_3337_; size_t v_sz_3338_; size_t v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; 
v___x_3335_ = lean_box(0);
v___f_3336_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3336_, 0, v___x_3335_);
lean_closure_set(v___f_3336_, 1, v_toPure_3328_);
lean_inc(v_toBind_3331_);
v___f_3337_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3337_, 0, v_inst_3329_);
lean_closure_set(v___f_3337_, 1, v_namespaceName_3330_);
lean_closure_set(v___f_3337_, 2, v_toBind_3331_);
lean_closure_set(v___f_3337_, 3, v___f_3336_);
v_sz_3338_ = lean_array_size(v_____do__lift_3334_);
v___x_3339_ = ((size_t)0ULL);
v___x_3340_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3332_, v_____do__lift_3334_, v___f_3337_, v_sz_3338_, v___x_3339_, v___x_3335_);
v___x_3341_ = lean_apply_4(v_toBind_3331_, lean_box(0), lean_box(0), v___x_3340_, v___f_3333_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg(lean_object* v_inst_3342_, lean_object* v_inst_3343_, lean_object* v_inst_3344_, lean_object* v_namespaceName_3345_){
_start:
{
lean_object* v_toApplicative_3346_; lean_object* v_toBind_3347_; lean_object* v_toPure_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___f_3351_; lean_object* v___f_3352_; lean_object* v___x_3353_; 
v_toApplicative_3346_ = lean_ctor_get(v_inst_3342_, 0);
v_toBind_3347_ = lean_ctor_get(v_inst_3342_, 1);
lean_inc_n(v_toBind_3347_, 2);
v_toPure_3348_ = lean_ctor_get(v_toApplicative_3346_, 1);
lean_inc_n(v_toPure_3348_, 2);
v___x_3349_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3350_ = lean_apply_2(v_inst_3344_, lean_box(0), v___x_3349_);
v___f_3351_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3351_, 0, v_toPure_3348_);
v___f_3352_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3352_, 0, v_toPure_3348_);
lean_closure_set(v___f_3352_, 1, v_inst_3343_);
lean_closure_set(v___f_3352_, 2, v_namespaceName_3345_);
lean_closure_set(v___f_3352_, 3, v_toBind_3347_);
lean_closure_set(v___f_3352_, 4, v_inst_3342_);
lean_closure_set(v___f_3352_, 5, v___f_3351_);
v___x_3353_ = lean_apply_4(v_toBind_3347_, lean_box(0), lean_box(0), v___x_3350_, v___f_3352_);
return v___x_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped(lean_object* v_m_3354_, lean_object* v_inst_3355_, lean_object* v_inst_3356_, lean_object* v_inst_3357_, lean_object* v_namespaceName_3358_){
_start:
{
lean_object* v___x_3359_; 
v___x_3359_ = l_Lean_activateScoped___redArg(v_inst_3355_, v_inst_3356_, v_inst_3357_, v_namespaceName_3358_);
return v___x_3359_;
}
}
static lean_object* _init_l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam(void){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(lean_object* v___y_3361_){
_start:
{
lean_inc(v___y_3361_);
return v___y_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed(lean_object* v___y_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(v___y_3362_);
lean_dec(v___y_3362_);
return v_res_3363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(lean_object* v_x_3364_, lean_object* v_a_3365_, lean_object* v___y_3366_){
_start:
{
uint8_t v_tag_3368_; 
v_tag_3368_ = 0;
struct lean_results_1 _res = {v_a_3365_, v_tag_3368_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed(lean_object* v_x_3369_, lean_object* v_a_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_){
_start:
{
lean_object* v_res_3373_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(v_x_3369_, v_a_3370_, v___y_3371_);
v_res_3373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3373_, 0, _res.v0);
}
lean_dec_ref(v___y_3371_);
lean_dec(v_x_3369_);
return v_res_3373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(lean_object* v_initial_3374_){
_start:
{
uint8_t v_tag_3376_; 
v_tag_3376_ = 0;
struct lean_results_1 _res = {v_initial_3374_, v_tag_3376_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed(lean_object* v_initial_3377_, lean_object* v___y_3378_){
_start:
{
lean_object* v_res_3379_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(v_initial_3377_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
return v_res_3379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object* v_descr_3382_){
_start:
{
lean_object* v_name_3384_; lean_object* v_addEntry_3385_; lean_object* v_addImportedEntry_3386_; lean_object* v_initial_3387_; lean_object* v_finalizeImport_3388_; lean_object* v_exportEntry_x3f_3389_; uint8_t v_trackGen_3390_; uint8_t v_logWrites_3391_; lean_object* v_entryDecl_x3f_3392_; lean_object* v_importGlobals_x3f_3393_; lean_object* v___f_3394_; lean_object* v___f_3395_; lean_object* v___f_3396_; 
v_name_3384_ = lean_ctor_get(v_descr_3382_, 0);
lean_inc(v_name_3384_);
v_addEntry_3385_ = lean_ctor_get(v_descr_3382_, 1);
lean_inc(v_addEntry_3385_);
v_addImportedEntry_3386_ = lean_ctor_get(v_descr_3382_, 2);
lean_inc(v_addImportedEntry_3386_);
v_initial_3387_ = lean_ctor_get(v_descr_3382_, 3);
lean_inc_n(v_initial_3387_, 2);
v_finalizeImport_3388_ = lean_ctor_get(v_descr_3382_, 4);
lean_inc(v_finalizeImport_3388_);
v_exportEntry_x3f_3389_ = lean_ctor_get(v_descr_3382_, 5);
lean_inc_ref(v_exportEntry_x3f_3389_);
v_trackGen_3390_ = lean_ctor_get_uint8(v_descr_3382_, sizeof(void*)*8);
v_logWrites_3391_ = lean_ctor_get_uint8(v_descr_3382_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3392_ = lean_ctor_get(v_descr_3382_, 6);
lean_inc(v_entryDecl_x3f_3392_);
v_importGlobals_x3f_3393_ = lean_ctor_get(v_descr_3382_, 7);
lean_inc(v_importGlobals_x3f_3393_);
lean_dec_ref(v_descr_3382_);
v___f_3394_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0));
v___f_3395_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1));
v___f_3396_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_3396_, 0, v_initial_3387_);
if (!lean_is_scalar(v_importGlobals_x3f_3393_))
{
lean_object* v_val_3402_; lean_object* v___x_3403_; 
lean_dec(v_initial_3387_);
v_val_3402_ = lean_ctor_get(v_importGlobals_x3f_3393_, 0);
lean_inc(v_val_3402_);
lean_dec_ref_known(v_importGlobals_x3f_3393_, 1);
v___x_3403_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_3403_, 0, v_name_3384_);
lean_ctor_set(v___x_3403_, 1, v___f_3396_);
lean_ctor_set(v___x_3403_, 2, v___f_3395_);
lean_ctor_set(v___x_3403_, 3, v___f_3394_);
lean_ctor_set(v___x_3403_, 4, v_addEntry_3385_);
lean_ctor_set(v___x_3403_, 5, v_addImportedEntry_3386_);
lean_ctor_set(v___x_3403_, 6, v_finalizeImport_3388_);
lean_ctor_set(v___x_3403_, 7, v_exportEntry_x3f_3389_);
lean_ctor_set(v___x_3403_, 8, v_entryDecl_x3f_3392_);
lean_ctor_set(v___x_3403_, 9, v_val_3402_);
lean_ctor_set_uint8(v___x_3403_, sizeof(void*)*10, v_trackGen_3390_);
lean_ctor_set_uint8(v___x_3403_, sizeof(void*)*10 + 1, v_logWrites_3391_);
return l_Lean_registerScopedEnvExtension___redArg(v___x_3403_);
}
else
{
lean_object* v___x_3397_; lean_object* v_coreDescr_3398_; lean_object* v___x_3399_; 
lean_inc_n(v_addImportedEntry_3386_, 2);
lean_inc_ref(v___f_3396_);
v___x_3397_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_3397_, 0, lean_box(0));
lean_closure_set(v___x_3397_, 1, lean_box(0));
lean_closure_set(v___x_3397_, 2, lean_box(0));
lean_closure_set(v___x_3397_, 3, v___f_3396_);
lean_closure_set(v___x_3397_, 4, v___f_3395_);
lean_closure_set(v___x_3397_, 5, v_addImportedEntry_3386_);
lean_inc(v_finalizeImport_3388_);
v_coreDescr_3398_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_coreDescr_3398_, 0, v_name_3384_);
lean_ctor_set(v_coreDescr_3398_, 1, v___f_3396_);
lean_ctor_set(v_coreDescr_3398_, 2, v___f_3395_);
lean_ctor_set(v_coreDescr_3398_, 3, v___f_3394_);
lean_ctor_set(v_coreDescr_3398_, 4, v_addEntry_3385_);
lean_ctor_set(v_coreDescr_3398_, 5, v_addImportedEntry_3386_);
lean_ctor_set(v_coreDescr_3398_, 6, v_finalizeImport_3388_);
lean_ctor_set(v_coreDescr_3398_, 7, v_exportEntry_x3f_3389_);
lean_ctor_set(v_coreDescr_3398_, 8, v_entryDecl_x3f_3392_);
lean_ctor_set(v_coreDescr_3398_, 9, v___x_3397_);
lean_ctor_set_uint8(v_coreDescr_3398_, sizeof(void*)*10, v_trackGen_3390_);
lean_ctor_set_uint8(v_coreDescr_3398_, sizeof(void*)*10 + 1, v_logWrites_3391_);
v___x_3399_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed), 8, 5);
lean_closure_set(v___x_3399_, 0, lean_box(0));
lean_closure_set(v___x_3399_, 1, lean_box(0));
lean_closure_set(v___x_3399_, 2, v_initial_3387_);
lean_closure_set(v___x_3399_, 3, v_addImportedEntry_3386_);
lean_closure_set(v___x_3399_, 4, v_finalizeImport_3388_);
return l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_coreDescr_3398_, v___x_3399_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(lean_object* v_descr_3406_, lean_object* v_a_3407_){
_start:
{
lean_object* v_res_3408_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3406_);
v_res_3408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3408_, 0, _res.v0);
}
return v_res_3408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension(lean_object* v_00_u03b1_3409_, lean_object* v_00_u03c3_3410_, lean_object* v_descr_3411_){
_start:
{
return l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3411_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___boxed(lean_object* v_00_u03b1_3415_, lean_object* v_00_u03c3_3416_, lean_object* v_descr_3417_, lean_object* v_a_3418_){
_start:
{
lean_object* v_res_3419_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtension(v_00_u03b1_3415_, v_00_u03c3_3416_, v_descr_3417_);
v_res_3419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3419_, 0, _res.v0);
}
return v_res_3419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(lean_object* v_summary_x3f_3420_){
_start:
{
lean_inc(v_summary_x3f_3420_);
return v_summary_x3f_3420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg___boxed(lean_object* v_summary_x3f_3421_){
_start:
{
lean_object* v_res_3422_; 
v_res_3422_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(v_summary_x3f_3421_);
lean_dec(v_summary_x3f_3421_);
return v_res_3422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(lean_object* v_00_u03b9_3423_, lean_object* v_summary_x3f_3424_){
_start:
{
lean_inc(v_summary_x3f_3424_);
return v_summary_x3f_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___boxed(lean_object* v_00_u03b9_3425_, lean_object* v_summary_x3f_3426_){
_start:
{
lean_object* v_res_3427_; 
v_res_3427_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(v_00_u03b9_3425_, v_summary_x3f_3426_);
lean_dec(v_summary_x3f_3426_);
return v_res_3427_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0(lean_object* v_s_3428_, lean_object* v_x_3429_){
_start:
{
return v_s_3428_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1(lean_object* v_x_3430_){
_start:
{
lean_object* v___x_3431_; 
v___x_3431_ = lean_box(0);
return v___x_3431_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2(lean_object* v_x_3434_){
_start:
{
lean_object* v___x_3435_; 
v___x_3435_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3435_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(lean_object* v_summaryName_3439_, lean_object* v_as_3440_, size_t v_sz_3441_, size_t v_i_3442_, lean_object* v_b_3443_){
_start:
{
uint8_t v___x_3444_; 
v___x_3444_ = lean_usize_dec_lt(v_i_3442_, v_sz_3441_);
if (v___x_3444_ == 0)
{
lean_inc_ref(v_b_3443_);
return v_b_3443_;
}
else
{
lean_object* v_a_3445_; lean_object* v_name_3446_; lean_object* v___x_3447_; uint8_t v___x_3448_; 
v_a_3445_ = lean_array_uget_borrowed(v_as_3440_, v_i_3442_);
v_name_3446_ = lean_ctor_get(v_a_3445_, 1);
v___x_3447_ = lean_box(0);
v___x_3448_ = lean_name_eq(v_name_3446_, v_summaryName_3439_);
if (v___x_3448_ == 0)
{
lean_object* v___x_3449_; size_t v___x_3450_; size_t v___x_3451_; 
v___x_3449_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v___x_3450_ = ((size_t)1ULL);
v___x_3451_ = lean_usize_add(v_i_3442_, v___x_3450_);
v_i_3442_ = v___x_3451_;
v_b_3443_ = v___x_3449_;
goto _start;
}
else
{
lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; 
lean_inc(v_a_3445_);
v___x_3453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3453_, 0, v_a_3445_);
v___x_3454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3454_, 0, v___x_3453_);
v___x_3455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3455_, 0, v___x_3454_);
lean_ctor_set(v___x_3455_, 1, v___x_3447_);
return v___x_3455_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___boxed(lean_object* v_summaryName_3456_, lean_object* v_as_3457_, lean_object* v_sz_3458_, lean_object* v_i_3459_, lean_object* v_b_3460_){
_start:
{
size_t v_sz_boxed_3461_; size_t v_i_boxed_3462_; lean_object* v_res_3463_; 
v_sz_boxed_3461_ = lean_unbox_usize(v_sz_3458_);
lean_dec(v_sz_3458_);
v_i_boxed_3462_ = lean_unbox_usize(v_i_3459_);
lean_dec(v_i_3459_);
v_res_3463_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3456_, v_as_3457_, v_sz_boxed_3461_, v_i_boxed_3462_, v_b_3460_);
lean_dec_ref(v_b_3460_);
lean_dec_ref(v_as_3457_);
lean_dec(v_summaryName_3456_);
return v_res_3463_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3464_; 
v___x_3464_ = l_Array_instInhabited___redArg();
return v___x_3464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(lean_object* v___x_3468_, size_t v_sz_3469_, size_t v_i_3470_, lean_object* v_bs_3471_){
_start:
{
uint8_t v___x_3472_; 
v___x_3472_ = lean_usize_dec_lt(v_i_3470_, v_sz_3469_);
if (v___x_3472_ == 0)
{
return v_bs_3471_;
}
else
{
lean_object* v___x_3473_; lean_object* v_v_3474_; lean_object* v___x_3475_; lean_object* v_bs_x27_3476_; lean_object* v___y_3478_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; uint8_t v___x_3486_; 
v___x_3473_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0);
v_v_3474_ = lean_array_uget(v_bs_3471_, v_i_3470_);
v___x_3475_ = lean_unsigned_to_nat(0u);
v_bs_x27_3476_ = lean_array_uset(v_bs_3471_, v_i_3470_, v___x_3475_);
v___x_3483_ = lean_usize_to_nat(v_i_3470_);
v___x_3484_ = lean_array_get_borrowed(v___x_3473_, v___x_3468_, v___x_3483_);
lean_dec(v___x_3483_);
v___x_3485_ = lean_array_get_size(v___x_3484_);
v___x_3486_ = lean_nat_dec_lt(v___x_3475_, v___x_3485_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3487_; uint8_t v___x_3488_; 
v___x_3487_ = lean_array_get_size(v_v_3474_);
v___x_3488_ = lean_nat_dec_eq(v___x_3487_, v___x_3475_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3489_ = lean_box(0);
v___x_3490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3490_, 0, v___x_3489_);
lean_ctor_set(v___x_3490_, 1, v_v_3474_);
v___y_3478_ = v___x_3490_;
goto v___jp_3477_;
}
else
{
lean_object* v___x_3491_; 
lean_dec(v_v_3474_);
v___x_3491_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1));
v___y_3478_ = v___x_3491_;
goto v___jp_3477_;
}
}
else
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3492_ = lean_array_fget_borrowed(v___x_3484_, v___x_3475_);
lean_inc(v___x_3492_);
v___x_3493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3493_, 0, v___x_3492_);
v___x_3494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3494_, 0, v___x_3493_);
lean_ctor_set(v___x_3494_, 1, v_v_3474_);
v___y_3478_ = v___x_3494_;
goto v___jp_3477_;
}
v___jp_3477_:
{
size_t v___x_3479_; size_t v___x_3480_; lean_object* v___x_3481_; 
v___x_3479_ = ((size_t)1ULL);
v___x_3480_ = lean_usize_add(v_i_3470_, v___x_3479_);
v___x_3481_ = lean_array_uset(v_bs_x27_3476_, v_i_3470_, v___y_3478_);
v_i_3470_ = v___x_3480_;
v_bs_3471_ = v___x_3481_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___boxed(lean_object* v___x_3495_, lean_object* v_sz_3496_, lean_object* v_i_3497_, lean_object* v_bs_3498_){
_start:
{
size_t v_sz_boxed_3499_; size_t v_i_boxed_3500_; lean_object* v_res_3501_; 
v_sz_boxed_3499_ = lean_unbox_usize(v_sz_3496_);
lean_dec(v_sz_3496_);
v_i_boxed_3500_ = lean_unbox_usize(v_i_3497_);
lean_dec(v_i_3497_);
v_res_3501_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3495_, v_sz_boxed_3499_, v_i_boxed_3500_, v_bs_3498_);
lean_dec_ref(v___x_3495_);
return v_res_3501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(lean_object* v_summaryName_3504_, lean_object* v___x_3505_, lean_object* v_addImported_3506_, lean_object* v_initial_3507_, lean_object* v_as_3508_, lean_object* v___y_3509_){
_start:
{
lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3522_; size_t v_sz_3523_; size_t v___x_3524_; lean_object* v___x_3525_; lean_object* v_fst_3526_; 
v___x_3511_ = l_Lean_persistentEnvExtensionsRef;
v___x_3512_ = lean_st_ref_get(v___x_3511_);
v___x_3522_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v_sz_3523_ = lean_array_size(v___x_3512_);
v___x_3524_ = ((size_t)0ULL);
v___x_3525_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3504_, v___x_3512_, v_sz_3523_, v___x_3524_, v___x_3522_);
lean_dec(v___x_3512_);
v_fst_3526_ = lean_ctor_get(v___x_3525_, 0);
lean_inc(v_fst_3526_);
lean_dec_ref(v___x_3525_);
if (!lean_is_scalar(v_fst_3526_))
{
lean_object* v_val_3527_; 
v_val_3527_ = lean_ctor_get(v_fst_3526_, 0);
lean_inc(v_val_3527_);
lean_dec_ref_known(v_fst_3526_, 1);
if (lean_obj_tag(v_val_3527_) == 1)
{
lean_object* v_val_3528_; lean_object* v_env_3529_; lean_object* v_toEnvExtension_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; lean_object* v___x_3534_; lean_object* v_importedEntries_3535_; size_t v_sz_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; 
lean_dec(v_summaryName_3504_);
v_val_3528_ = lean_ctor_get(v_val_3527_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v_val_3527_, 1);
v_env_3529_ = lean_ctor_get(v___y_3509_, 0);
v_toEnvExtension_3530_ = lean_ctor_get(v_val_3528_, 0);
lean_inc_ref(v_toEnvExtension_3530_);
lean_dec(v_val_3528_);
v___x_3531_ = lean_box(1);
v___x_3532_ = lean_box(0);
v___x_3533_ = 0;
v___x_3534_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3505_, v_toEnvExtension_3530_, v_env_3529_, v___x_3531_, v___x_3532_, v___x_3533_);
lean_dec_ref(v_toEnvExtension_3530_);
v_importedEntries_3535_ = lean_ctor_get(v___x_3534_, 0);
lean_inc_ref(v_importedEntries_3535_);
lean_dec(v___x_3534_);
v_sz_3536_ = lean_array_size(v_as_3508_);
v___x_3537_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v_importedEntries_3535_, v_sz_3536_, v___x_3524_, v_as_3508_);
lean_dec_ref(v_importedEntries_3535_);
lean_inc_ref(v___y_3509_);
v___x_3538_ = lean_apply_4(v_addImported_3506_, v_initial_3507_, v___x_3537_, v___y_3509_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3538_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3538_);
lean_dec_ref(v___x_3538_);
return _res;
}
else
{
lean_dec(v_val_3527_);
lean_dec_ref(v_as_3508_);
lean_dec(v_initial_3507_);
lean_dec_ref(v_addImported_3506_);
goto v___jp_3513_;
}
}
else
{
lean_dec_ref(v_as_3508_);
lean_dec(v_initial_3507_);
lean_dec_ref(v_addImported_3506_);
goto v___jp_3513_;
}
v___jp_3513_:
{
lean_object* v___x_3514_; uint8_t v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; uint8_t v_tag_3521_; 
v___x_3514_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0));
v___x_3515_ = 1;
v___x_3516_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_summaryName_3504_, v___x_3515_);
v___x_3517_ = lean_string_append(v___x_3514_, v___x_3516_);
lean_dec_ref(v___x_3516_);
v___x_3518_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1));
v___x_3519_ = lean_string_append(v___x_3517_, v___x_3518_);
v___x_3520_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3520_, 0, v___x_3519_);
v_tag_3521_ = 1;
struct lean_results_1 _res = {v___x_3520_, v_tag_3521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed(lean_object* v_summaryName_3539_, lean_object* v___x_3540_, lean_object* v_addImported_3541_, lean_object* v_initial_3542_, lean_object* v_as_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_){
_start:
{
lean_object* v_res_3546_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(v_summaryName_3539_, v___x_3540_, v_addImported_3541_, v_initial_3542_, v_as_3543_, v___y_3544_);
v_res_3546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3546_, 0, _res.v0);
}
lean_dec_ref(v___y_3544_);
lean_dec_ref(v___x_3540_);
return v_res_3546_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(lean_object* v_as_3547_, size_t v_i_3548_, size_t v_stop_3549_, lean_object* v_b_3550_){
_start:
{
lean_object* v___y_3552_; uint8_t v___x_3556_; 
v___x_3556_ = lean_usize_dec_eq(v_i_3548_, v_stop_3549_);
if (v___x_3556_ == 0)
{
lean_object* v___x_3557_; 
v___x_3557_ = lean_array_uget_borrowed(v_as_3547_, v_i_3548_);
if (lean_obj_tag(v___x_3557_) == 0)
{
lean_object* v_a_3558_; lean_object* v___x_3559_; 
v_a_3558_ = lean_ctor_get(v___x_3557_, 0);
lean_inc(v_a_3558_);
v___x_3559_ = lean_array_push(v_b_3550_, v_a_3558_);
v___y_3552_ = v___x_3559_;
goto v___jp_3551_;
}
else
{
v___y_3552_ = v_b_3550_;
goto v___jp_3551_;
}
}
else
{
return v_b_3550_;
}
v___jp_3551_:
{
size_t v___x_3553_; size_t v___x_3554_; 
v___x_3553_ = ((size_t)1ULL);
v___x_3554_ = lean_usize_add(v_i_3548_, v___x_3553_);
v_i_3548_ = v___x_3554_;
v_b_3550_ = v___y_3552_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg___boxed(lean_object* v_as_3560_, lean_object* v_i_3561_, lean_object* v_stop_3562_, lean_object* v_b_3563_){
_start:
{
size_t v_i_boxed_3564_; size_t v_stop_boxed_3565_; lean_object* v_res_3566_; 
v_i_boxed_3564_ = lean_unbox_usize(v_i_3561_);
lean_dec(v_i_3561_);
v_stop_boxed_3565_ = lean_unbox_usize(v_stop_3562_);
lean_dec(v_stop_3562_);
v_res_3566_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3560_, v_i_boxed_3564_, v_stop_boxed_3565_, v_b_3563_);
lean_dec_ref(v_as_3560_);
return v_res_3566_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(lean_object* v_as_3567_, lean_object* v_start_3568_, lean_object* v_stop_3569_){
_start:
{
lean_object* v___x_3570_; uint8_t v___x_3571_; 
v___x_3570_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
v___x_3571_ = lean_nat_dec_lt(v_start_3568_, v_stop_3569_);
if (v___x_3571_ == 0)
{
return v___x_3570_;
}
else
{
lean_object* v___x_3572_; uint8_t v___x_3573_; 
v___x_3572_ = lean_array_get_size(v_as_3567_);
v___x_3573_ = lean_nat_dec_le(v_stop_3569_, v___x_3572_);
if (v___x_3573_ == 0)
{
uint8_t v___x_3574_; 
v___x_3574_ = lean_nat_dec_lt(v_start_3568_, v___x_3572_);
if (v___x_3574_ == 0)
{
return v___x_3570_;
}
else
{
size_t v___x_3575_; size_t v___x_3576_; lean_object* v___x_3577_; 
v___x_3575_ = lean_usize_of_nat(v_start_3568_);
v___x_3576_ = lean_usize_of_nat(v___x_3572_);
v___x_3577_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3567_, v___x_3575_, v___x_3576_, v___x_3570_);
return v___x_3577_;
}
}
else
{
size_t v___x_3578_; size_t v___x_3579_; lean_object* v___x_3580_; 
v___x_3578_ = lean_usize_of_nat(v_start_3568_);
v___x_3579_ = lean_usize_of_nat(v_stop_3569_);
v___x_3580_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3567_, v___x_3578_, v___x_3579_, v___x_3570_);
return v___x_3580_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg___boxed(lean_object* v_as_3581_, lean_object* v_start_3582_, lean_object* v_stop_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3581_, v_start_3582_, v_stop_3583_);
lean_dec(v_stop_3583_);
lean_dec(v_start_3582_);
lean_dec_ref(v_as_3581_);
return v_res_3584_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(lean_object* v_build_3585_, lean_object* v_env_3586_, lean_object* v_es_3587_){
_start:
{
lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; uint8_t v___x_3592_; 
v___x_3588_ = lean_unsigned_to_nat(0u);
v___x_3589_ = lean_array_get_size(v_es_3587_);
v___x_3590_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_es_3587_, v___x_3588_, v___x_3589_);
v___x_3591_ = lean_array_get_size(v___x_3590_);
v___x_3592_ = lean_nat_dec_eq(v___x_3591_, v___x_3588_);
if (v___x_3592_ == 0)
{
lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
v___x_3593_ = lean_apply_2(v_build_3585_, v_env_3586_, v___x_3590_);
v___x_3594_ = lean_unsigned_to_nat(1u);
v___x_3595_ = lean_mk_empty_array_with_capacity(v___x_3594_);
v___x_3596_ = lean_array_push(v___x_3595_, v___x_3593_);
return v___x_3596_;
}
else
{
lean_object* v___x_3597_; 
lean_dec_ref(v___x_3590_);
lean_dec_ref(v_env_3586_);
lean_dec(v_build_3585_);
v___x_3597_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3597_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4___boxed(lean_object* v_build_3598_, lean_object* v_env_3599_, lean_object* v_es_3600_){
_start:
{
lean_object* v_res_3601_; 
v_res_3601_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3598_, v_env_3599_, v_es_3600_);
lean_dec_ref(v_es_3600_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5(lean_object* v_a_3602_, lean_object* v___x_3603_, lean_object* v_build_3604_, lean_object* v_env_3605_, lean_object* v_x_3606_){
_start:
{
lean_object* v_ext_3607_; lean_object* v_toEnvExtension_3608_; lean_object* v_descr_3609_; lean_object* v_asyncMode_3610_; lean_object* v___x_3611_; uint8_t v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v_state_3615_; lean_object* v___x_3616_; lean_object* v_exported_3617_; lean_object* v_server_3618_; lean_object* v_private_3619_; lean_object* v___x_3621_; uint8_t v_isShared_3622_; uint8_t v_isSharedCheck_3629_; 
v_ext_3607_ = lean_ctor_get(v_a_3602_, 1);
v_toEnvExtension_3608_ = lean_ctor_get(v_ext_3607_, 0);
lean_inc_ref(v_toEnvExtension_3608_);
v_descr_3609_ = lean_ctor_get(v_a_3602_, 0);
lean_inc_ref(v_descr_3609_);
lean_dec_ref(v_a_3602_);
v_asyncMode_3610_ = lean_ctor_get(v_toEnvExtension_3608_, 2);
lean_inc(v_asyncMode_3610_);
v___x_3611_ = lean_box(0);
v___x_3612_ = 0;
v___x_3613_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3603_);
v___x_3614_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3613_, v_toEnvExtension_3608_, v_env_3605_, v_asyncMode_3610_, v___x_3611_, v___x_3612_);
lean_dec(v_asyncMode_3610_);
lean_dec_ref(v_toEnvExtension_3608_);
lean_dec_ref(v___x_3613_);
v_state_3615_ = lean_ctor_get(v___x_3614_, 1);
lean_inc(v_state_3615_);
lean_dec(v___x_3614_);
lean_inc_ref(v_env_3605_);
v___x_3616_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_3609_, v_env_3605_, v_state_3615_);
v_exported_3617_ = lean_ctor_get(v___x_3616_, 0);
v_server_3618_ = lean_ctor_get(v___x_3616_, 1);
v_private_3619_ = lean_ctor_get(v___x_3616_, 2);
v_isSharedCheck_3629_ = !lean_is_exclusive(v___x_3616_);
if (v_isSharedCheck_3629_ == 0)
{
v___x_3621_ = v___x_3616_;
v_isShared_3622_ = v_isSharedCheck_3629_;
goto v_resetjp_3620_;
}
else
{
lean_inc(v_private_3619_);
lean_inc(v_server_3618_);
lean_inc(v_exported_3617_);
lean_dec(v___x_3616_);
v___x_3621_ = lean_box(0);
v_isShared_3622_ = v_isSharedCheck_3629_;
goto v_resetjp_3620_;
}
v_resetjp_3620_:
{
lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3627_; 
lean_inc_ref_n(v_env_3605_, 2);
lean_inc_n(v_build_3604_, 2);
v___x_3623_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3604_, v_env_3605_, v_exported_3617_);
lean_dec(v_exported_3617_);
v___x_3624_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3604_, v_env_3605_, v_server_3618_);
lean_dec(v_server_3618_);
v___x_3625_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3604_, v_env_3605_, v_private_3619_);
lean_dec(v_private_3619_);
if (v_isShared_3622_ == 0)
{
lean_ctor_set(v___x_3621_, 2, v___x_3625_);
lean_ctor_set(v___x_3621_, 1, v___x_3624_);
lean_ctor_set(v___x_3621_, 0, v___x_3623_);
v___x_3627_ = v___x_3621_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3628_; 
v_reuseFailAlloc_3628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3628_, 0, v___x_3623_);
lean_ctor_set(v_reuseFailAlloc_3628_, 1, v___x_3624_);
lean_ctor_set(v_reuseFailAlloc_3628_, 2, v___x_3625_);
v___x_3627_ = v_reuseFailAlloc_3628_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
return v___x_3627_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(lean_object* v___x_3630_){
_start:
{
uint8_t v_tag_3632_; 
v_tag_3632_ = 0;
struct lean_results_1 _res = {v___x_3630_, v_tag_3632_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed(lean_object* v___x_3633_, lean_object* v___y_3634_){
_start:
{
lean_object* v_res_3635_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(v___x_3633_);
v_res_3635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3635_, 0, _res.v0);
}
return v_res_3635_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(lean_object* v___x_3636_, lean_object* v_x_3637_, lean_object* v___y_3638_){
_start:
{
uint8_t v_tag_3640_; 
v_tag_3640_ = 0;
struct lean_results_1 _res = {v___x_3636_, v_tag_3640_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed(lean_object* v___x_3641_, lean_object* v_x_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
lean_object* v_res_3645_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(v___x_3641_, v_x_3642_, v___y_3643_);
v_res_3645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3645_, 0, _res.v0);
}
lean_dec_ref(v___y_3643_);
lean_dec_ref(v_x_3642_);
return v_res_3645_;
}
}
static lean_object* _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = l_Lean_instInhabitedEnvExtensionState;
v___x_3650_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3649_);
return v___x_3650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(lean_object* v_descr_3658_, lean_object* v_build_3659_, lean_object* v_addImported_3660_){
_start:
{
lean_object* v_name_3662_; lean_object* v_addEntry_3663_; lean_object* v_addImportedEntry_3664_; lean_object* v_initial_3665_; lean_object* v_finalizeImport_3666_; lean_object* v_exportEntry_x3f_3667_; uint8_t v_trackGen_3668_; uint8_t v_logWrites_3669_; lean_object* v_entryDecl_x3f_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3700_; 
v_name_3662_ = lean_ctor_get(v_descr_3658_, 0);
v_addEntry_3663_ = lean_ctor_get(v_descr_3658_, 1);
v_addImportedEntry_3664_ = lean_ctor_get(v_descr_3658_, 2);
v_initial_3665_ = lean_ctor_get(v_descr_3658_, 3);
v_finalizeImport_3666_ = lean_ctor_get(v_descr_3658_, 4);
v_exportEntry_x3f_3667_ = lean_ctor_get(v_descr_3658_, 5);
v_trackGen_3668_ = lean_ctor_get_uint8(v_descr_3658_, sizeof(void*)*8);
v_logWrites_3669_ = lean_ctor_get_uint8(v_descr_3658_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3670_ = lean_ctor_get(v_descr_3658_, 6);
v_isSharedCheck_3700_ = !lean_is_exclusive(v_descr_3658_);
if (v_isSharedCheck_3700_ == 0)
{
lean_object* v_unused_3701_; 
v_unused_3701_ = lean_ctor_get(v_descr_3658_, 7);
lean_dec(v_unused_3701_);
v___x_3672_ = v_descr_3658_;
v_isShared_3673_ = v_isSharedCheck_3700_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_entryDecl_x3f_3670_);
lean_inc(v_exportEntry_x3f_3667_);
lean_inc(v_finalizeImport_3666_);
lean_inc(v_initial_3665_);
lean_inc(v_addImportedEntry_3664_);
lean_inc(v_addEntry_3663_);
lean_inc(v_name_3662_);
lean_dec(v_descr_3658_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3700_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___f_3674_; lean_object* v___f_3675_; lean_object* v___f_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v_summaryName_3679_; lean_object* v___f_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3684_; 
v___f_3674_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0));
v___f_3675_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1));
v___f_3676_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2));
v___x_3677_ = lean_obj_once(&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3, &l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3_once, _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3);
v___x_3678_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5));
lean_inc(v_name_3662_);
v_summaryName_3679_ = l_Lean_Name_append(v_name_3662_, v___x_3678_);
lean_inc(v_initial_3665_);
lean_inc(v_summaryName_3679_);
v___f_3680_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_3680_, 0, v_summaryName_3679_);
lean_closure_set(v___f_3680_, 1, v___x_3677_);
lean_closure_set(v___f_3680_, 2, v_addImported_3660_);
lean_closure_set(v___f_3680_, 3, v_initial_3665_);
v___x_3681_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_3682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3682_, 0, v___f_3680_);
if (v_isShared_3673_ == 0)
{
lean_ctor_set(v___x_3672_, 7, v___x_3682_);
v___x_3684_ = v___x_3672_;
goto v_reusejp_3683_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v_name_3662_);
lean_ctor_set(v_reuseFailAlloc_3699_, 1, v_addEntry_3663_);
lean_ctor_set(v_reuseFailAlloc_3699_, 2, v_addImportedEntry_3664_);
lean_ctor_set(v_reuseFailAlloc_3699_, 3, v_initial_3665_);
lean_ctor_set(v_reuseFailAlloc_3699_, 4, v_finalizeImport_3666_);
lean_ctor_set(v_reuseFailAlloc_3699_, 5, v_exportEntry_x3f_3667_);
lean_ctor_set(v_reuseFailAlloc_3699_, 6, v_entryDecl_x3f_3670_);
lean_ctor_set(v_reuseFailAlloc_3699_, 7, v___x_3682_);
lean_ctor_set_uint8(v_reuseFailAlloc_3699_, sizeof(void*)*8, v_trackGen_3668_);
lean_ctor_set_uint8(v_reuseFailAlloc_3699_, sizeof(void*)*8 + 1, v_logWrites_3669_);
v___x_3684_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3683_;
}
v_reusejp_3683_:
{
lean_object* v___y_3685_; uint8_t v___y_3686_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtension___redArg(v___x_3684_);
v___y_3685_ = _res.v0;
v___y_3686_ = _res.v1;
}
if (v___y_3686_ == 0)
{
lean_object* v___f_3687_; lean_object* v___f_3688_; lean_object* v___f_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; uint8_t v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___y_3695_; uint8_t v___y_3696_; 
lean_inc(v___y_3685_);
v___f_3687_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5), 5, 3);
lean_closure_set(v___f_3687_, 0, v___y_3685_);
lean_closure_set(v___f_3687_, 1, v___x_3681_);
lean_closure_set(v___f_3687_, 2, v_build_3659_);
v___f_3688_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6));
v___f_3689_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7));
v___x_3690_ = lean_box(2);
v___x_3691_ = lean_box(0);
v___x_3692_ = 0;
v___x_3693_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3693_, 0, v_summaryName_3679_);
lean_ctor_set(v___x_3693_, 1, v___f_3688_);
lean_ctor_set(v___x_3693_, 2, v___f_3689_);
lean_ctor_set(v___x_3693_, 3, v___f_3674_);
lean_ctor_set(v___x_3693_, 4, v___f_3687_);
lean_ctor_set(v___x_3693_, 5, v___f_3675_);
lean_ctor_set(v___x_3693_, 6, v___x_3690_);
lean_ctor_set(v___x_3693_, 7, v___x_3691_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*8, v___x_3692_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*8 + 1, v___x_3692_);
v___x_3694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3693_);
lean_ctor_set(v___x_3694_, 1, v___f_3676_);
{
struct lean_results_1 _res = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3694_);
v___y_3695_ = _res.v0;
v___y_3696_ = _res.v1;
}
if (v___y_3696_ == 0)
{
uint8_t v_tag_3697_; 
lean_dec(v___y_3695_);
v_tag_3697_ = 0;
struct lean_results_1 _res = {v___y_3685_, v_tag_3697_};
return _res;
}
else
{
uint8_t v_tag_3698_; 
lean_dec(v___y_3685_);
v_tag_3698_ = 1;
struct lean_results_1 _res = {v___y_3695_, v_tag_3698_};
return _res;
}
}
else
{
lean_dec(v_summaryName_3679_);
lean_dec(v_build_3659_);
struct lean_results_1 _res = {v___y_3685_, v___y_3686_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___boxed(lean_object* v_descr_3702_, lean_object* v_build_3703_, lean_object* v_addImported_3704_, lean_object* v_a_3705_){
_start:
{
lean_object* v_res_3706_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3702_, v_build_3703_, v_addImported_3704_);
v_res_3706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3706_, 0, _res.v0);
}
return v_res_3706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimpleScopedEnvExtensionWithSummaries(lean_object* v_00_u03b1_3707_, lean_object* v_00_u03c3_3708_, lean_object* v_00_u03b9_3709_, lean_object* v_descr_3710_, lean_object* v_build_3711_, lean_object* v_addImported_3712_){
_start:
{
return l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3710_, v_build_3711_, v_addImported_3712_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___boxed(lean_object* v_00_u03b1_3716_, lean_object* v_00_u03c3_3717_, lean_object* v_00_u03b9_3718_, lean_object* v_descr_3719_, lean_object* v_build_3720_, lean_object* v_addImported_3721_, lean_object* v_a_3722_){
_start:
{
lean_object* v_res_3723_; 
{
struct lean_results_1 _res = l_Lean_registerSimpleScopedEnvExtensionWithSummaries(v_00_u03b1_3716_, v_00_u03c3_3717_, v_00_u03b9_3718_, v_descr_3719_, v_build_3720_, v_addImported_3721_);
v_res_3723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3723_, 0, _res.v0);
}
return v_res_3723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(lean_object* v_00_u03b1_3724_, lean_object* v_00_u03b9_3725_, lean_object* v___x_3726_, lean_object* v_as_3727_, size_t v_sz_3728_, size_t v_i_3729_, lean_object* v_bs_3730_){
_start:
{
lean_object* v___x_3731_; 
v___x_3731_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3726_, v_sz_3728_, v_i_3729_, v_bs_3730_);
return v___x_3731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___boxed(lean_object* v_00_u03b1_3732_, lean_object* v_00_u03b9_3733_, lean_object* v___x_3734_, lean_object* v_as_3735_, lean_object* v_sz_3736_, lean_object* v_i_3737_, lean_object* v_bs_3738_){
_start:
{
size_t v_sz_boxed_3739_; size_t v_i_boxed_3740_; lean_object* v_res_3741_; 
v_sz_boxed_3739_ = lean_unbox_usize(v_sz_3736_);
lean_dec(v_sz_3736_);
v_i_boxed_3740_ = lean_unbox_usize(v_i_3737_);
lean_dec(v_i_3737_);
v_res_3741_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(v_00_u03b1_3732_, v_00_u03b9_3733_, v___x_3734_, v_as_3735_, v_sz_boxed_3739_, v_i_boxed_3740_, v_bs_3738_);
lean_dec_ref(v_as_3735_);
lean_dec_ref(v___x_3734_);
return v_res_3741_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(lean_object* v_00_u03b1_3742_, lean_object* v_as_3743_, lean_object* v_start_3744_, lean_object* v_stop_3745_){
_start:
{
lean_object* v___x_3746_; 
v___x_3746_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3743_, v_start_3744_, v_stop_3745_);
return v___x_3746_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___boxed(lean_object* v_00_u03b1_3747_, lean_object* v_as_3748_, lean_object* v_start_3749_, lean_object* v_stop_3750_){
_start:
{
lean_object* v_res_3751_; 
v_res_3751_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(v_00_u03b1_3747_, v_as_3748_, v_start_3749_, v_stop_3750_);
lean_dec(v_stop_3750_);
lean_dec(v_start_3749_);
lean_dec_ref(v_as_3748_);
return v_res_3751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(lean_object* v_00_u03b1_3752_, lean_object* v_as_3753_, size_t v_i_3754_, size_t v_stop_3755_, lean_object* v_b_3756_){
_start:
{
lean_object* v___x_3757_; 
v___x_3757_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3753_, v_i_3754_, v_stop_3755_, v_b_3756_);
return v___x_3757_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3758_, lean_object* v_as_3759_, lean_object* v_i_3760_, lean_object* v_stop_3761_, lean_object* v_b_3762_){
_start:
{
size_t v_i_boxed_3763_; size_t v_stop_boxed_3764_; lean_object* v_res_3765_; 
v_i_boxed_3763_ = lean_unbox_usize(v_i_3760_);
lean_dec(v_i_3760_);
v_stop_boxed_3764_ = lean_unbox_usize(v_stop_3761_);
lean_dec(v_stop_3761_);
v_res_3765_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(v_00_u03b1_3758_, v_as_3759_, v_i_boxed_3763_, v_stop_boxed_3764_, v_b_3762_);
lean_dec_ref(v_as_3759_);
return v_res_3765_;
}
}
lean_object* runtime_initialize_Lean_Attributes(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ScopedEnvExtension(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_scopedEnvExtensionsRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_scopedEnvExtensionsRef);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ScopedEnvExtension(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_ScopedEnvExtension_Descr_name___autoParam = _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam();
lean_mark_persistent(l_Lean_ScopedEnvExtension_Descr_name___autoParam);
l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam = _init_l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam();
lean_mark_persistent(l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Attributes(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ScopedEnvExtension(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ScopedEnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ScopedEnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ScopedEnvExtension(builtin);
}
#ifdef __cplusplus
}
#endif
